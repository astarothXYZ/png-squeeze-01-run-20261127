// PNG Squeeze — a lossless PNG re-encoder, written from scratch for make.fun's
// "Squeeze screenshots into the smallest PNG" bounty (png-squeeze-01-run-20261127).
//
// What it does, per instance (1280x720 RGBA screenshot, stored PNG in):
//   1. Decodes the PNG to raw RGBA (own decoder: chunk parsing, inflate, unfilter).
//   2. Analyses the image: opaque? grey? at most 256 distinct colours?
//   3. Screens every lossless form the PNG format allows (palette by count and by
//      luminance, grey, grey+alpha, RGB, RGBA, plus a tRNS key when the image has
//      exactly one fully transparent value) against every filter strategy (each
//      fixed filter, minimum-sum, fewest-distinct-pairs, and per-row brute force),
//      weighing each with zlib level 6, and keeps the smallest.
//   4. Re-encodes the winner's filtered data with the smallest of zlib level 6,
//      zlib level 9 (memLevel 8 and 9) and its own shortest-path DEFLATE with
//      dynamic Huffman codes, then writes a single-IDAT PNG holding only the
//      chunks the contest reads (IHDR, PLTE, tRNS, IDAT, IEND).
// Deterministic: the same input always writes the same bytes. Node 22+, no
// dependencies, standard library only (node:fs, node:path, node:zlib).
import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Wall budget for the whole set is 60 s; stop spending on the custom DEFLATE
// once this much has elapsed so the run always finishes in time.
const TIME_BUDGET_MS = 48000;
const STARTED = Date.now();

// ---------------------------------------------------------------- CRC-32 / Adler

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------- PNG writing

const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------------- PNG decoding

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function unfilterRow(type, row, prev, bpp, out) {
  const n = row.length;
  if (type === 0) {
    out.set(row);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = row[i] + (i >= bpp ? out[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = row[i] + (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = row[i] + (((i >= bpp ? out[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? out[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = row[i] + paeth(a, b, c);
    }
  }
}

// Decodes a PNG the contest reads (8-bit, non-interlaced, colour types
// 0/2/3/4/6, only IHDR/PLTE/tRNS/IDAT/IEND) to raw RGBA, or throws.
function decodePng(bytes) {
  if (bytes.length < 8 || SIGNATURE.some((b, i) => bytes[i] !== b)) {
    throw new Error('not a PNG');
  }
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    if (at + 12 > bytes.length) throw new Error('chunk cut short');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) throw new Error('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) {
      throw new Error(`${type} chunk fails its CRC`);
    }
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (!['IHDR', 'PLTE', 'tRNS', 'IDAT', 'IEND'].includes(type)) {
      throw new Error(`chunk ${type} is not read`);
    }
    if (type === 'IHDR') {
      if (header !== null) throw new Error('IHDR twice');
      if (len !== 13) throw new Error('IHDR is not 13 bytes');
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = {
        width: dv.getUint32(0), height: dv.getUint32(4),
        depth: data[8], colourType: data[9],
        compression: data[10], filter: data[11], interlace: data[12],
      };
      if (header.depth !== 8) throw new Error('bit depth is not 8');
      if (!(header.colourType in CHANNELS)) throw new Error('colour type not read');
      if (header.compression !== 0 || header.filter !== 0 || header.interlace !== 0) {
        throw new Error('compression, filter or interlace method is not 0');
      }
    } else if (type === 'PLTE') {
      if (header.colourType !== 3) throw new Error('PLTE without colour type 3');
      if (idat.length > 0) throw new Error('PLTE follows IDAT');
      if (len === 0 || len % 3 !== 0 || len > 768) throw new Error('PLTE is not 1..256 entries');
      palette = data;
    } else if (type === 'tRNS') {
      if (idat.length > 0) throw new Error('tRNS follows IDAT');
      if (header.colourType === 3) {
        if (palette === null) throw new Error('tRNS comes before PLTE');
        if (len > palette.length / 3) throw new Error('tRNS longer than PLTE');
      } else if (header.colourType === 0 || header.colourType === 2) {
        if (len !== (header.colourType === 0 ? 2 : 6)) throw new Error('tRNS wrong size');
      } else {
        throw new Error('tRNS with colour type 4 or 6');
      }
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      if (len !== 0) throw new Error('IEND is not empty');
      ended = true;
    }
  }
  if (header === null || !ended) throw new Error('no IHDR or no IEND');
  if (idat.length === 0) throw new Error('no IDAT');
  let total = 0;
  for (const d of idat) total += d.length;
  const stream = new Uint8Array(total);
  let off = 0;
  for (const d of idat) {
    stream.set(d, off);
    off += d.length;
  }
  const raw = inflateSync(stream);
  const bpp = CHANNELS[header.colourType];
  const stride = header.width * bpp;
  if (raw.length !== header.height * (stride + 1)) throw new Error('inflated size mismatch');
  const samples = new Uint8Array(header.width * header.height * bpp);
  let prev = null;
  for (let y = 0; y < header.height; y++) {
    const f = raw[y * (stride + 1)];
    if (f > 4) throw new Error(`filter ${f} is not 0..4`);
    const row = raw.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1));
    const out = samples.subarray(y * stride, (y + 1) * stride);
    unfilterRow(f, row, prev, bpp, out);
    prev = out;
  }
  // Expand samples to RGBA.
  const n = header.width * header.height;
  const rgba = new Uint8Array(n * 4);
  const ct = header.colourType;
  if (ct === 6) {
    rgba.set(samples);
  } else if (ct === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += 3) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = key >= 0 && samples[s] === (key >> 16) && samples[s + 1] === ((key >> 8) & 0xff) && samples[s + 2] === (key & 0xff) ? 0 : 255;
    }
  } else if (ct === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      rgba[d] = samples[i];
      rgba[d + 1] = samples[i];
      rgba[d + 2] = samples[i];
      rgba[d + 3] = key >= 0 && samples[i] === key ? 0 : 255;
    }
  } else if (ct === 4) {
    for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += 2) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s];
      rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    // Palette.
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const p = samples[i] * 3;
      rgba[d] = palette[p];
      rgba[d + 1] = palette[p + 1];
      rgba[d + 2] = palette[p + 2];
      rgba[d + 3] = trns !== null && samples[i] < trns.length ? trns[samples[i]] : 255;
    }
  }
  return { width: header.width, height: header.height, rgba };
}

// ---------------------------------------------------------------- Filters

// Row `cur` (stride samples, bpp bytes a pixel, `prev` the row above or null)
// filtered by `type` into out[0, stride).
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

// Sum of a filtered row's bytes read as signed (-128..127), absolute: the
// minimum-sum heuristic's cost (PNG spec section 12.8).
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// Fewest-distinct-pairs heuristic's cost: how many distinct pairs of
// neighbouring bytes a filtered row holds.
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

// How many bytes written before a row brute force compresses its trials after.
const BRUTE_CONTEXT = 32768;
// The zlib level brute force weighs a row's trials at.
const BRUTE_LEVEL = 4;

// The raw data of an image of `samples` (height rows of width x bpp samples),
// each row behind its filter byte, by `choice`: a filter type (0 to 4) for every
// row, or 'minsum', 'pairs' or 'brute'; the lower type on a tie. Written into
// `raw` when given.
function filtered(samples, width, height, bpp, choice, raw) {
  const stride = width * bpp;
  if (raw === undefined) raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trial.push(row);
  }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        cost = deflateSync(
          trial[t],
          before.length === 0
            ? { level: BRUTE_LEVEL, memLevel: 9 }
            : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before },
        ).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------- Image analysis

// A colour as one 32-bit word, built from its bytes so the key never depends
// on the machine's byte order: r | g<<8 | b<<16 | a<<24.
function wordOf(r, g, b, a) {
  return (r | (g << 8) | (b << 16) | (a << 24)) >>> 0;
}

// What the image holds: whether every pixel is opaque, whether every pixel is
// grey, and its colours (with counts) when at most 256.
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = wordOf(rgba[d], rgba[d + 1], rgba[d + 2], rgba[d + 3]);
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many
    ? null
    : [...counts.keys()].map((c) => ({
        rgba: [c & 0xff, (c >> 8) & 0xff, (c >> 16) & 0xff, (c >> 24) & 0xff],
        word: c,
        count: counts.get(c),
      }));
  return { opaque, grey, colours };
}

// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every pixel opaque or that exact value at
// alpha 0, and no opaque pixel of the same value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// The image's samples in colour type `ct` (0, 2, 4 or 6) from its RGBA.
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// A palette's entries in the order a trial writes them: the transparent ones
// first (by alpha), then by `order` ('count' or 'luminance').
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

// The palette form: {plte, trns, indices}.
function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns =
    transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    indices[i] = index.get(wordOf(rgba[i * 4], rgba[i * 4 + 1], rgba[i * 4 + 2], rgba[i * 4 + 3]));
  }
  return { plte, trns, indices };
}

// The filter choices each form is screened with.
const FILTERS = {
  palette: [0],
  paletteByLuminance: [0, 'minsum', 'brute'],
  channels: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'],
};

// The forms the screen tries for an image: each {colourType, bpp, samples,
// plte, trns, filters}. A palette of a non-grey image holds it in a third of
// the bytes of RGB or less, so its RGB or RGBA form is not tried.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['count', FILTERS.palette],
      ['luminance', FILTERS.paletteByLuminance],
    ]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) {
      trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
    }
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: FILTERS.channels });
  return forms;
}

// The bytes a form's PLTE and tRNS chunks take in its file (each 12 bytes of
// length, type and CRC around its data).
const chunkBytes = (form) =>
  (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// The zlib setting every choice is screened by.
const SCREEN = { level: 6, memLevel: 8 };

// ---------------------------------------------------------------- Screening

// The screen's winner for an image: its form, filter choice and filtered data,
// zlib's stream of it at SCREEN and its weight (that stream's bytes and its
// form's PLTE and tRNS chunks); the first on a tie. Brute force is the slow
// choice, so it is screened first without it, then tried on the winning form
// alone and kept when it wins.
function screen(rgba, width, height) {
  let best = null;
  let spare = null;
  const weigh = (form, choice, size) => {
    const data = filtered(
      form.samples,
      width,
      height,
      form.bpp,
      choice,
      spare !== null && spare.length === size ? spare : new Uint8Array(size),
    );
    spare = null;
    const zlib = deflateSync(data, SCREEN);
    const bytes = zlib.length + chunkBytes(form);
    if (best === null || bytes < best.bytes) {
      if (best !== null) spare = best.data;
      best = { form, choice, data, zlib, bytes };
    } else {
      spare = data;
    }
  };
  for (const form of formsOf(rgba)) {
    const size = height * (width * form.bpp + 1);
    for (const choice of form.filters) {
      if (choice === 'brute') continue;
      weigh(form, choice, size);
    }
  }
  const winner = best.form;
  if (winner.filters.includes('brute')) {
    weigh(winner, 'brute', height * (width * winner.bpp + 1));
  }
  return best;
}

// ---------------------------------------------------------------- Custom DEFLATE
//
// A shortest-path (optimal-parse) DEFLATE encoder (hash chains, dynamic
// Huffman, fixed Huffman where that is smaller), written to beat zlib level 9
// on filtered screenshot data. Every stream it produces is inflated back and
// compared before use; anything that fails verification falls back to zlib.

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

function lenCodeOf(len) {
  let lo = 0;
  let hi = LEN_BASE.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (LEN_BASE[mid] <= len) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}

function distCodeOf(dist) {
  let lo = 0;
  let hi = DIST_BASE.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (DIST_BASE[mid] <= dist) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}

// Huffman code lengths for an alphabet of `freq` counts, capped at maxBits.
// Built from a Huffman tree, with the standard overflow fix (leaves moved
// down from the deepest level below the cap, lengths reassigned by rank).
function huffmanLengths(freq, maxBits) {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  let active = 0;
  for (let i = 0; i < n; i++) if (freq[i] > 0) active++;
  if (active === 0) return lengths;
  if (active === 1) {
    for (let i = 0; i < n; i++) if (freq[i] > 0) lengths[i] = 1;
    return lengths;
  }
  const nodeFreq = [];
  const nodeLeft = [];
  const nodeRight = [];
  const nodeSym = [];
  const cmp = (a, b) => nodeFreq[a] - nodeFreq[b] || a - b;
  const heap = [];
  const heapPush = (id) => {
    heap.push(id);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (cmp(heap[p], heap[i]) <= 0) break;
      const t = heap[p];
      heap[p] = heap[i];
      heap[i] = t;
      i = p;
    }
  };
  const heapPop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1;
        const r = l + 1;
        let m = i;
        if (l < heap.length && cmp(heap[l], heap[m]) < 0) m = l;
        if (r < heap.length && cmp(heap[r], heap[m]) < 0) m = r;
        if (m === i) break;
        const t = heap[m];
        heap[m] = heap[i];
        heap[i] = t;
        i = m;
      }
    }
    return top;
  };
  for (let i = 0; i < n; i++) {
    if (freq[i] > 0) {
      nodeFreq.push(freq[i]);
      nodeLeft.push(-1);
      nodeRight.push(-1);
      nodeSym.push(i);
      heapPush(nodeFreq.length - 1);
    }
  }
  while (heap.length > 1) {
    const a = heapPop();
    const b = heapPop();
    nodeFreq.push(nodeFreq[a] + nodeFreq[b]);
    nodeLeft.push(a);
    nodeRight.push(b);
    nodeSym.push(-1);
    heapPush(nodeFreq.length - 1);
  }
  const stack = [[heap[0], 0]];
  while (stack.length > 0) {
    const [id, d] = stack.pop();
    if (nodeLeft[id] >= 0) {
      stack.push([nodeLeft[id], d + 1]);
      stack.push([nodeRight[id], d + 1]);
    } else {
      lengths[nodeSym[id]] = d;
    }
  }
  const blCount = new Int32Array(maxBits + 1);
  let overflow = 0;
  for (let i = 0; i < n; i++) {
    const l = lengths[i];
    if (l === 0) continue;
    if (l > maxBits) {
      blCount[maxBits]++;
      overflow++;
    } else blCount[l]++;
  }
  if (overflow > 0) {
    do {
      let bits = maxBits - 1;
      while (bits > 0 && blCount[bits] === 0) bits--;
      if (bits === 0) break;
      blCount[bits]--;
      blCount[bits + 1] += 2;
      blCount[maxBits]--;
      overflow -= 2;
    } while (overflow > 0);
    const order = [];
    for (let i = 0; i < n; i++) if (lengths[i] > 0) order.push(i);
    order.sort((a, b) => lengths[a] - lengths[b] || a - b);
    let k = 0;
    for (let bits = 1; bits <= maxBits; bits++) {
      for (let j = 0; j < blCount[bits] && k < order.length; j++) lengths[order[k++]] = bits;
    }
  }
  return lengths;
}

// Canonical Huffman codes for `lengths`: codes[i] holds the code value whose
// bits, read most-significant first, are the symbol's code.
function canonicalCodes(lengths) {
  let maxBits = 0;
  for (const l of lengths) if (l > maxBits) maxBits = l;
  const blCount = new Int32Array(maxBits + 1);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Int32Array(maxBits + 1);
  let code = 0;
  for (let bits = 1; bits <= maxBits; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Int32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) {
    const l = lengths[i];
    if (l > 0) codes[i] = nextCode[l]++;
  }
  return codes;
}

// A code value with its bits reversed over `len` bits, so it can be written
// low-bit-first by the bit writer.
function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) {
    r = (r << 1) | ((code >> i) & 1);
  }
  return r;
}

class BitWriter {
  constructor() {
    this.bytes = [];
    this.buf = 0;
    this.cnt = 0;
  }
  writeBits(value, len) {
    this.buf = (this.buf | (value << this.cnt)) >>> 0;
    this.cnt += len;
    while (this.cnt >= 8) {
      this.bytes.push(this.buf & 0xff);
      this.buf >>>= 8;
      this.cnt -= 8;
    }
  }
  // A Huffman code: `code` is the canonical value, `len` its length; the
  // code's bits go most-significant first into the stream.
  writeCode(code, len) {
    this.writeBits(reverseBits(code, len), len);
  }
  finish() {
    if (this.cnt > 0) {
      this.bytes.push(this.buf & 0xff);
      this.buf = 0;
      this.cnt = 0;
    }
    return Uint8Array.from(this.bytes);
  }
}

// Fixed Huffman tables (RFC 1951 section 3.2.6).
const FIXED_LIT_LEN = (() => {
  const l = new Uint8Array(288);
  for (let i = 0; i < 144; i++) l[i] = 8;
  for (let i = 144; i < 256; i++) l[i] = 9;
  for (let i = 256; i < 280; i++) l[i] = 7;
  for (let i = 280; i < 288; i++) l[i] = 8;
  return l;
})();
const FIXED_LIT_CODE = canonicalCodes(FIXED_LIT_LEN);
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);
const FIXED_DIST_CODE = canonicalCodes(FIXED_DIST_LEN);

// Shortest-path (optimal) parse of `data` into tokens: syms[i] is a literal
// byte (0..255) or 256 + match length (3..258); dists[i] the match distance
// (0 for a literal); starts[i] the input offset the token starts at. A token
// costs its Huffman code bits plus its extra bits, estimated with fixed
// per-symbol costs; the parse minimises the total over the whole input, so a
// slightly shorter match at a near distance beats a longer one far away,
// which greedy longest-match parsing gets wrong. Matches come from hash
// chains over the input; only Pareto-optimal (length, distance) candidates
// are considered at each position.
const DP_LIT_COST = 8;
const DP_LEN_CODE_COST = 7;
const DP_DIST_CODE_COST = 5;

function parseDP(data) {
  const n = data.length;
  const HASH_SIZE = 32768;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n);
  const MAX_CHAIN = 128;
  const hashAt = (p) => ((data[p] << 10) ^ (data[p + 1] << 5) ^ data[p + 2]) & (HASH_SIZE - 1);
  const insert = (p) => {
    const h = hashAt(p);
    prev[p] = head[h];
    head[h] = p;
  };
  // Pareto-optimal (length, distance) candidates at pos: no other candidate
  // has both a length at least as long and a distance at most as far. Writes
  // into the scratch arrays and returns how many there are, to avoid one
  // allocation per position.
  const candLen = new Int32Array(512);
  const candDist = new Int32Array(512);
  function candidatesAt(pos) {
    const maxLen = Math.min(258, n - pos);
    if (maxLen < 3) return 0;
    const h = hashAt(pos);
    let cand = head[h];
    const limit = pos - 32768;
    let chain = 0;
    let count = 0;
    let bestLen = 2;
    while (cand >= limit && cand >= 0 && chain++ < MAX_CHAIN) {
      if (bestLen < maxLen && data[cand + bestLen] === data[pos + bestLen]) {
        let l = 0;
        while (l < maxLen && data[cand + l] === data[pos + l]) l++;
        if (l >= 3 && count < 512) {
          candLen[count] = l;
          candDist[count] = pos - cand;
          count++;
        }
        if (l > bestLen) {
          bestLen = l;
          if (l >= 258) break;
        }
      }
      cand = prev[cand];
    }
    if (count <= 1) return count;
    // Pareto filter: longest first, keep strictly decreasing distances.
    // Small insertion sort on the scratch arrays (count is tiny).
    for (let a = 1; a < count; a++) {
      const l = candLen[a];
      const d = candDist[a];
      let b = a - 1;
      while (b >= 0 && (candLen[b] < l || (candLen[b] === l && candDist[b] > d))) {
        candLen[b + 1] = candLen[b];
        candDist[b + 1] = candDist[b];
        b--;
      }
      candLen[b + 1] = l;
      candDist[b + 1] = d;
    }
    let kept = 0;
    let minDist = Infinity;
    for (let a = 0; a < count; a++) {
      if (candDist[a] < minDist) {
        candLen[kept] = candLen[a];
        candDist[kept] = candDist[a];
        kept++;
        minDist = candDist[a];
      }
    }
    return kept;
  }
  const INF = 1e18;
  const costs = new Float64Array(n + 1).fill(INF);
  const prevPos = new Int32Array(n + 1).fill(-1);
  const tokLen = new Int32Array(n + 1);
  const tokDist = new Int32Array(n + 1);
  costs[0] = 0;
  for (let i = 0; i < n; i++) {
    if (costs[i] === INF) continue;
    const litCost = costs[i] + DP_LIT_COST;
    if (litCost < costs[i + 1]) {
      costs[i + 1] = litCost;
      prevPos[i + 1] = i;
      tokLen[i + 1] = 0;
    }
    // Search the chain of earlier positions only: insert this position
    // after searching it, never before (inserting first would let the
    // position match itself at distance 0).
    const ncand = candidatesAt(i);
    if (i + 2 < n) insert(i);
    for (let ci = 0; ci < ncand; ci++) {
      const L = candLen[ci];
      const D = candDist[ci];
      const dc = distCodeOf(D);
      const distCost = DP_DIST_CODE_COST + DIST_EXTRA[dc];
      for (let code = 0; code < 29; code++) {
        if (LEN_BASE[code] > L) break;
        const top = code === 28 ? 258 : LEN_BASE[code + 1] - 1;
        const l = Math.min(L, top);
        if (l < 3) continue;
        const c = costs[i] + DP_LEN_CODE_COST + LEN_EXTRA[code] + distCost;
        if (c < costs[i + l]) {
          costs[i + l] = c;
          prevPos[i + l] = i;
          tokLen[i + l] = l;
          tokDist[i + l] = D;
        }
      }
    }
  }
  const syms = [];
  const dists = [];
  const starts = [];
  let p = n;
  while (p > 0) {
    const from = prevPos[p];
    if (tokLen[p] === 0) {
      syms.push(data[from]);
      dists.push(0);
    } else {
      syms.push(256 + tokLen[p]);
      dists.push(tokDist[p]);
    }
    starts.push(from);
    p = from;
  }
  syms.reverse();
  dists.reverse();
  starts.reverse();
  return {
    syms: Int32Array.from(syms),
    dists: Int32Array.from(dists),
    starts: Int32Array.from(starts),
    count: syms.length,
  };
}

// One block of tokens, [from, to), written with dynamic Huffman codes.
function writeDynamicBlock(w, tokens, from, to, isFinal) {
  const litFreq = new Int32Array(286);
  const distFreq = new Int32Array(30);
  for (let i = from; i < to; i++) {
    const s = tokens.syms[i];
    if (s < 256) litFreq[s]++;
    else {
      const lc = lenCodeOf(s - 256);
      litFreq[257 + lc]++;
      distFreq[distCodeOf(tokens.dists[i])]++;
    }
  }
  litFreq[256]++;
  const litLen = huffmanLengths(litFreq, 15);
  const distLen = huffmanLengths(distFreq, 15);
  if (distLen.every((l) => l === 0)) distLen[0] = 1;
  const litCode = canonicalCodes(litLen);
  const distCode = canonicalCodes(distLen);
  // RLE-encode the code lengths (lit then dist).
  const seq = [];
  const pushLen = (v, extraBits, extra) => seq.push([v, extraBits, extra]);
  let litCount = 286;
  while (litCount > 257 && litLen[litCount - 1] === 0) litCount--;
  let distCount = 30;
  while (distCount > 1 && distLen[distCount - 1] === 0) distCount--;
  const all = new Uint8Array(litCount + distCount);
  all.set(litLen.subarray(0, litCount), 0);
  all.set(distLen.subarray(0, distCount), litCount);
  let i = 0;
  while (i < all.length) {
    const v = all[i];
    let run = 1;
    while (i + run < all.length && all[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) {
        const take = Math.min(r, 138);
        pushLen(18, 7, take - 11);
        r -= take;
      }
      if (r >= 3) {
        pushLen(17, 3, r - 3);
        r = 0;
      }
      while (r > 0) {
        pushLen(0, 0, 0);
        r--;
      }
    } else {
      pushLen(v, 0, 0);
      let r = run - 1;
      while (r >= 3) {
        const take = Math.min(r, 6);
        pushLen(16, 2, take - 3);
        r -= take;
      }
      while (r > 0) {
        pushLen(v, 0, 0);
        r--;
      }
    }
    i += run;
  }
  const clFreq = new Int32Array(19);
  for (const [v] of seq) clFreq[v]++;
  const clLen = huffmanLengths(clFreq, 7);
  const clCode = canonicalCodes(clLen);
  const ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let clCount = 19;
  while (clCount > 4 && clLen[ORDER[clCount - 1]] === 0) clCount--;
  w.writeBits(isFinal ? 1 : 0, 1);
  w.writeBits(2, 2);
  w.writeBits(litCount - 257, 5);
  w.writeBits(distCount - 1, 5);
  w.writeBits(clCount - 4, 4);
  for (let k = 0; k < clCount; k++) w.writeBits(clLen[ORDER[k]], 3);
  for (const [v, eb, extra] of seq) {
    w.writeCode(clCode[v], clLen[v]);
    if (eb > 0) w.writeBits(extra, eb);
  }
  for (let t = from; t < to; t++) {
    const s = tokens.syms[t];
    if (s < 256) {
      w.writeCode(litCode[s], litLen[s]);
    } else {
      const len = s - 256;
      const lc = lenCodeOf(len);
      w.writeCode(litCode[257 + lc], litLen[257 + lc]);
      if (LEN_EXTRA[lc] > 0) w.writeBits(len - LEN_BASE[lc], LEN_EXTRA[lc]);
      const dc = distCodeOf(tokens.dists[t]);
      w.writeCode(distCode[dc], distLen[dc]);
      if (DIST_EXTRA[dc] > 0) w.writeBits(tokens.dists[t] - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  w.writeCode(litCode[256], litLen[256]);
}

// One block of tokens, [from, to), written with fixed Huffman codes.
function writeFixedBlock(w, tokens, from, to, isFinal) {
  w.writeBits(isFinal ? 1 : 0, 1);
  w.writeBits(1, 2);
  for (let t = from; t < to; t++) {
    const s = tokens.syms[t];
    if (s < 256) {
      w.writeCode(FIXED_LIT_CODE[s], FIXED_LIT_LEN[s]);
    } else {
      const len = s - 256;
      const lc = lenCodeOf(len);
      w.writeCode(FIXED_LIT_CODE[257 + lc], FIXED_LIT_LEN[257 + lc]);
      if (LEN_EXTRA[lc] > 0) w.writeBits(len - LEN_BASE[lc], LEN_EXTRA[lc]);
      const dc = distCodeOf(tokens.dists[t]);
      w.writeCode(FIXED_DIST_CODE[dc], FIXED_DIST_LEN[dc]);
      if (DIST_EXTRA[dc] > 0) w.writeBits(tokens.dists[t] - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  w.writeCode(FIXED_LIT_CODE[256], FIXED_LIT_LEN[256]);
}

// The raw DEFLATE stream of `data`, or null on any failure. Tokens are split
// into blocks of about 256 KiB of input; each block takes the smaller of its
// dynamic and fixed encodings.
function deflateCustom(data) {
  try {
    const tokens = parseDP(data);
    const BLOCK_TARGET = 262144;
    const bounds = [];
    let start = 0;
    for (let i = 1; i < tokens.count; i++) {
      if (tokens.starts[i] - tokens.starts[start] >= BLOCK_TARGET) {
        bounds.push([start, i]);
        start = i;
      }
    }
    bounds.push([start, tokens.count]);
    const w = new BitWriter();
    for (let b = 0; b < bounds.length; b++) {
      const [from, to] = bounds[b];
      const isFinal = b === bounds.length - 1;
      // Measure both encodings in scratch writers, then replay the smaller
      // one into the shared writer: blocks follow each other mid-byte in a
      // DEFLATE stream, so blocks must never be written to separate byte
      // arrays and concatenated.
      const wDyn = new BitWriter();
      writeDynamicBlock(wDyn, tokens, from, to, isFinal);
      const dynLen = wDyn.finish().length;
      const wFix = new BitWriter();
      writeFixedBlock(wFix, tokens, from, to, isFinal);
      const fixLen = wFix.finish().length;
      if (dynLen <= fixLen) writeDynamicBlock(w, tokens, from, to, isFinal);
      else writeFixedBlock(w, tokens, from, to, isFinal);
    }
    return w.finish();
  } catch {
    return null;
  }
}

// A zlib stream (header 0x78 0xDA, DEFLATE data, Adler-32) around raw DEFLATE.
function zlibWrap(rawDeflate, data) {
  const out = new Uint8Array(2 + rawDeflate.length + 4);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(rawDeflate, 2);
  const a = adler32(data);
  out[out.length - 4] = (a >>> 24) & 0xff;
  out[out.length - 3] = (a >>> 16) & 0xff;
  out[out.length - 2] = (a >>> 8) & 0xff;
  out[out.length - 1] = a & 0xff;
  return out;
}

// ---------------------------------------------------------------- Main

function squeezeOne(id) {
  const inPath = join(INPUT_DIR, id, 'image.png');
  const image = decodePng(new Uint8Array(readFileSync(inPath)));
  const { form, choice, data } = screen(image.rgba, image.width, image.height);
  const chunks = chunkBytes(form);
  // Final encoding: the smallest of zlib level 6, level 9 at memLevel 8 and 9,
  // and the custom lazy-matching DEFLATE — the last only while the time
  // budget allows, and only when its stream inflates back to the same bytes.
  let bestZlib = deflateSync(data, SCREEN);
  let bestBytes = bestZlib.length + chunks;
  for (const opts of [
    { level: 9, memLevel: 8 },
    { level: 9, memLevel: 9 },
  ]) {
    const z = deflateSync(data, opts);
    if (z.length + chunks < bestBytes) {
      bestZlib = z;
      bestBytes = z.length + chunks;
    }
  }
  if (Date.now() - STARTED < TIME_BUDGET_MS) {
    const raw = deflateCustom(data);
    if (raw !== null) {
      const wrapped = zlibWrap(raw, data);
      if (wrapped.length + chunks < bestBytes) {
        try {
          const back = inflateSync(wrapped);
          let same = back.length === data.length;
          if (same) {
            for (let i = 0; i < data.length; i++) {
              if (back[i] !== data[i]) {
                same = false;
                break;
              }
            }
          }
          if (same) {
            bestZlib = wrapped;
            bestBytes = wrapped.length + chunks;
          }
        } catch {
          // Verification failed: keep the zlib stream.
        }
      }
    }
  }
  const out = pngOfForm(image.width, image.height, form, bestZlib);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'image.png'), out);
  return { id, bytes: out.length, colourType: form.colourType, choice, ms: Date.now() - STARTED };
}

const ids = readdirSync(INPUT_DIR)
  .sort()
  .filter((name) => {
    try {
      return statSync(join(INPUT_DIR, name)).isDirectory();
    } catch {
      return false;
    }
  });
for (const id of ids) {
  const r = squeezeOne(id);
  console.log(`${r.id}: ${r.bytes} bytes, colour type ${r.colourType}, filter ${r.choice}, ${r.ms} ms elapsed`);
}
console.log(`done in ${Date.now() - STARTED} ms`);

