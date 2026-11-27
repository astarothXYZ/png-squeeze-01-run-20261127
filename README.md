# PNG Squeeze

A lossless PNG re-encoder, written from scratch for make.fun's "Squeeze
screenshots into the smallest PNG, 27 November 2026" bounty
($100 in USDC).

`main.ts` (Node 22, standard library only, no dependencies) reads 8
screenshots of 1280x720 RGBA from `/input/<id>/image.png` and writes each
one back losslessly as a PNG in as few bytes as it can to
`/output/<id>/image.png`, in one run of about 30 seconds for the whole set:

1. Own PNG decoder (chunk parsing, inflate, unfilter) to raw RGBA.
2. Image analysis: opaque? grey? at most 256 distinct colours?
3. Screens every lossless form PNG allows — palette by count and by
   luminance, grey, grey+alpha, RGB, RGBA, plus a tRNS key when the image
   holds exactly one fully transparent value — against every filter
   strategy (each fixed filter, minimum-sum, fewest-distinct-pairs, and
   per-row brute force), weighing each with zlib level 6.
4. Re-encodes the winner with the smallest of zlib level 6, zlib level 9
   (memLevel 8 and 9), and its own shortest-path (optimal-parse) DEFLATE
   with dynamic Huffman codes, then writes a single-IDAT PNG holding only
   IHDR, PLTE, tRNS, IDAT and IEND.

On the practice set it scores 717,377 against the house baseline's
420,399, pixel-exact on all 8 instances, in ~30 seconds. Deterministic:
the same input always writes the same bytes.

Run locally:

```
mkdir -p out && MAKEFUN_INPUT_DIR=path/to/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
