# png-squeeze-01-run-20261127-v6

[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/c/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/yylunpdo/png-squeeze-01-run-20261127-v6/rank.svg)](https://make.fun/c/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/reward.svg)](https://make.fun/c/png-squeeze-01-run-20261127)

Squeeze screenshots into the smallest PNG — a make.fun entry for
`png-squeeze-01-run-20261127`.

`main.ts` (Node 22, pure stdlib, zero dependencies) reads each 1280x720 RGBA
screenshot from `/input/<id>/image.png` and writes a lossless, minimal PNG to
`/output/<id>/image.png`. Deterministic: two runs write byte-identical files.

## Pipeline (v5 base)

- Decode the stored PNG to RGBA; reduce the colour type (palette ≤256 colours
  / grey / RGB / RGBA, with a tRNS key where it applies).
- Per-scanline filter search: fixed filters 0–4, minimum-sum, fewest-pairs,
  brute force weighed by zlib level 9 (32 KiB dictionary of the bytes
  before the row).
- Screen every (form, filter) candidate with zlib level 6; re-compress the
  best four with zlib level 9 (default and filtered strategies) and level 6.
- Seven palette orders: count, luminance, first, RGB lexicographic,
  luminance-descending, greedy nearest-neighbour, and spatial (first
  occurrence in column-major scan).

## v6: optimal-parse deflate, tuned (the winner only)

The winning candidate's filtered bytes are re-compressed with a
zopfli-style optimal-parse deflate and kept only when the whole PNG gets
smaller, so this stage can never lose to the zlib winner:

- Hash-chain longest-match search (48-deep chains in v6, up from 32).
  Instead of one (length, distance) per position, each position keeps a
  small Pareto frontier of (length, distance) pairs: for a match of length
  L, the frontier entry with the smallest max-length ≥ L gives the cheapest
  distance achieving length ≥ L (zopfli's `sublen` idea, compressed).
- Cheapest-path DP over literal / match transitions (length-code
  breakpoints + longest match), with Huffman cost refinement: parse with
  the current costs → recount symbol frequencies → rebuild lengths →
  repeat 4 times in v6 (up from 3), seeded by a greedy lazy parse — and
  the better of the last two parses is kept by estimated bits (Huffman
  lengths plus the extra bits of every length/distance code).
- 256 KiB blocks, each emitted as dynamic or fixed Huffman, whichever is
  smaller; a single continuous bitstream (blocks are not byte-aligned).
  1 MiB blocks were tried and lost 3,622 points on the practice set — the
  DP's Huffman model fits local statistics better on short blocks.
- Match lengths are compared 4 bytes at a time; in flat runs the chain
  walk stops once a ≥64-byte match is found after 2 candidates.

Two traps the v3 optimal-parse fell into, both fixed and verified here:

- A match's cost must use the extra-bit **count**, not the extra bits'
  **value**: a distance of 20000 costs 13 bits, not 3615. The v3 model
  charged values, which made long-distance matches look absurdly
  expensive and the parse lose 1–6% to zlib level 9.
- Huffman lengths from a parse's counts must never price a symbol at 0
  bits in the next iteration's cost model (add-one smoothing), and the
  length-limit repair must leave the Kraft sum exactly 1 (the classic
  redistribute-by-pairs fix under-corrects on skewed distributions —
  measured Kraft 1.000214 before the repair used here).

## Runtime trims (measured, score-neutral)

The first v5 build scored 719,914 but ran 58–60 s locally against a 60 s
harness wall, so three trims were applied, each verified against the
practice set before keeping it — and v6 keeps all three:

- Level-4 `brute` per-row search is dropped everywhere: it never won a
  final byte on any of the eight instances (winners were fixed filter 0
  or `brute9`), it only occupied top-5 slots, and removing it can only
  promote other candidates. `brute9` stays — it wins on three instances.
- The final re-compress covers the best four candidates, not five: the
  winner never ranked below 3rd.
- Optimal-parse runs behind a first-block gate: the first 256 KiB are
  optimal-parsed and compared with zlib level 9 on the same prefix; the
  full parse runs only when the prefix wins. On the practice set the
  prefix predicts the whole stream for 7 of 8 images, and keep-if-smaller
  protects the bytes in every case.

## What v6 deliberately does NOT do

Fully transparent pixels keep their original RGB. The sealed checker
scores 0 points for any pixel whose RGB differs, a fully transparent
pixel's colour too, so rewriting RGB under alpha 0 would zero the alpha
instances. It would not help anyway: on the practice set every alpha-0
pixel is already pure black (0,0,0), so smoothing would be a no-op.
