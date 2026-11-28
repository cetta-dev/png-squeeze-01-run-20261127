# Squeeze screenshots into the smallest PNG — make.fun entry (local, not submitted)

Lossless PNG recompressor, Node builtins only. `main.ts` reads each
`/input/<id>/image.png` (1280×720 RGBA) and writes the smallest exact PNG
it can to `/output/<id>/image.png`.

How: exact colour-type reduction (grey→0, grey+alpha→4, opaque→2,
single transparent RGB→2+tRNS, ≤256 colours→palette+tRNS, trying both
frequency- and value-ordered palettes), per-row filter choice by minimum
signed-byte sum plus a fixed-Paeth candidate, zlib level 9 under two
strategies, smallest complete file wins. Deterministic; wall-clock guards
keep the 8-image set inside the 60 s budget (~13 s on the practice set
on this machine).

Verified locally with the kit's own checker decoder: all 8 practice
images decode pixel-exact; practice score 636,480 vs the house baseline
fixed-paeth's 420,399 on the same set.
