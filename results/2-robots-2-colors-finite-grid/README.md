# Two robots with two colors explore every finite grid

**Result.** *Split-v2*: 2 robots, 2 colors, fully synchronous, visibility 1, common chirality. The robots visit every node of every grid (at least 2 × 2) infinitely often. The start is chosen for each grid, as the model allows.

**Context.** ICDCN 2021 (Bramas, Lafourcade, Devismes) gives a 3-color algorithm for this setting, and its Theorem 3.5 says that 2 colors are not enough. Split-v2 shows that 2 colors are enough. The idea the theorem's proof does not cover: the two robots **split up** at a wall, walk along it in opposite directions, and meet again later. The authors have been informed.

| What | Where |
|---|---|
| The 27 rules | [out/2-robots-2-colors-split-v2.web-algo](out/2-robots-2-colors-split-v2.web-algo) |
| Simulator link | [out/split_v2_url.txt](out/split_v2_url.txt) |
| Computer-assisted proof | [PROOF.md](PROOF.md), run `cd tools && python prove_all.py` (about 1 min, ends with `ALL CHECKS PASSED`) |

**Help wanted.** A full human-readable proof. A formal proof (Rocq/Pactole or Lean).
