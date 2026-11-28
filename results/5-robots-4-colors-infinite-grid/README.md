# Five robots with four colors explore the infinite grid

**Result.** 5 robots, 4 colors, fully synchronous, visibility 1, no chirality. The robots visit every node of the infinite grid infinitely often. The previous best algorithm used 12 colors (Bramas, Lafourcade, Devismes, DAM 2025). The lower bound is 2 colors, so the answer is now 2, 3 or 4.

| What | Where |
|---|---|
| The 46 rules (Bramas's simulator format) | [5-robots-4-colors.web-algo](5-robots-4-colors.web-algo) |
| Link that opens it in robots.app.bramas.fr | [simulator-link.txt](simulator-link.txt) |
| Human-readable proof (14 pages) | [paper/five-robots-four-colors.pdf](paper/five-robots-four-colors.pdf), source in [paper/main.typ](paper/main.typ) |
| Computer-assisted proof | [PROOF.md](PROOF.md), run `python prove_all.py 5-robots-4-colors.web-algo` (about 30 s) |
| Formal proof, Rocq 9.1, no axioms | [coq/](coq/), standalone and Pactole versions |

**How it was found.** The moves of the 12-color algorithm were kept, and a SAT solver looked for a smaller coloring that produces the same moves ([relabel2.py](relabel2.py)). The new start S(9, 5) was then chosen so that the proof needs no base case.

**Help wanted.** A human reading of the paper. Removing the one rule where the adversary picks the move.
