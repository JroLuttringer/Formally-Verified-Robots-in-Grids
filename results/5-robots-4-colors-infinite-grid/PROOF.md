# Five robots with four colors explore the infinite grid (FSYNC, visibility 1, no chirality)

## Result

**Theorem.** In the model of Bramas, Lafourcade and Devismes, *Infinite grid exploration with synchronous myopic robots without chirality* (Discrete Applied Mathematics 375, 2025): fully synchronous, visibility range 1, no common compass or chirality (self-inconsistent), opaque, exclusive. Under that model, the 5-robot algorithm in [5-robots-4-colors.web-algo](5-robots-4-colors.web-algo) uses **4 colors** and solves *perpetual* infinite grid exploration: every node is visited infinitely often, against every adversary.

* Before: 5 robots needed 12 colors, and the open question (Section 7 of the paper) was the optimal number. As of 2026-11-27 the authors' own results table on robots.app.bramas.fr still lists 12 colors, not marked optimal. Semantic Scholar and OpenAlex list no papers citing the DAM paper.
* The gap is now **2 ≤ colors ≤ 4**. The lower bound of 2 is the paper's Theorem 1: oblivious robots cannot do it.
* The algorithm has 46 rules. Like the 12-color one, it keeps **one** symmetric (adversary-chosen) rule: `BB. -> [back, front], A`. The paper's open question 1, removing that rule, is still open.

## How it was found

[relabel.py](relabel.py) / [relabel2.py](relabel2.py) keep the exact robot trajectories of the 12-color algorithm A3 (paper, Theorem 4). They then ask a SAT solver for the fewest colors such that one rule table (up to rotations and reflections) reproduces every move, across several adversary branches.

* 3 colors: UNSAT on this trajectory. This is not a general lower bound: a different trajectory might need fewer.
* 4 colors: SAT.
* A pure merge of A3's 12 colors (a homomorphism) needs 6 colors. The 4-color solution is not a merge, so it needs its own proof.

**Initial configuration** (changed 2026-11-27, the model lets the designer choose it): the shape S(9, 5) itself. The earlier compact start is kept in `algos/5-robots-4-colors-compact-start.web-algo`.

## Proof (computer-assisted): [engine.py](engine.py), [prove_all.py](prove_all.py), log in [proof_4colors_start95.log](proof_4colors_start95.log)

`S(a, b)` (in any of the 8 orientations, up to translation):

* bottom beacon `A` at (0,0);
* moving group `D,A` at (0,8),(0,9);
* pebble `C` at (−1, a);
* top beacon `A` at (−1, a+b).

The engine runs configurations whose inter-robot distances are affine expressions in integer symbols. It relies on three facts:

* Clusters at Manhattan distance ≥ 8 cannot see or hit each other (range 1, at most 1 move per round), so they evolve independently.
* A cluster that is periodic in isolation (here the group: same pattern shifted by 1 cell every 2 rounds) is fast-forwarded by a symbolic number of periods.
* Every adversary choice is explored. Branches are merged on equal configurations (time is irrelevant). The configuration graph is checked to be acyclic with every leaf a goal. Coverage is the intersection over all paths.

Every comparison on a symbolic quantity is recorded, which gives the threshold θ below.

Obligations, all checked on every adversary branch:

| | Claim | Valid for |
|---|---|---|
| T | S(a,b) → S(a+2, b−2), shifted by (2,0), in 4a+4b−5 rounds | a, b ≥ 19 |
| TA | same | a ∈ {9,…,19}, b ≥ 19 |
| TB | same | b ∈ {5,…,19}, a ≥ 19 |
| C | S(a,3) → rot180 S(9, a−4), beacon at frame (7, −a−5), in 22a+73 rounds | a ≥ 20 |
| B | from the initial configuration S(9, 5), every branch reaches S(9, 29) | concrete, round 15238 |
| Cov | each trip covers column x+1 for rows 0..a+b, and column x for rows 8..a+b | as T/TA/TB |

**Induction.** Let N = a+b. A half-phase runs S(9, N−9) → … → S(N−3, 3), then the corner leads to a rotated S(9, N−7), whose total is N+2. Once N ≥ 38, every trip falls under T, TA or TB, and every corner under C. B covers N = 14 … 36 by direct computation and provides N = 38. (The hand proof in `paper/` needs no base case: its lemmas hold from N = 14.)

**Positions.** Composing the trip translations and the corner offsets, two half-phases map (X0, Y0, N) to (X0−2, Y0−2, N+4). Here (X0, Y0) is the bottom beacon at the start of an orientation-0 half-phase.

**Coverage.** The forward half-phase covers rows [Y0+8, Y0+N] on columns [X0, X0+N−13]. The reverse half-phase covers rows [Y0, Y0+N−6] on columns [X0−8, X0+N−19]. Together they cover the rectangle [X0, X0+N−19] × [Y0, Y0+N] in every phase. That rectangle grows by 2 on every side per phase, so every node is visited in every late enough phase, which gives perpetual exploration.

## Cross-checks

* `sim.py` reproduces the catalog algorithms: A3 (12 colors) and the 6-robot 2-color algorithm.
* The same proof script, run on Bramas's A3 (`SHAPE=M,F,K,C`), passes every obligation. This is an independent mechanical check of the paper's Theorem 4, adversary included.
* Bramas's own simulator (Rust engine, robots.app.bramas.fr, version ccceb9d) runs the 4-color file to round 3000 with no collision, uses all 46/46 rules, and reports 446 nodes visited. That matches `sim.py` (445–447, depending on adversary choices).

## Caveats

* The proof is computer-assisted with a custom Python engine (about 400 lines), not a proof assistant. The engine's soundness argument is above. Porting the obligations to Coq/Pactole or Lean would make it airtight.
* Side note for the authors: the catalog file `6-robots-2-colors.web-algo`, filed under *without-chirality*, says `chirality: true` in its options. It still works without chirality in `sim.py`, so the label mismatch looks harmless.
