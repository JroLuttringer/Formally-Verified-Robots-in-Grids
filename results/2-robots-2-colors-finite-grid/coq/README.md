# Split-v2 in Rocq and Pactole

[Main.v](Main.v) proves `pactole_split_v2_rectangles`. For every rectangular
grid with width and height at least two, there is a start such that every
fully synchronous Pactole execution of Split-v2 stays inside the grid, avoids
collisions and swaps, and visits each cell infinitely often. The theorem uses
two robots, two modifiable colors, visibility one, and common chirality. At
visibility one no robot can hide a cell behind it.

## Model and algorithm

[Rules.v](Rules.v) contains the 27 rules from the
[simulator file](../out/2-robots-2-colors-split-v2.web-algo).
The build compares this table with the output of [gen_rules.py](gen_rules.py).
[Frames.v](Frames.v) checks every possible four-neighbour view for rotation
independence and checks that all matching rules agree. A cell is empty, a
wall, or occupied by a robot with a visible color.

[PactoleModel.v](PactoleModel.v) uses Pactole's grid coordinates and
rotation-and-translation frame choices. Each state carries the two opposite
corners of the board so a robot can sense the four local cells after any
quarter turn, even on a non-square board. The program uses those corners to
compute walls within visibility one. It bases the move and color change on
the resulting view and passes the corners through unchanged.

[PactoleBridge.v](PactoleBridge.v) proves that every fully synchronous
Pactole round on a valid configuration agrees with the executable step.
[PactoleProof.v](PactoleProof.v) lifts safety and repeated visits to Pactole's
execution stream. It uses Pactole's `Will_be_visited` for each cell inside
the board. The model also has an explicit fully synchronous demon.

## Starting positions and proof

Coordinates start at zero. On a board of width `w` and height `h`, with both
sides at least three, the proof starts with red at `(0,h−2)` and blue at
`(1,h−2)`. If the height is even and width is odd,
start with red at `(1,0)` and blue at `(1,1)`. On a two-row board of width
at least three, start with blue at `(0,0)` and red at `(1,1)`. On a
two-column board of height at least three, start with blue at `(1,0)` and red
at `(0,1)`. On the 2×2 board use two red robots on the diagonal `(0,0)`, `(1,1)`.

- [TwoRows.v](TwoRows.v) proves the two-row cycle for every width. The 2×2 case
  has its own two-round cycle.
- [Sweeps.v](Sweeps.v) proves that a pair leaving a wall crosses its row,
  splits at the opposite wall, covers that wall, and meets again.
- [Bounce.v](Bounce.v) proves the first-contact lemma for two robots walking
  along perpendicular walls. The proof uses their periods and the fact that
  they cannot both be at the shared corner at the same time.
- [Corner.v](Corner.v) proves that the robots leave the bottom wall along
  the perpendicular axis after either possible first contact.
- [Cycles.v](Cycles.v) composes these paths. With an odd side, the proof
  orients the first sweep so it crosses every interior row and the two
  phases cover the boundary rows. With both sides even, the first trip
  crosses the even interior rows and the rotated trip crosses the odd ones.
  The complete cycle returns both robots to their starting states.

## Build

Use Rocq 9.1, Python 3, Make, and Pactole at the pinned commit.

```sh
git clone https://gitlab.liris.cnrs.fr/pactole/coq-pactole.git path/to/coq-pactole
git -C path/to/coq-pactole checkout aa062c4d85ca7d814a8c80db33f447f096bdf7ec
PACTOLE=path/to/coq-pactole bash coq/build.sh
```

Run the last command from the result directory. A clean build prints
`Closed under the global context` for the main theorem. The formal proof
uses no axioms.
