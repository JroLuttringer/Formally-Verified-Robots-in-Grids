# Split-v2: 2 robots with 2 colors explore every finite grid

Date: 2026-11-28. Computer-assisted proof. Every computational step is in `tools/prove_all.py`, which runs in about a minute and ends with `ALL CHECKS PASSED` (log: `out/prove_all.log`).

## Context

ICDCN'21, Thm 3.5 (Sec. 3, HAL PDF p. 6): "The PFGE problem is not solvable with two robots, two colors and visibility range one."

**Theorem.** Split-v2 is a well-defined algorithm with 2 robots, 2 colours and visibility range 1 (FSYNC, common chirality, self-inconsistent rotations). With the initial configurations below, it solves PFGE on every grid with at least 2 lines and 2 columns. This contradicts Theorem 3.5 of ICDCN 2021, quoted above. The authors have been informed.

* **Rules:** 27 rules, listed in `out/2-robots-2-colors-split-v2.web-algo`.
* **Initial configuration per grid** (the paper allows Init(G) to be chosen per grid, Sec. 2):
  * m ≥ 3 lines, n columns: B at ((n−1)/2, (m−1)/2) rounded down, with R east of it;
  * m = 2: B at (0,0) and R at (1,1); for the 2×2 grid, R at (0,0) and R at (1,1).
* A grid with m > n is a rotated n×m grid. A well-defined algorithm is rotation-equivariant, so it is enough to take m ≤ n.
* The algorithm is well-defined: every view that is symmetric under rotation is mapped to "idle". So each execution is unique, and the adversary has no choice to make.

## Proof

### F. Small grids (finite check)

There are 55 grids with 2 ≤ m ≤ n ≤ 11. Each is checked by exact round-by-round simulation until the configuration repeats. The repeating cycle visits every node.

(Separately, `tools/validate_fix.py`, `validate_big.py` and `validate_thin.py` checked every grid with both sides from 2 to 80, and every grid with up to 9 lines and up to 400 columns.)

### The symbolic engine (`tools/symeng.py`, `tools/lia.py`)

A **departure** is a round where both robots move in the same direction g, with the red robot directly behind the blue one, and a wall behind the red one. Rotate so that g points East. A departure is then D(W,H,y): a grid of width W and height H, red at (0,y), blue at (1,y).

The engine runs the algorithm with W, H, y (or n) as integer symbols:

* **Case splits.** Every wall or adjacency question is an equality between affine expressions. When the answer depends on the parameters, the run splits into the three cases <, =, >. The case "=" substitutes the solved variable. Parities are split as v = 2v′ + r.
* **Infeasible cases** are pruned with Fourier–Motzkin elimination plus integer tightening. This is sound: "infeasible" is always correct. A missed infeasibility only adds an extra case.
* **Acceleration.** When neither robot changes colour, the engine jumps to the first round at which an "atom" can change. An atom is a robot reaching a wall line, or the robots' relative offset reaching −2..2 on either axis. Until then every view, and hence every move, is the same. This covers collisions and edge swaps too, which need an offset in −2..2.
* **Cross-check.** On 300 random concrete departures, the engine gives exactly the same result as round-by-round simulation (`tools/test_symeng.py`).

### A. Generic step (W, H ≥ 12, 2 ≤ y ≤ H−1)

8 cases, all of which end in a departure from the opposite wall:

* D(W,H,y) → D(W,H,y−1) when 2 ≤ y ≤ H−3;
* D(W,H,y) → D(W,H,H−3) when y = H−2 or y = H−1.

Within the step:

* the pair crosses the whole row y;
* at the far wall it splits; one robot walks to each corner, so the whole arrival wall is visited;
* the robots turn back at the corners and meet again on the next row.

### K. Bounce lemma (proved by hand, checked numerically)

From D(W,H,1) the engine reaches, in all cases, the state S0:

* in the SE corner c = (W−1,0), the blue robot is about to walk West;
* its neighbour at (W−1,1) is red and about to walk North.

From then on each robot sees only walls, until they are adjacent again.

* **Walker motion.** By the corner rules, a lone robot walks along its wall and reverses in the same round in which it reaches an end. Let u_A be the row of A, and u_B = W−1−x_B. Then u_A(τ) = tri_H(τ+1) and u_B(τ) = tri_W(τ). Here tri_L is the triangle wave on {0, …, L−1}, with period P = 2(L−1).
* **When they can meet.** Their walls share only the corner. So they are adjacent exactly when (u_A,u_B) = (1,0) or (0,1). They are on the same node exactly when (u_A,u_B) = (0,0).
* **Residues.** Let P_A = 2(H−1), P_B = 2(W−1), and Λ = lcm(P_A, P_B).
  * u_A = 0 ⇔ τ ≡ −1 (mod P_A);
  * u_A = 1 ⇔ τ ≡ 0 or −2 (mod P_A);
  * u_B = 0 ⇔ τ ≡ 0 (mod P_B);
  * u_B = 1 ⇔ τ ≡ ±1 (mod P_B).
* **No collision.** Being on the same node needs τ ≡ −1 (mod P_A) and τ ≡ 0 (mod P_B). That is impossible, because both moduli are even.
* **Four contact types:**
  * (a) τ ≡ 0, 0, which gives τ ∈ ΛZ;
  * (b) τ ≡ −2, 0, possible only if g = gcd(P_A,P_B) divides 2;
  * (c) τ ≡ −1, +1, possible only if g divides 2, and then its solution is (b)'s plus 1;
  * (d) τ ≡ −1, −1, which gives τ ≡ −1 (mod Λ).
* **If gcd(H−1, W−1) ≥ 2**, then g ≥ 4. The first contact is (d), at τ = Λ−1, which comes before (a) at Λ. This is state **IV**: A (blue) is at c, and B (red) is at (W−2,0).
* **If gcd(H−1, W−1) = 1**, then g = 2. The first contact is (b), at some τ_b in (0,Λ), which is not Λ−1. This is state **I**: A (blue) is at (W−1,1), and B (red) is at c.
* **Colours.** In both states, each walker's colour is the one for its direction of travel. This needs both walls to have length at least 3.
* **Wall coverage.** Before contact, each walker has walked its whole wall at least once. The first contact comes at τ ≥ P_A − 2, and A reaches the far end at τ = H−2.
* **Numerical check.** The predicted contact time and state match simulation for every W, H from 3 to 80 (6,084 grids).

### B. Row-1 step (W, H ≥ 12)

From state I and from state IV, the engine reaches the same next departure, D(H,W,W−2): a turn of 90° (the next departure is from the S wall, heading North in the old frame). Before that departure, the pair walks along rows 0 and 1. The engine treats the bounce by continuing from both contact states. That over-approximates what happens, so it is sound.

### C. Start (W, H ≥ 12)

Splitting on the parities of W and H, the first departure is D(W,H,⌊H/2⌋−1), and 1 ≤ ⌊H/2⌋−1 ≤ H−2.

### Large grids (both sides ≥ 12)

By A, B and C, the departures enter the cycle

D(W,H,H−2) → D(W,H,H−3) → … → D(W,H,1) → D(H,W,W−2) → … → D(H,W,1) → D(W,H,H−2).

**Rotation of the frame.** Each generic step turns the frame by 180°, and each row-1 step by 90°. One trip round the cycle therefore turns it by 180(H−3) + 90 + 180(W−3) + 90 ≡ 180(H+W+1) (mod 360).

**Rows crossed in the horizontal phase.** Fix the frame of the first departure of that phase. Departure k (k = 0..H−3) is on row H−2−k if k is even, and on row k+1 if k is odd.

* If H is odd, these are all rows 1..H−2.
* If H is even, they are the even rows 2..H−2.

The same holds for the columns in the vertical phase, with W in place of H.

**Walls.** Generic steps alternate sides, so the walkers cover the W and E walls (horizontal phase) and the N and S walls (vertical phase).

**Coverage:**

* **H odd.** Every row 1..H−2 is crossed in full, and rows 0 and H−1 are walked. So every node is visited.
* **W odd.** Same argument with the columns.
* **Both even.** H+W+1 is odd, so the cycle turns by 180°. The next trip mirrors the previous one: it crosses the odd rows 1..H−3 and the odd columns 1..W−3. Together with the walls, every node is visited.

Every node is visited in every period, so it is visited infinitely often.

### T. Thin grids (3 ≤ m ≤ 11 lines, n ≥ 12 columns)

There are two kinds of departure:

* "long" departures L(y) = D(n,m,y), with y concrete;
* "short" departures S(y) = D(m,n,y), with y symbolic.

The engine (with the bounce lemma, n symbolic, both parities of n) shows the following.

* **Chain step.** S(y) → S(y−1) for 2 ≤ y ≤ n−3, from the opposite wall each time.
* **Single cycle.** From the start, the departures reach one cycle. It contains:
  * the chain S(n−2) → … → S(1);
  * the long departures L(1), …, L(m−2).

  The cycles for every m and both parities of n are listed in `out/prove_all.log`.
* **m odd, or m and n both even.** The long departures cross every inner row (counting the 180° mirrored copy when the cycle turns). The short-frame walkers walk rows 0 and m−1.
* **m even and n odd.** The chain crosses every inner column, by the same parity argument as for large grids. Columns 0 and n−1 are walked:
  * by the walkers of the long-frame step;
  * by the bounce walker, which walks its whole wall.

### T2. Two lines (n ≥ 12)

The symbolic state repeats exactly, for every n. During that cycle:

* one robot walks row 0 from x = 0 to n−1 and back;
* the other robot does the same on row 1.

Every grid falls into F, T2, T, or the large case. ∎

## What this proof rests on

* **Not machine-checked.** This is a computer-assisted proof written in Python, not a proof in Coq or Lean. Its trusted base is:
  * the simulator and rule table (`fast2.py`), checked against Bramas's own simulator on 4 grids for Split-v2 (3×7, 3×12, 2×9, 10×10);
  * the symbolic engine and the arithmetic module (`symeng.py`, `lia.py`), checked against concrete runs;
  * the hand-proved bounce lemma, checked numerically up to 80;
  * the coverage arguments above, which are by hand.
* **Independent checks:**
  * 11,575 concrete departure-to-departure transitions on random grids from 12×12 to 45×45 all follow the proved maps (`tools/check_macro.py`);
  * plain simulation explores every grid up to 80×80, and every grid with up to 9 lines and up to 400 columns.
