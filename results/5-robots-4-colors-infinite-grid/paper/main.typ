#import "lib.typ": *
#import "figs.typ": *

#set document(title: "Five robots with four colors explore the infinite grid")
#set page(paper: "a4", margin: (x: 2.2cm, y: 2.2cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt)
#set par(justify: true)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => block(above: 1.6em, below: 0.9em, it)

#let lemma-counter = counter("lemma")
#let lemma(name: none, body) = {
  lemma-counter.step()
  block(above: 1em, below: 1em)[*Lemma #context lemma-counter.display().* #if name != none [_(#name)._] #body]
}
#let proof(body) = block(below: 1em)[_Proof._ #body #h(1fr) $square$]
#let fig(body, caption) = figure(body, caption: caption, kind: image, supplement: "Figure")

#align(center)[
  #text(17pt, weight: "bold")[Five robots with four colors explore the infinite grid]
  #v(0.3em)
  #text(11pt)[Synchronous robots, visibility range 1, no chirality]
  #v(0.6em)
  Jean-Romain Luttringer #h(1em) · #h(1em) November 2026
]

#v(1em)

#block(inset: (x: 1.5em))[
  *Summary.* Bramas, Lafourcade and Devismes showed that 5 robots with 12 colors can explore the infinite grid in their model (fully synchronous, each robot sees only its 4 neighbours, no common sense of direction or handedness). They asked how many colors are really needed. We give an algorithm for 5 robots with *4 colors* and prove that it works. The best known lower bound is 2 colors, so the answer is now 2, 3 or 4. We also explain why 3 colors is hard (@s-three).
]

= The result

We use the model of the paper _Infinite grid exploration with synchronous myopic robots without chirality_ by Q. Bramas, P. Lafourcade and S. Devismes (Discrete Applied Mathematics 375, 2025). In Section 7 of that paper, the authors ask for the smallest number of colors that 5 robots need. Their algorithm uses 12 colors.

#block(inset: (x: 1em), stroke: (left: 1.5pt + luma(150)))[
  *Theorem.* The 5-robot algorithm with 4 colors described in this note solves perpetual exploration of the infinite grid: in every execution, every node is visited infinitely often.
]

Like the 12-color algorithm, ours has exactly one rule where the adversary picks the move (Section 3). The 46 rules are listed in Appendix A. The file `5-robots-4-colors.web-algo` can be loaded in Bramas's online simulator at #link("https://robots.app.bramas.fr")[robots.app.bramas.fr].

The proof is a case analysis. Each case is small and is shown in a figure, so a reader can check it by hand. Every figure in this note was generated directly from a simulation of the rules. No step needs a computer to be checked. The whole proof was also checked by a computer program (@s-check).

= The model in a few lines

- The robots live on the nodes of the infinite grid $ZZ^2$. Time goes in rounds. In every round, all robots look, compute and move at the same time.
- A robot sees its own color and the colors of its 4 neighbours (or that a neighbour is empty). It sees nothing further away.
- The robots have no common compass and no common handedness. A rule is written for one view, but it applies to that view in all 8 positions you get by turning it or mirroring it. The move turns or mirrors in the same way.
- If a view is symmetric, two different moves can match it. The adversary then chooses which one happens.
- Two robots may never end a round on the same node, and may never swap places.
- The designer chooses the starting configuration. *Perpetual exploration* means that every node is visited infinitely often.

In the figures, the 4 colors A, B, C, D are drawn red, blue, green and yellow. "Up" means increasing $y$. Each small picture is one round. The numbers on the left are rows, the numbers below are columns.

= Three basic facts

#lemma(name: "a robot alone stays still")[
  A robot with no neighbour does not move. It keeps its color, except that a D turns into an A.
]
#proof[These are the four rules for a robot that sees nothing (first rule of each color in Appendix A).]

#lemma(name: "the walking pair")[
  Take two neighbouring robots, a D and an A, with no other robot at distance 2 or less from them. Two rounds later they are again a D and an A, both moved by one node in the direction that goes from the D to the A.
]
#proof[
  In the first round, the D sees only the A and turns into a C without moving; the A sees only the D and does nothing. In the second round, the C sees only the A: it moves towards it and turns back into a D. At the same time, the A sees only the C and moves one step away from it. No other rule applies, because no third robot is close enough to be seen.
]

#fig(walk, [The walking pair (Lemma 2). It moves one node every two rounds.]) <f-walk>

The next fact is what lets us cut an execution into small pieces.

#lemma(name: "far apart robots do not interact")[
  Assume that during some rounds a group $W$ of robots stays inside a rectangle $Q$. Assume every other robot is alone and at distance at least 2 from $Q$. Then the robots of $W$ move exactly as if the other robots were not there, and the other robots stay still.
]
#proof[
  A robot sees only nodes at distance 1. A robot of $W$ is inside $Q$, and every other robot is at distance at least 2 from $Q$, so they never see each other. The other robots are alone, so by Lemma 1 they stay still. So they stay at distance at least 2 from $Q$ for the whole time.
]

*The one adversary choice.* Only one rule leaves a choice to the adversary: a B that sees exactly one robot, also a B, beside it. That view is symmetric, so the B can step to either side; it turns into an A. In all the executions below, this rule is used once in some events, and the two choices always give the same configuration, *one of them two rounds later*. The slow choice makes the robots do a small loop of two rounds. @f-det shows this at the top of a trip. So the adversary cannot change what happens. It can only add a delay of 2 rounds, once per use of this rule. From now on we draw the fast choice.

#fig(
  grid(columns: 2, column-gutter: 2em, align: bottom,
    [#detTFast #v(2pt) #align(center, text(8pt)[fast choice])],
    [#detTSlow #v(2pt) #align(center, text(8pt)[slow choice])]),
  [The adversary choice during event T (Figure 5). At round $t$, the B on the right sees a single B beside it, so it may step up or down. With the slow choice, the picture at round $t+3$ is the picture of the fast choice at round $t+1$.],
) <f-det>

= The shape that repeats

All the work is done by one shape. We call it $S(a, b)$. Up to rotation, mirroring and translation, it is:

- a *bottom beacon* A at $(0, 0)$;
- the *walking pair*: a D at $(0, 8)$ and an A at $(0, 9)$;
- a *pebble* C at $(-1, a)$;
- a *top beacon* A at $(-1, a + b)$.

So the pebble is at height $a$, and the top beacon is $b$ rows above the pebble. In everything below, $a$ and $b$ are odd.

#fig(
  grid(columns: 2, column-gutter: 3em, align: bottom,
    [#shapeS #align(center, text(8pt)[$S(13, 7)$])],
    [#shapeS2 #align(center, text(8pt)[after one trip: $S(15, 5)$, moved by 2])]),
  [The shape $S(a, b)$ and what one trip does to it (Lemma 4).],
) <f-shape>

= One trip

#lemma(name: "trip")[
  Let $a >= 9$ and $b >= 5$ be odd. Start from $S(a, b)$. After $4(a + b) - 5$ rounds, plus at most 4 rounds of adversary delay, we get $S(a + 2, b - 2)$, in the same orientation, moved 2 columns to the right. During the trip, every node of column 1 between rows $0$ and $a + b$ is visited, and every node of column 0 between rows $8$ and $a + b$ is visited.
]

The trip has four *events* where robots meet, linked by stretches where the pair just walks (Lemma 2):

+ The pair walks up column 0.
+ *Event P* (@f-P). The pair passes the pebble. The pebble disappears from column $-1$, and a *marker* B stays behind at $(1, a)$. The pair goes on up.
+ The pair walks up column 0.
+ *Event T* (@f-T). The pair reaches the top beacon. The top beacon moves from $(-1, a+b)$ to $(1, a+b)$, and the pair turns around and walks down column 1.
+ The pair walks down column 1.
+ *Event M* (@f-M). The pair meets the marker B, which is in its own column. The marker is replaced by a pebble C at $(1, a + 2)$. The pair goes on down.
+ The pair walks down column 1.
+ *Event B* (@f-B). The pair reaches the bottom beacon. The bottom beacon moves from $(0, 0)$ to $(2, 0)$, and the pair turns around and walks up column 2.
+ The pair walks up column 2 until it is at rows 8 and 9.

Now the bottom beacon is at $(2, 0)$, the pebble at $(1, a + 2)$ and the top beacon at $(1, a + b)$. Seen from the new bottom beacon, this is exactly $S(a + 2, b - 2)$.

Note that robots do not keep their roles. For example, in event P the old pebble joins the pair and a robot of the pair stays behind as the marker. Only positions and colors matter, so this is not a problem.

#fig(evP, [Event P. The pebble C is at row $a$, column $-1$. At the end, a marker B is at $(1, a)$ and the pair walks up.]) <f-P>
#fig(evT, [Event T. The top beacon is at row $a+b$, column $-1$. It ends up at $(1, a+b)$, and the pair walks down column 1. The adversary choice happens here (@f-det).]) <f-T>
#fig(evM, [Event M. The marker B at $(1, a)$ is replaced by a pebble C at $(1, a+2)$.]) <f-M>
#fig(evBt, [Event B. The bottom beacon moves from $(0,0)$ to $(2,0)$, and the pair walks up column 2. The adversary choice happens here too, with the same 2-round loop.]) <f-B>

#proof[
  _Each event._ The figures show every round of each event. Each picture contains every robot that is at distance 2 or less from a moving robot. One can check each step against the rules of Appendix A, keeping in mind that rules apply in all 8 orientations.

  _The events do not disturb each other._ We use Lemma 3. For each event we give its rectangle (without the empty border drawn in the figures) and the other robots, which are all alone:
  #align(center, table(
    columns: 4, inset: 5pt, stroke: 0.4pt + luma(160),
    [*event*], [*rectangle (columns × rows)*], [*other robots*], [*distance to rectangle*],
    [P], [$[-1, 1] times [a-2, a+2]$], [beacons $(0,0)$ and $(-1, a+b)$], [$a - 2 >= 7$ and $b - 2 >= 3$],
    [T], [$[-1, 1] times [a+b-3, a+b+1]$], [bottom beacon, marker $(1, a)$], [$>= 10$ and $b - 3 >= 2$],
    [M], [$[1, 1] times [a-1, a+3]$], [beacons $(0,0)$ and $(1, a+b)$], [$a >= 9$ and $b - 3 >= 2$],
    [B], [$[0, 2] times [-1, 3]$], [pebble $(1, a+2)$, top beacon], [$a - 1 >= 8$ and more],
  ))
  All distances are at least 2 because $a >= 9$ and $b >= 5$. Between two events, the pair is at distance at least 3 from every other robot, so it walks as in Lemma 2 and the others stay still.

  _Small values._ When $a = 9$, the shape $S(9, b)$ is exactly the picture at round $t+2$ of @f-P: the trip simply starts in the middle of event P. When $b = 5$, event M starts right after event T ends, with no walk between them (@f-b5 in Appendix C shows the two together). Nothing else changes.

  _Visited nodes._ The pair walks up column 0 from row 8 to the top, and down column 1 from the top to row 0, so it visits the nodes listed in the lemma.

  _Time and adversary._ The adversary choice happens once in event T and once in event B. Each slow choice adds 2 rounds (@f-det). The exact number of rounds does not matter for the proof; only that it is finite.
]

= The corner

When $b$ reaches 3, the pebble is just below the top beacon, and the robots turn around.

#lemma(name: "corner")[
  Let $a >= 11$ be odd. Start from $S(a, 3)$. After $22a + 73$ rounds, plus at most 20 rounds of adversary delay, we get the shape $S(9, a - 4)$ turned by 180°, whose bottom beacon is at $(-7, a + 5)$.
]

#proof[
  The corner is a fixed sequence of 15 events. Between them, the pair walks the full height of the shape, up or down a column, as in a trip. Ten events happen at the top (rows $a - 5$ and above). The other five happen at the bottom, and each is event B of a trip or its mirror image. In order:

  + The pair meets the pebble and the top beacon, which are now close. They become two D's stacked at $(1, a+2)$ and $(1, a+3)$. The pair walks down column 1.
  + Event B: the bottom beacon moves to $(2, 0)$; the pair walks up column 2.
  + The pair meets the two D's. They become a marker B at $(0, a+4)$ and a top beacon A at $(1, a+5)$. The pair walks down column 1.
  + Event B mirrored: the bottom beacon moves back to $(0, 0)$; the pair walks up column 0.
  + The marker moves to $(-2, a+2)$, the top beacon to $(-1, a+5)$. The pair walks down column $-1$.
  + Event B mirrored: bottom beacon to $(-2, 0)$; up column $-2$.
  + The marker moves to $(-4, a)$, the top beacon to $(-3, a+5)$. Down column $-3$.
  + Event B mirrored: bottom beacon to $(-4, 0)$; up column $-4$.
  + The pair meets the marker in its own column. The marker is replaced by a pebble C at $(-4, a-2)$. The pair goes on up.
  + The top beacon moves to $(-5, a+5)$. The pair walks down column $-5$.
  + The pair passes next to the pebble. The pebble is replaced by a marker B at $(-6, a-2)$. The pair goes on down.
  + Event B mirrored: bottom beacon to $(-6, 0)$; up column $-6$.
  + The pair meets the marker in its own column. It is replaced by a pebble C at $(-6, a-4)$. The pair goes on up.
  + The top beacon moves to $(-7, a+5)$. The pair walks down column $-7$.
  + The pair arrives next to the pebble.

  At this point the robots are: an A at $(-7, a+5)$, the pair D at $(-7, a-3)$ and A at $(-7, a-4)$, a pebble C at $(-6, a-4)$, and the old bottom beacon A at $(-6, 0)$. Turned by 180° around $(-7, a+5)$, this is $S(9, a-4)$: the pair is 8 and 9 rows below the beacon, the pebble is 9 rows below and one column to the side, and the A at $(-6, 0)$ is $a+5$ rows below.

  Every event is drawn in Appendix B, and the full positions after each event are in @t-corner. As in the trip, every event happens inside a small rectangle. The top events stay in rows $a-5$ and above, and the bottom events stay in rows 3 and below, so they are far apart when $a >= 11$. Inside the top area, the robots that stay still during an event are at distance at least 4 from its rectangle (see @t-corner and Appendix B). So Lemma 3 applies as in the trip. The rule with the adversary choice is used 10 times during the corner, and each use is a 2-round loop as in @f-det.
]

#figure(
  table(columns: 2, inset: 4pt, stroke: 0.4pt + luma(160), align: (center, left),
    [*after event*], [*positions of the 5 robots (frame of the starting $S(a, 3)$)*],
    [start], text(9pt, cornerStart),
    ..cornerTable.map(r => (r.at(0), text(9pt, r.at(1)))).flatten()),
  caption: [Positions during the corner, for any odd $a >= 11$. Rows near the top are written relative to $a$.],
  kind: table,
) <t-corner>

= The start

The robots start in the shape $S(9, 5)$ (@f-start). The model lets the designer choose the starting configuration, and the 12-color algorithm of Bramas et al. also starts directly in its own repeating shape.

#fig(shapeStart, [The starting configuration: the shape $S(9, 5)$.]) <f-start>

= Putting it together

Let $N = a + b$ be the total height of a shape. A *half-phase* goes from $S(9, N - 9)$ to the corner:

$ S(9, N-9) -> S(11, N-11) -> dots.c -> S(N-3, 3) $

by trips (Lemma 4), and then the corner (Lemma 5) gives $S(9, N - 7)$ turned by 180°, whose total height is $N + 2$. The robots start in $S(9, 5)$, so the first half-phase has $N = 14$. Every trip has $a >= 9$ and $b >= 5$, and every corner has $a = N - 3 >= 11$, so Lemmas 4 and 5 apply. By induction, the execution goes on forever through half-phases with $N = 14, 16, 18, dots$

*Where the shapes are.* Say a half-phase starts with its bottom beacon at $(X, Y)$, in the orientation of @f-shape. Its $(N-12)\/2$ trips move the shape $N - 12$ columns to the right. The corner then puts the next bottom beacon at $(X + N - 19, Y + N + 2)$, turned by 180°. Doing the same computation for that half-phase (now everything is turned by 180°, and the height is $N + 2$) brings the next bottom beacon to $(X - 2, Y - 2)$, in the first orientation again, with height $N + 4$.

*What gets visited.* By Lemma 4, the first half-phase visits all nodes in columns $X$ to $X + N - 13$ and rows $Y + 8$ to $Y + N$. The second half-phase, which is turned by 180°, visits all nodes in columns $X - 8$ to $X + N - 19$ and rows $Y$ to $Y + N - 6$. Together, these two half-phases visit every node of the rectangle

$ R(X, Y, N) = [X, X + N - 19] times [Y, Y + N]. $

The next pair of half-phases visits $R(X - 2, Y - 2, N + 4)$, which is bigger by 2 on every side. So any given node lies in all the rectangles from some point on, and it is visited again in every later pair of half-phases. This proves the theorem. #h(1fr) $square$

#fig(image("overview.svg", width: 55%), [Nodes visited during the first 60,000 rounds, colored by the round of the first visit. The dots are the robots at round 60,000.]) <f-over>

= Can 3 colors work? <s-three>

We do not know. Here is what we found.

#lemma(name: "a pair and one robot stay on a cross")[
  Call a *cross* the union of one row and one column. Assume that three robots lie on a cross, and that no other robot comes within distance 2 of them. Then, as long as no rule with an adversary choice is used, the three robots stay on this cross.
]
#proof[
  We show that one round keeps every robot on the cross. Look at one robot.
  - If it sees nothing, it does not move.
  - If it sees exactly one robot, its view does not change when we mirror it along the line through the two robots. So, without an adversary choice, it can only move along that line. Two neighbouring nodes of a cross are both on its row or both on its column, so this line is the row or the column of the cross.
  - If it sees two robots on opposite sides, the same argument works with the line through the three of them.
  - If it sees two robots at a right angle, it has neighbours both on the row and on the column of the cross, so it is at the center of the cross. Each neighbour of the center is on the cross.
  A robot sees at most two others, so these are all the cases.
]

When a walking pair first sees a beacon (or a pebble), the three robots lie on a cross: the column of the pair and the row of the beacon. So, by Lemma 6, if no adversary choice is used, the pair can only leave along its own column or along the beacon's row. It can never walk down the next column. So a turn where the pair meets a single beacon needs an adversary choice. Our algorithm and Bramas's both have one. In both, the other two robots are far away during a trip, so no fourth robot is in view to help.

The adversary choice must also be harmless: both choices must lead to the same result, as in @f-det. Fitting this into 3 colors is where every attempt failed.

- *Our moves.* The walk and the meetings with the pebble and the marker can be done with 3 colors and exactly the moves of our algorithm. The turns cannot: they need the 4th color.
- *A fast pair.* We tried a pair that moves one node every round, using two colors, with the third color free for the other robots. A search over 6,156 starting layouts, with up to 2 million search steps each, found no algorithm that keeps exploring. This search had limits, so it is not a proof.
- *A pair that changes state.* With a fast pair, the pair cannot tell a pebble from a beacon if they have the same color. So we let the pair change color when it passes the pebble. In this design, every robot that the pair meets must have the color of the pair's front robot: otherwise, it looks exactly like the back robot of a walking pair, follows the front robot, and crashes into it. There are 43 ways to do the pebble meeting in at most 14 rounds. For each of them, a SAT solver shows that the meeting with the marker cannot be done within 40 rounds.

So a 3-color algorithm, if there is one, needs a different idea. Examples are a pair whose back robot changes color while walking, as in ours but with fewer colors, or a different way to count the size of the explored area.

= How this was checked <s-check>

- *Finding the algorithm.* We kept the exact moves of Bramas's 12-color algorithm and asked a SAT solver for a coloring with fewer colors that still produces these moves. Four colors is the smallest that works for these moves. Three colors would need a new way of moving.
- *Checking the proof by computer.* A symbolic program checks Lemmas 4 and 5 for all values of $a$ and $b$ at once, and the first half-phases one by one, for every adversary choice. It treats robots that are far apart separately, and it treats the walking pair as moving one node per two rounds. The same program also checks Bramas's 12-color algorithm, which is a good test of the program.
- *Checking the figures.* All figures and all positions in this note were produced by a simulator that applies the rules directly. As a further test, we compared the events of every trip with $9 <= a <= 43$ and $7 <= b <= 43$, and of every corner with $11 <= a <= 81$, against the general pictures shown here, for every adversary choice. They match. We also checked that every adversary choice in these trips and corners is a 2-round loop as in @f-det.
- *Another simulator.* Bramas's own simulator runs the algorithm with no collision and uses all 46 rules.
- *Tools.* This work was done with the help of an AI assistant (Claude, by Anthropic). The programs are available on request. A formal proof in Coq is in progress.

#pagebreak()
#heading(numbering: none)[Appendix A: the 46 rules]

Each rule shows a view: the robot in the middle (grey) and its 4 neighbours. An empty square means an empty node. After the view come the move (↑, ↓, ←, →, or · for staying) and the new color. A rule also applies to every rotation and mirror image of its view, with the move turned in the same way. A view that matches no rule never happens in the executions above.

#grid(columns: 6, column-gutter: 4pt, row-gutter: 6pt, ..rulesList)

#heading(numbering: none)[Appendix B: the corner, event by event]

The pictures use the frame of the starting shape $S(a, 3)$. Rows near the top are written relative to $a$.

#for (i, c) in corners.enumerate() [
  #block(breakable: false, below: 1.2em)[
    *Corner event #(i + 1).* #v(2pt)
    #c
  ]
]

#heading(numbering: none)[Appendix C: the trip when $b = 5$]

#fig(evTM5, [When $b = 5$, events T and M (@f-T and @f-M) come right after each other.]) <f-b5>
