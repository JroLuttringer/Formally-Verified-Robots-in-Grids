# Can five robots explore the infinite grid with three colors?

**Open.** Same model as [the 4-color result](../5-robots-4-colors-infinite-grid/): 5 robots, fully synchronous, visibility 1, no chirality. 4 colors are enough, and 2 are needed.

## What is known

1. **Turns need an adversary choice (proved).** Call a *cross* one row plus one column. If three robots lie on a cross and no other robot is near, then without a rule where the adversary picks the move, they stay on that cross. A walking pair that meets one beacon is on such a cross. So it cannot move to the next column without an adversary choice. Proof: Section 9 of the [4-color paper](../5-robots-4-colors-infinite-grid/paper/five-robots-four-colors.pdf).
2. **Our moves need 4 colors.** With the exact moves of the 4-color algorithm, the walk and the pebble meetings fit in 3 colors, but the turns do not (SAT, [relabel2.py](../5-robots-4-colors-infinite-grid/relabel2.py)).
3. **Fast pair, 6,156 starting layouts: nothing found.** A search with capped depth, so not a proof ([search/synth2.py](search/synth2.py)).
4. **Pair that changes state: ruled out.** The pair changes color when it passes the pebble, so it can tell the pebble from the beacon. Then every lone robot must have the color of the pair's front robot. There are 43 ways to do the pebble meeting within 14 rounds. For each one, a SAT solver shows the marker meeting cannot be done within 40 rounds ([search/enum_p.py](search/enum_p.py), logs in [search/](search/)).

## Ideas not tried yet

- A pair whose back robot changes color while walking (as in the 4-color algorithm), with only 3 colors in total.
- Another way to measure the explored area than a pebble that climbs.
- A walking group of three robots.

The search code needs Python with `python-sat`. `cegis_ps.py` and `enum_p.py` are the latest experiments.
