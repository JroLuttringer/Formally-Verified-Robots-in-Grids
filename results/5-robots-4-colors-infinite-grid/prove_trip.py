import sys, sim, engine
from engine import Aff, Cluster, State
a = sim.parse(sys.argv[1]); M = 8
g1, g2 = Aff.sym('g1'), Aff.sym('g2')
# clusters: bottom beacon Bb at (0,0); group; pebble at (dxP, g1); top beacon at (dxT, g1+g2)
def make(Bb, G, Gpos, P, Ppos, Bt, Btx, g1, g2):
    return State([Cluster(Aff(0), Aff(0), Bb),
                  Cluster(Aff(Gpos[0]), Aff(Gpos[1]), G),
                  Cluster(Aff(Ppos), g1, P),
                  Cluster(Aff(Btx), g1 + g2, Bt)])
# from round 15103 of the 4-color run (Bb at (11,-20)):
Bb = [((0, 0), 'A')]; G = [((0, 0), 'D'), ((0, 1), 'A')]; P = [((0, 0), 'C')]; Bt = [((0, 0), 'A')]
S = make(Bb, G, (0, 8), P, -1, Bt, -1, g1, g2)
start_shape = None
def shape(s):
    # local shape: patterns + concrete offsets of the group relative to the bottom beacon
    if len(s.cl) != 4: return None
    cs = sorted(s.cl, key=lambda c: (len(c.pat), repr(c.pat)))
    return tuple(c.pat for c in cs)
def stop(s):
    if s.time == Aff(0): return False
    if len(s.cl) != 4: return False
    # find the group (2 robots) and the cluster with min y (bottom beacon)
    grp = [c for c in s.cl if len(c.pat) == 2]
    if len(grp) != 1 or grp[0].pat != tuple(sorted(G)): return False
    bb = [c for c in s.cl if c is not grp[0]]
    bottom = None
    for c in bb:
        if all(c is d or engine.less(c.ay, d.ay) for d in bb):
            bottom = c
    if bottom is None: return False
    dx, dy = grp[0].ax - bottom.ax, grp[0].ay - bottom.ay
    return dx == Aff(0) and dy == Aff(8)
g = engine.run(a, S, M, stop, max_events=200000)
cov = g.check_and_cover()
print('graph nodes', len(g.nodes), 'terminals', len(g.terminal), 'theta needed', engine.THETA_NEEDED[0])
for k in g.terminal:
    s = g.nodes[k]
    print('final', s)
