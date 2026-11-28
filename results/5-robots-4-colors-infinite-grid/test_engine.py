import sys, sim, engine
from engine import Aff, Cluster, State
a = sim.parse(sys.argv[1]); T = int(sys.argv[2]); M = 8
st = State([Cluster(Aff(0), Aff(0), list(a.init.items()))])
g = engine.run(a, st, M, lambda s: s.time.k >= T, max_events=10**6)
cov = g.check_and_cover()
print('nodes', len(g.nodes), 'terminals', len(g.terminal))
# guaranteed coverage (concrete) vs simulator branch 0 coverage up to min terminal time
tmin = min(g.nodes[k].time.k for k in g.terminal)
vis = sim.coverage(sim.run(a, tmin, 0))
for k in list(g.terminal)[:3]:
    cells = set()
    for r in cov[k]:
        if r[0] == 'pt': cells.add((r[1].k, r[2].k))
        else:
            _, x, y, vx, vy, n = r
            for j in range(n.k): cells.add((x.k + j*vx, y.k + j*vy))
    print('terminal t', g.nodes[k].time.k, 'guaranteed cells', len(cells), 'sim(branch0, t=%d) cells' % tmin, len(vis), 'guaranteed subset of sim-at-later?', len(cells - sim.coverage(sim.run(a, g.nodes[k].time.k + 150, 0))))
