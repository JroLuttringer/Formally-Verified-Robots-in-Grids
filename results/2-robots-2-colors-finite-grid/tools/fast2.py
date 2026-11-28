"""Fast exact simulator for 2 robots, range 1, common chirality, well-defined tables.

A rule table maps (colour, canonical view) -> (move in the canonical frame, new colour),
where a view is the 4-tuple of neighbour states (N, E, S, W) in {'.', 'W', 'R', 'B'}.
Views with no entry mean: idle, keep colour.  At range 1 opacity never matters.

For a grid, `grid_cycles` builds the whole functional graph over all configurations
(any two distinct nodes, any colours) and returns the good cycles (those covering every
node, reached without collision / edge swap / walking into a wall).  Init(G) may be any
configuration (ICDCN'21 Sec. 2: Init is a per-grid non-empty set), so a grid is solved
iff it has a good cycle.
"""
import sys
sys.path.insert(0, r'D:\PNP\robots\factcheck\tools')

NB = [(0, 1), (1, 0), (0, -1), (-1, 0)]          # N E S W
MV = {'idle': (0, 0), 'up': (0, 1), 'right': (1, 0), 'down': (0, -1), 'left': (-1, 0)}


def rot(v, k):
    """rotate a vector by k quarter turns counter-clockwise"""
    x, y = v
    for _ in range(k):
        x, y = -y, x
    return (x, y)


def canon(view):
    """view: tuple N,E,S,W.  Returns (canonical tuple, k) with view[i] = canon[(i-k)%4],
    i.e. the canonical frame rotated by k quarter turns ccw gives the global frame."""
    best = None
    for k in range(4):
        t = tuple(view[(i + k) % 4] for i in range(4))   # global dir (i+k) seen as local i
        if best is None or t < best[0]:
            best = (t, k)
    return best


def symmetric(t):
    return sum(1 for k in range(4) if tuple(t[(i + k) % 4] for i in range(4)) == t) > 1


class Table:
    def __init__(self, entries=None):
        self.e = dict(entries or {})      # (colour, canon tuple) -> (move vec, newcolour)

    def act(self, colour, view):
        t, k = canon(view)
        r = self.e.get((colour, t))
        if r is None:
            return (0, 0), colour, (colour, t)
        mv, nc = r
        # local frame: local direction i corresponds to global direction (i+k)%4,
        # i.e. a local vector is rotated by -k quarter turns ccw... compute via NB indices
        if mv == (0, 0):
            g = (0, 0)
        else:
            g = NB[(NB.index(mv) + k) % 4]
        return g, nc, None


def from_rules(rules):
    """convert lumi Rule objects (any rotation, well-defined) into a Table"""
    from lumi import Algo
    a = Algo(rules)
    ent = {}
    states = ['.', 'W', 'R', 'B']
    import itertools
    for c in 'RB':
        for t in itertools.product(states, repeat=4):
            if sum(1 for s in t if s in 'RB') > 1:
                continue
            if (t[0] == 'W' and t[2] == 'W') or (t[1] == 'W' and t[3] == 'W'):
                continue
            ct, k = canon(t)
            if ct != t:
                continue
            outs, hits = a.options(c, dict(zip(NB, t)))
            if not outs:
                continue
            assert len(outs) == 1, (c, t, outs)
            (mv, nc), = outs
            ent[(c, t)] = (mv, nc)
    return Table(ent)


def grid_graph(tab, m, n):
    """m lines (y), n columns (x).  state = (p, cp, q, cq) with p < q as node indices."""
    N = m * n

    def st(x, y):
        if 0 <= x < n and 0 <= y < m:
            return None
        return 'W'

    succ = {}
    missing = set()
    for p in range(N):
        px, py = p % n, p // n
        for q in range(p + 1, N):
            qx, qy = q % n, q // n
            for cp in 'RB':
                for cq in 'RB':
                    moves = []
                    for (ax, ay, ca, bx, by, cb) in ((px, py, cp, qx, qy, cq), (qx, qy, cq, px, py, cp)):
                        view = []
                        for dx, dy in NB:
                            x, y = ax + dx, ay + dy
                            if not (0 <= x < n and 0 <= y < m):
                                view.append('W')
                            elif (x, y) == (bx, by):
                                view.append(cb)
                            else:
                                view.append('.')
                        g, nc, miss = tab.act(ca, tuple(view))
                        if miss:
                            missing.add(miss)
                        moves.append(((ax + g[0], ay + g[1]), nc))
                    (a2, ca2), (b2, cb2) = moves
                    s = (p, cp, q, cq)
                    bad = None
                    for (x, y) in (a2, b2):
                        if not (0 <= x < n and 0 <= y < m):
                            bad = 'wall'
                    if bad is None and a2 == b2:
                        bad = 'collision'
                    if bad is None and a2 == (qx, qy) and b2 == (px, py):
                        bad = 'swap'
                    if bad:
                        succ[s] = bad
                        continue
                    i, j = a2[1] * n + a2[0], b2[1] * n + b2[0]
                    succ[s] = (i, ca2, j, cb2) if i < j else (j, cb2, i, ca2)
    return succ, missing


def cycles(succ):
    """all cycles of the functional graph (dead states excluded)"""
    color = {}
    cyc = []
    for s0 in succ:
        if s0 in color:
            continue
        path, pos = [], {}
        s = s0
        while True:
            if isinstance(s, str) or s in color:
                break
            color[s] = 1
            pos[s] = len(path)
            path.append(s)
            s = succ[s]
            if not isinstance(s, str) and s in pos:
                cyc.append(path[pos[s]:])
                break
        for u in path:
            color[u] = 2
    return cyc


def good_cycles(tab, m, n):
    succ, missing = grid_graph(tab, m, n)
    out = []
    for c in cycles(succ):
        cov = set()
        for (p, _, q, _) in c:
            cov.add(p); cov.add(q)
        if len(cov) == m * n:
            out.append(c)
    return out, missing


def load_split():
    import pickle
    from lumi import Rule
    from split2 import build, SPLIT
    ext = [Rule(c, p, mv, nc, nm) for c, p, mv, nc, nm in
           pickle.load(open(r'D:\PNP\robots\factcheck\out\split_extra.pkl', 'rb'))]
    return from_rules(build(SPLIT) + ext)


if __name__ == '__main__':
    tab = load_split()
    print('entries', len(tab.e))
    lo, hi, hi2 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    bad = []
    for m in range(lo, hi + 1):
        for n in range(2, hi2 + 1):
            g, _ = good_cycles(tab, m, n)
            if not g:
                bad.append((m, n))
    print('grids with NO good start (m lines x n cols):', bad)
