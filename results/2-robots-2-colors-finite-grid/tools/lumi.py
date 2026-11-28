"""Small FSYNC luminous-robot simulator for 2D finite grids / tori / infinite grid.

Model (as in Bramas et al.): robots look at all nodes within Manhattan distance
`rng`; a node's state is '.' (empty), 'W' (outside the finite grid = wall) or the
colour of the robot on it.  With `opaque=True`, a node strictly behind a robot on
a straight line from the observer is hidden ('?'); walls are never hidden (ICDCN'21,
Sec. 2: "a wall is never hidden behind a robot").

Robots have no common North but a common chirality: the adversary applies any of
the 4 rotations to each robot's view, independently for each robot and round
(self-inconsistent).  A rule (pattern, centre colour, move, new colour) applies to
a robot if the rotated pattern matches its globally oriented view; the global
destination is the rotated move.  If several (rule, rotation) pairs match with
different global outcomes, the adversary picks one (we enumerate them all).
If no rule matches, the robot stays idle with its colour (recorded as 'norule').
"""
import itertools
from collections import deque

ROTS = [((1, 0), (0, 1)), ((0, -1), (1, 0)), ((-1, 0), (0, -1)), ((0, 1), (-1, 0))]
MIRROR = ((-1, 0), (0, 1))


def app(g, v):
    return (g[0][0] * v[0] + g[0][1] * v[1], g[1][0] * v[0] + g[1][1] * v[1])


def mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def group(chirality=True):
    return ROTS if chirality else ROTS + [mul(r, MIRROR) for r in ROTS]


MOVES = {'idle': (0, 0), 'up': (0, 1), 'down': (0, -1), 'left': (-1, 0), 'right': (1, 0)}


class Rule:
    def __init__(self, center, pattern, move, newcolor=None, name=''):
        self.center = center          # colour of the robot
        self.pattern = pattern        # dict offset -> frozenset of allowed states
        self.move = MOVES[move] if isinstance(move, str) else move
        self.newcolor = newcolor or center
        self.name = name

    def __repr__(self):
        return 'Rule(%s)' % self.name


def parse_diamond(txt, rng, sets):
    """ASCII diamond -> {offset: allowed-set}.  Rows top to bottom; the centre
    character is at column rng of the (2*rng+1)-wide box after left-justifying
    each row to its offset.  `sets` maps a symbol to the allowed states."""
    lines = [l for l in txt.split('\n') if l.strip() != '' or False]
    assert len(lines) == 2 * rng + 1, (txt, lines)
    pat, center = {}, None
    for r, line in enumerate(lines):
        dy = rng - r
        w = rng - abs(dy)
        toks = line.strip().split() if ' ' in line.strip() else list(line.strip())
        assert len(toks) == 2 * w + 1, (txt, line, toks)
        for k, t in enumerate(toks):
            dx = k - w
            if (dx, dy) == (0, 0):
                center = t
            else:
                pat[(dx, dy)] = frozenset(sets.get(t, {t}))
    return center, pat


class World:
    """topology: ('grid', ncols, nrows) | ('torus', ncols, nrows) | ('inf',)"""

    def __init__(self, topo, rng, opaque=True):
        self.topo, self.rng, self.opaque = topo, rng, opaque
        self.offsets = [(dx, dy) for dx in range(-rng, rng + 1) for dy in range(-rng, rng + 1)
                        if 0 < abs(dx) + abs(dy) <= rng]

    def norm(self, p):
        if self.topo[0] == 'torus':
            return (p[0] % self.topo[1], p[1] % self.topo[2])
        return p

    def inside(self, p):
        if self.topo[0] == 'grid':
            return 0 <= p[0] < self.topo[1] and 0 <= p[1] < self.topo[2]
        return True

    def nodes(self):
        return [(x, y) for x in range(self.topo[1]) for y in range(self.topo[2])]

    def view(self, conf, p):
        v = {}
        for o in self.offsets:
            q = (p[0] + o[0], p[1] + o[1])
            if not self.inside(q):
                v[o] = 'W'
                continue
            q = self.norm(q)
            v[o] = conf.get(q, '.')
        if self.opaque:
            for o in self.offsets:
                if v[o] == 'W':
                    continue
                # hidden if a robot lies strictly between on a straight line
                if o[0] == 0 or o[1] == 0:
                    n = abs(o[0]) + abs(o[1])
                    u = (o[0] // n if o[0] else 0, o[1] // n if o[1] else 0)
                    for k in range(1, n):
                        b = (u[0] * k, u[1] * k)
                        if conf_state_raw(self, conf, p, b) not in ('.', 'W'):
                            v[o] = '?'
                            break
        return v


def conf_state_raw(world, conf, p, o):
    q = (p[0] + o[0], p[1] + o[1])
    if not world.inside(q):
        return 'W'
    return conf.get(world.norm(q), '.')


class Algo:
    def __init__(self, rules, chirality=True, name=''):
        self.rules, self.G, self.name = rules, group(chirality), name
        self.cache = {}
        self.used = set()
        self.norule = set()
        self.conflicts = set()

    def options(self, center, view):
        key = (center, tuple(sorted(view.items())))
        if key in self.cache:
            return self.cache[key]
        outs, hits = set(), set()
        for i, r in enumerate(self.rules):
            if r.center != center:
                continue
            for g in self.G:
                if all(view.get(app(g, o), '.') in allowed for o, allowed in r.pattern.items()):
                    outs.add((app(g, r.move), r.newcolor))
                    hits.add(i)
        res = (frozenset(outs), frozenset(hits))
        self.cache[key] = res
        return res


def successors(world, algo, conf):
    """conf: dict pos->colour.  Returns list of (newconf or None, info)."""
    per = []
    for p, c in sorted(conf.items()):
        v = world.view(conf, p)
        outs, hits = algo.options(c, v)
        algo.used |= hits
        if len(hits) > 1:
            algo.conflicts.add((c, tuple(sorted(v.items())), hits))
        if not outs:
            algo.norule.add((c, tuple(sorted(v.items()))))
            outs = {((0, 0), c)}
        per.append([(p, m, nc) for m, nc in sorted(outs)])
    res = []
    for choice in itertools.product(*per):
        new, bad = {}, None
        dest = {}
        for p, m, nc in choice:
            q = (p[0] + m[0], p[1] + m[1])
            if not world.inside(q):
                bad = 'walks-into-wall'
                break
            q = world.norm(q)
            if q in new:
                bad = 'collision'
                break
            new[q] = nc
            dest[p] = q
        if bad is None:
            for a, b in dest.items():
                if a != b and dest.get(b) == a:
                    bad = 'edge-swap'
                    break
        res.append((None if bad else new, bad))
    return res


def key(conf):
    return tuple(sorted(conf.items()))


def explore_check(world, algo, init, max_states=2_000_000):
    """Builds the reachable configuration graph from `init` (all adversary
    choices) and checks perpetual exploration: every node is occupied infinitely
    often on every infinite execution.  Returns dict with verdict and details."""
    start = key(init)
    graph, order = {}, []
    dq = deque([start])
    graph[start] = None
    errors = []
    while dq:
        k = dq.popleft()
        order.append(k)
        succ = []
        for new, bad in successors(world, algo, dict(k)):
            if bad:
                errors.append((bad, k))
                continue
            nk = key(new)
            succ.append(nk)
            if nk not in graph:
                graph[nk] = None
                dq.append(nk)
                if len(graph) > max_states:
                    return {'ok': False, 'why': 'state-limit', 'states': len(graph)}
        graph[k] = succ
        if errors:
            return {'ok': False, 'why': errors[0][0], 'at': errors[0][1], 'states': len(graph)}
    # for each node v: the subgraph of configurations not occupying v must be acyclic
    nodes = world.nodes()
    occ = {k: set(p for p, _ in k) for k in graph}
    for v in nodes:
        sub = [k for k in graph if v not in occ[k]]
        cyc = find_cycle(graph, set(sub))
        if cyc is not None:
            return {'ok': False, 'why': 'node-starved', 'node': v, 'cycle': cyc, 'states': len(graph)}
    return {'ok': True, 'states': len(graph)}


def find_cycle(graph, allowed):
    color = {}
    for s in allowed:
        if s in color:
            continue
        stack = [(s, iter(graph[s]))]
        color[s] = 1
        path = [s]
        while stack:
            u, it = stack[-1]
            nxt = None
            for w in it:
                if w not in allowed:
                    continue
                if color.get(w) == 1:
                    i = path.index(w)
                    return path[i:]
                if w not in color:
                    nxt = w
                    break
            if nxt is None:
                color[u] = 2
                stack.pop()
                path.pop()
            else:
                color[nxt] = 1
                stack.append((nxt, iter(graph[nxt])))
                path.append(nxt)
    return None


def run_det(world, algo, init, max_rounds=10**6):
    """Deterministic run (fails loudly if the adversary has a choice).
    Returns (status, cycle_start, period, visited_in_cycle)."""
    seen = {}
    conf = dict(init)
    hist = []
    for t in range(max_rounds):
        k = key(conf)
        if k in seen:
            t0 = seen[k]
            cov = set()
            for kk in hist[t0:]:
                cov.update(p for p, _ in kk)
            return 'cycle', t0, t - t0, cov
        seen[k] = t
        hist.append(k)
        succ = successors(world, algo, conf)
        if len(succ) != 1:
            return 'nondet', t, len(succ), None
        new, bad = succ[0]
        if bad:
            return bad, t, k, None
        conf = new
    return 'timeout', max_rounds, None, None
