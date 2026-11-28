"""Symbolic (parametric) execution of FSYNC range-1 robot algorithms.

Positions are affine expressions over integer symbols (gaps) assumed >= THETA.
The configuration is a set of clusters; clusters at Manhattan distance >= M from
each other evolve independently (range-1 views, moves of length <= 1).
A cluster that, in isolation, is periodic (same pattern translated by V after P
rounds) is fast-forwarded by a symbolic number of periods.

Every decision made on a symbolic quantity is recorded so that the minimal
THETA making all of them valid can be reported.
"""
import itertools
from math import gcd
import sim


class Aff:
    __slots__ = ('c', 'k')

    def __init__(self, k=0, c=None):
        self.k = int(k)
        self.c = {s: v for s, v in (c or {}).items() if v}

    @staticmethod
    def sym(name):
        return Aff(0, {name: 1})

    def __add__(self, o):
        o = o if isinstance(o, Aff) else Aff(o)
        d = dict(self.c)
        for s, v in o.c.items():
            d[s] = d.get(s, 0) + v
        return Aff(self.k + o.k, d)

    __radd__ = __add__

    def __neg__(self):
        return Aff(-self.k, {s: -v for s, v in self.c.items()})

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Aff) else Aff(o)))

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, n):
        assert isinstance(n, int)
        return Aff(self.k * n, {s: v * n for s, v in self.c.items()})

    __rmul__ = __mul__

    def concrete(self):
        return not self.c

    def __eq__(self, o):
        o = o if isinstance(o, Aff) else Aff(o)
        return self.k == o.k and self.c == o.c

    def __hash__(self):
        return hash((self.k, tuple(sorted(self.c.items()))))

    def subst(self, m):
        r = Aff(self.k)
        for s, v in self.c.items():
            r = r + (m[s] if s in m else Aff.sym(s)) * v
        return r

    def __repr__(self):
        if not self.c:
            return str(self.k)
        t = ' + '.join(('%s' % s if v == 1 else '%d%s' % (v, s)) for s, v in sorted(self.c.items()))
        return t + ('' if self.k == 0 else (' + %d' % self.k if self.k > 0 else ' - %d' % -self.k))


class Undecidable(Exception):
    pass


THETA_NEEDED = [0]


def sign(e):
    """sign of e assuming every symbol >= THETA (large)."""
    if e.concrete():
        return (e.k > 0) - (e.k < 0)
    vs = list(e.c.values())
    if all(v > 0 for v in vs):
        THETA_NEEDED[0] = max(THETA_NEEDED[0], -e.k + 1)   # sum v*s >= s >= theta > -k
        return 1
    if all(v < 0 for v in vs):
        THETA_NEEDED[0] = max(THETA_NEEDED[0], e.k + 1)
        return -1
    raise Undecidable(repr(e))


def absv(e):
    return e if sign(e) >= 0 else -e


def less(a, b):
    return sign(b - a) > 0


class Cluster:
    """anchor (Aff, Aff) + concrete pattern: tuple of ((dx,dy), color), normalized so min dx = min dy = 0"""
    __slots__ = ('ax', 'ay', 'pat')

    def __init__(self, ax, ay, pat):
        mx = min(p[0] for p, _ in pat)
        my = min(p[1] for p, _ in pat)
        self.ax = ax + mx
        self.ay = ay + my
        self.pat = tuple(sorted(((p[0] - mx, p[1] - my), c) for p, c in pat))

    def robots(self):
        return [((self.ax + p[0], self.ay + p[1]), c) for p, c in self.pat]

    def __repr__(self):
        return '%s@(%r, %r)' % (''.join(c for _, c in self.pat) + str([p for p, _ in self.pat]), self.ax, self.ay)


def step_pattern(algo, pat):
    """one FSYNC round of an isolated concrete pattern; returns list of successor patterns (adversary)"""
    conf = dict(pat)
    out = []
    for s in sim.successors(algo, conf):
        if s is None:
            out.append(None)
        else:
            out.append(tuple(sorted(s.items())))
    return out


def periodic_regime(algo, pat, maxT=64):
    """If the isolated pattern is deterministic and periodic from now on: (P, (vx, vy)), else None."""
    seen = {}
    cur = tuple(sorted(pat))
    base = None
    for t in range(maxT + 1):
        mx = min(p[0] for p, _ in cur); my = min(p[1] for p, _ in cur)
        norm = tuple(sorted(((p[0] - mx, p[1] - my), c) for p, c in cur))
        if t == 0:
            base = (norm, mx, my)
        elif norm == base[0]:
            return t, (mx - base[1], my - base[2])
        nx = step_pattern(algo, cur)
        if len(nx) != 1 or nx[0] is None:
            return None
        cur = nx[0]
    return None


def mdist(c1, c2):
    """min Manhattan distance between robots of two clusters (Aff)"""
    best = None
    for (p, _), (q, _) in itertools.product(c1.robots(), c2.robots()):
        d = absv(p[0] - q[0]) + absv(p[1] - q[1])
        if best is None or less(d, best):
            best = d
    return best


class State:
    def __init__(self, clusters, time=Aff(0)):
        self.cl = list(clusters)
        self.time = time
        self.visited = []   # records: ('pt', x, y) or ('ray', x, y, vx, vy, k)  (k Aff count)

    def copy(self):
        s = State([Cluster(c.ax, c.ay, c.pat) for c in self.cl], self.time)
        s.visited = list(self.visited)
        return s

    def __repr__(self):
        return 't=%r ' % (self.time,) + ' | '.join(map(repr, self.cl))


def normalize(st, M):
    """merge clusters closer than M (they must have concrete offsets); split concrete components >= M apart"""
    changed = True
    while changed:
        changed = False
        for i, j in itertools.combinations(range(len(st.cl)), 2):
            d = mdist(st.cl[i], st.cl[j])
            if not d.concrete() and sign(d - M) <= 0:
                raise Undecidable('symbolic distance not provably >= M: %r' % d)
            if d.concrete() and d.k < M:
                a, b = st.cl[i], st.cl[j]
                dx, dy = b.ax - a.ax, b.ay - a.ay
                if not (dx.concrete() and dy.concrete()):
                    raise Undecidable('merge with symbolic offset %r %r' % (dx, dy))
                pat = list(a.pat) + [((p[0] + dx.k, p[1] + dy.k), c) for p, c in b.pat]
                new = Cluster(a.ax, a.ay, pat)
                st.cl = [c for k, c in enumerate(st.cl) if k not in (i, j)] + [new]
                changed = True
                break
    # split
    out = []
    for c in st.cl:
        ps = list(c.pat)
        comp = list(range(len(ps)))
        def f(x):
            while comp[x] != x:
                x = comp[x]
            return x
        for i, j in itertools.combinations(range(len(ps)), 2):
            (p, _), (q, _) = ps[i], ps[j]
            if abs(p[0] - q[0]) + abs(p[1] - q[1]) < M:
                comp[f(i)] = f(j)
        groups = {}
        for i in range(len(ps)):
            groups.setdefault(f(i), []).append(ps[i])
        for g in groups.values():
            out.append(Cluster(c.ax, c.ay, g))
    st.cl = out


def lcm(a, b):
    return a * b // gcd(a, b)


def run(algo, st, M, stop, max_events=100000, log=None):
    """Explore all adversary branches as a graph of configurations (time ignored:
    the future of a configuration does not depend on the round number).
    Returns Graph."""
    def key(s):
        return frozenset((c.ax, c.ay, c.pat) for c in s.cl)
    normalize(st, M)
    g = Graph(key(st))
    g.nodes[g.start] = st
    todo = [g.start]
    events = 0
    while todo:
        k0 = todo.pop()
        st = g.nodes[k0]
        events += 1
        if events > max_events:
            raise RuntimeError('too many events')
        if stop(st):
            g.terminal.add(k0)
            continue
        succ = successors_sym(algo, st, M, log)
        for s2, rec in succ:
            normalize(s2, M)
            k2 = key(s2)
            g.edges.append((k0, k2, frozenset(rec)))
            if k2 not in g.nodes:
                g.nodes[k2] = s2
                todo.append(k2)
    return g


class Graph:
    def __init__(self, start):
        self.start = start
        self.nodes = {}
        self.edges = []
        self.terminal = set()

    def check_and_cover(self):
        """every maximal path ends in a terminal node, the graph is acyclic;
        returns {terminal: records visited on every path from start}"""
        out = {}
        indeg = {k: 0 for k in self.nodes}
        for a, b, r in self.edges:
            out.setdefault(a, []).append((b, r))
            indeg[b] += 1
        for k in self.nodes:
            if k not in self.terminal and k not in out:
                raise RuntimeError('dead end (non terminal leaf)')
        order = []
        q = [k for k in self.nodes if indeg[k] == 0]
        assert q == [self.start], 'unreachable or cyclic start'
        while q:
            k = q.pop()
            order.append(k)
            for b, r in out.get(k, []):
                indeg[b] -= 1
                if indeg[b] == 0:
                    q.append(b)
        if len(order) != len(self.nodes):
            raise RuntimeError('cycle in configuration graph')
        cov = {self.start: frozenset()}
        for k in order:
            for b, r in out.get(k, []):
                c = cov[k] | r
                cov[b] = c if b not in cov else (cov[b] & c)
        return {k: cov[k] for k in self.terminal}


def successors_sym(algo, st, M, log=None):
    regs = [periodic_regime(algo, c.pat) for c in st.cl]
    adv = None
    if all(r is not None for r in regs):
        adv = plan_advance(st, regs, M)
    if adv == 'none':
        raise RuntimeError('no cluster ever approaches another: exploration stops %r' % st)
    if adv is not None:
        k, P, V = adv
        s2 = st.copy()
        s2.visited = []
        for c, r in zip(st.cl, regs):
            record_sweep(algo, s2, c, r, k)
        for idx, c in enumerate(s2.cl):
            c.ax = c.ax + k * V[idx][0]
            c.ay = c.ay + k * V[idx][1]
        s2.time = st.time + k * P
        if log:
            log('advance %r periods of %d' % (k, P))
        return [(s2, s2.visited)]
    opts = []
    for c in st.cl:
        nx = step_pattern(algo, c.pat)
        if any(n is None for n in nx):
            raise RuntimeError('collision %r' % st)
        opts.append(nx)
    res = []
    for ch in itertools.product(*opts):
        newcl = []
        rec = []
        for c, pat in zip(st.cl, ch):
            for (p, col) in pat:
                rec.append(('pt', c.ax + p[0], c.ay + p[1]))
            newcl.append(Cluster(c.ax, c.ay, pat))
        s2 = State(newcl, st.time + 1)
        res.append((s2, rec))
    return res


def record_sweep(algo, st, c, reg, k):
    P, V = reg
    cur = c.pat
    # positions (relative to anchor at start) over one period
    pts = set()
    for t in range(P):
        for p, _ in cur:
            pts.add(p)
        cur = step_pattern(algo, cur)[0]
    for p in pts:
        st.visited.append(('ray', c.ax + p[0], c.ay + p[1], V[0], V[1], k))


def plan_advance(st, regs, M):
    """compute a symbolic number of periods to fast-forward, or None if not applicable (do a concrete step)."""
    P = 1
    for r in regs:
        P = lcm(P, r[0])
    V = [(r[1][0] * (P // r[0]), r[1][1] * (P // r[0])) for r in regs]
    if all(v == (0, 0) for v in V):
        return 'none' if len(st.cl) > 0 else None
    best = None
    margin = M  # distance must stay >= 3 + 2P inside a period; we require M >= 3 + 2P
    if M < 3 + 2 * P:
        return None
    for i, j in itertools.combinations(range(len(st.cl)), 2):
        W = (V[i][0] - V[j][0], V[i][1] - V[j][1])
        if W == (0, 0):
            continue
        # per robot pair, linear distance while signs hold
        for (p, _), (q, _) in itertools.product(st.cl[i].robots(), st.cl[j].robots()):
            dx, dy = p[0] - q[0], p[1] - q[1]
            axes = ((dx, W[0]), (dy, W[1]))
            # an axis with a large (symbolic) offset that does not change keeps the pair far apart
            far = [dd for dd, w in axes if (not dd.concrete()) and w == 0]
            if far:
                if sign(absv(far[0]) - M) <= 0:   # this axis offset stays >= M: never interact
                    raise Undecidable('far axis not far')
                continue
            rate = 0
            d0 = Aff(0)
            caps = []
            for dd, w in axes:
                s = sign(dd)
                d0 = d0 + (dd if s >= 0 else -dd)
                if s == 0:
                    rate -= abs(w)
                    continue
                rate += -(s * w)   # approach per period (positive = approaching)
                if s * w < 0:
                    caps.append((absv(dd) - M, abs(w)))
            if rate > 0:
                caps.append((d0 - M, rate))
            for num, rt in caps:
                # k = floor(num / rt)
                if num.concrete():
                    if num.k < 0:
                        return None  # already close: concrete steps
                    k = Aff(num.k // rt)
                else:
                    if any(v % rt for v in num.c.values()):
                        raise Undecidable('parity of %r / %d' % (num, rt))
                    k = Aff(num.k // rt, {s: v // rt for s, v in num.c.items()})
                if best is None or less(k, best):
                    best = k
    if best is None:
        # nobody approaches: escaping or static
        return 'none'
    if best.concrete() and best.k == 0:
        return None
    return best, P, V
