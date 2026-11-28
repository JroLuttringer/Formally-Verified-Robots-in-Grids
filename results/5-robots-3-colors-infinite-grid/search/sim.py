"""FSYNC luminous-robot simulator on the infinite 2D grid, visibility range 1.

Reads the web-algo format of robots.app.bramas.fr (range-1, 2D subset):
views are matched up to rotations (chirality=True) or rotations+reflections
(chirality=False). A symmetric view gives several possible moves; the
adversary picks one (we can enumerate all).
"""
import itertools, re, sys

N, E, S, W = (0, 1), (1, 0), (0, -1), (-1, 0)
DIRS = [N, E, S, W]
DIRNAME = {'front': N, 'up': N, 'back': S, 'down': S, 'left': W, 'right': E, 'idle': (0, 0)}
EMPTY = '.'

ROT = [((1, 0), (0, 1)), ((0, -1), (1, 0)), ((-1, 0), (0, -1)), ((0, 1), (-1, 0))]
REF = [((-1, 0), (0, 1))]  # mirror x -> -x


def mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def app(g, v):
    return (g[0][0] * v[0] + g[0][1] * v[1], g[1][0] * v[0] + g[1][1] * v[1])


def group(chirality):
    gs = list(ROT)
    if not chirality:
        gs += [mul(r, REF[0]) for r in ROT]
    return gs


class Algo:
    def __init__(self, rules, init, chirality=False, name=''):
        self.rules = rules  # list of (view: dict dir->state, center, moves: tuple of dirs, newcolor or None, line)
        self.init = init    # dict pos->color
        self.chirality = chirality
        self.G = group(chirality)
        self.name = name
        self.cache = {}
        self.used = set()

    def colors(self):
        cs = set(self.init.values())
        for v, c, m, nc, _ in self.rules:
            cs.add(c)
            cs.update(s for s in v.values() if s != EMPTY)
            if nc:
                cs.add(nc)
        return cs

    def act(self, center, nb):
        """nb: tuple of states for N,E,S,W (global). returns (set of moves, newcolor, rule idx) or None"""
        key = (center, nb)
        if key in self.cache:
            return self.cache[key]
        res = None
        gv = dict(zip(DIRS, nb))
        for i, (v, c, moves, nc, line) in enumerate(self.rules):
            if c != center:
                continue
            ms = set()
            for g in self.G:
                if all(gv[app(g, d)] == v[d] for d in DIRS):
                    ms.update(app(g, m) for m in moves)
            if ms:
                res = (frozenset(ms), nc or center, i)
                break
        self.cache[key] = res
        return res


def view_of(conf, p):
    return tuple(conf.get((p[0] + d[0], p[1] + d[1]), EMPTY) for d in DIRS)


class Collision(Exception):
    pass


def successors(algo, conf, missing='idle'):
    """All successor configurations (adversary choices for symmetric views)."""
    options = []
    for p, c in conf.items():
        a = algo.act(c, view_of(conf, p))
        if a is None:
            if missing == 'idle':
                options.append([(p, c)])
                continue
            raise KeyError((p, c, view_of(conf, p)))
        ms, nc, i = a
        algo.used.add(i)
        options.append([((p[0] + m[0], p[1] + m[1]), nc) for m in sorted(ms)])
    out = []
    for choice in itertools.product(*options):
        new = {}
        ok = True
        for q, c in choice:
            if q in new:
                ok = False
                break
            new[q] = c
        if ok:
            # edge swaps
            olds = list(conf.keys())
            mv = {olds[i]: choice[i][0] for i in range(len(olds))}
            for a_, b_ in mv.items():
                if b_ != a_ and mv.get(b_) == a_:
                    ok = False
                    break
        if ok:
            out.append(new)
        else:
            out.append(None)  # collision branch
    return out


def parse(path):
    txt = open(path, encoding='utf-8').read()
    chir = re.search(r'chirality:\s*(true|false)', txt)
    chirality = chir is not None and chir.group(1) == 'true'
    parts = re.split(r'\*{6} *([A-Z ]+?) *\*{6}', txt)
    sec = {parts[i].strip(): parts[i + 1] for i in range(1, len(parts) - 1, 2)}
    # initial configuration (first one)
    rows = [l for l in sec['INITIAL CONFIGURATIONS'].split('\n')]
    # strip header if any
    rows = [r for r in rows if ':' not in r]
    while rows and rows[0].strip() == '':
        rows.pop(0)
    # stop at first blank line (next layer)
    cfg = []
    for r in rows:
        if r.strip() == '':
            break
        cfg.append(r)
    init = {}
    for yi, r in enumerate(cfg):
        for x, ch in enumerate(r):
            if ch not in '. W':
                init[(x, -yi)] = ch
    rules = []
    block = []
    lines = sec['RULES'].split('\n')
    for ln, l in enumerate(lines + ['']):
        s = l.rstrip()
        if s.strip().startswith('#') or s.strip().startswith('@'):
            if s.strip().startswith('@'):
                raise ValueError('directive not supported: ' + s)
            continue
        if s.strip() == '':
            if block:
                rules.append(parse_rule(block))
                block = []
        else:
            block.append((ln, s))
    return Algo(rules, init, chirality, path)


def parse_rule(block):
    assert len(block) == 3, block
    (l0, top), (l1, mid), (l2, bot) = block
    left, right = mid.split('->')
    left = left.strip()
    assert len(left) == 3, mid
    t, b = top.strip(), bot.strip()
    assert len(t) == 1 and len(b) == 1, block
    view = {N: t, S: b, W: left[0], E: left[2]}
    center = left[1]
    right = right.strip()
    m = re.match(r'^\[([^\]]*)\]\s*(?:,\s*(\S+))?$', right)
    if m:
        moves = tuple(DIRNAME[x.strip()] for x in m.group(1).split(','))
        nc = m.group(2)
    else:
        ps = [x.strip() for x in right.split(',')]
        if ps[0] in DIRNAME:
            moves = (DIRNAME[ps[0]],)
            nc = ps[1] if len(ps) > 1 else None
        else:
            moves = ((0, 0),)
            nc = ps[0]
    return (view, center, moves, nc, l1)


def norm(conf):
    mx = min(p[0] for p in conf)
    my = min(p[1] for p in conf)
    return frozenset(((p[0] - mx, p[1] - my), c) for p, c in conf.items())


def run(algo, T, chooser=0, log_missing=True):
    """Run choosing branch `chooser` (int index or callable). Returns list of configs."""
    conf = dict(algo.init)
    hist = [conf]
    missing = set()
    for t in range(T):
        for p, c in conf.items():
            if algo.act(c, view_of(conf, p)) is None:
                missing.add((c, view_of(conf, p)))
        succ = successors(algo, conf)
        k = chooser(t, len(succ)) if callable(chooser) else min(chooser, len(succ) - 1)
        nxt = succ[k]
        if nxt is None:
            raise Collision('collision at round %d' % (t + 1))
        conf = nxt
        hist.append(conf)
    if log_missing and missing:
        print('views without rule (robot idles):', sorted(missing)[:10], file=sys.stderr)
    return hist


def coverage(hist):
    vis = set()
    for c in hist:
        vis.update(c.keys())
    return vis


def full_radius(vis, center):
    """largest r such that the box of radius r around center is fully visited"""
    r = 0
    while True:
        ok = all((center[0] + dx, center[1] + dy) in vis
                 for dx in range(-r - 1, r + 2) for dy in range(-r - 1, r + 2))
        if not ok:
            return r
        r += 1


def report(algo, T=3000, chooser=0):
    hist = run(algo, T, chooser)
    vis = coverage(hist)
    c0 = next(iter(algo.init))
    return full_radius(vis, c0), len(vis)


if __name__ == '__main__':
    a = parse(sys.argv[1])
    if len(sys.argv) > 2:
        a.chirality = sys.argv[2] == 'chir'
        a.G = group(a.chirality)
        a.cache = {}
    print(a.name, 'chirality', a.chirality, 'rules', len(a.rules), 'colors', sorted(a.colors()), len(a.colors()))
    for T in (200, 1000, 3000):
        for ch in (0, 1):
            try:
                a.used = set()
                print('T', T, 'branch', ch, 'full radius, visited =', report(a, T, ch), 'rules used', len(a.used))
            except Collision as e:
                print('T', T, 'branch', ch, e)
