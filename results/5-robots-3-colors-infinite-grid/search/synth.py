"""Lazy synthesis of FSYNC range-1 algorithms (no chirality) for infinite grid exploration.

Rules are chosen only when a robot first meets a view without a rule (DFS over choices).
Branches die on collision, on a repeated configuration (up to translation: then the
execution is periodic or translates rigidly and cannot explore the plane), on all
clusters drifting apart, or on exceeding the rule budget. A branch that survives
T rounds with a growing explored square is reported as a candidate.
Deterministic moves only (a symmetric view can only move along its symmetry axis).
"""
import sys, itertools, random, time, argparse
import sim

DIRS = sim.DIRS
G = sim.group(False)
MOVES = [(0, 0)] + DIRS


def build_tables(K):
    """canonical form of every view (center, n, e, s, w) with states -1..K-1"""
    canon = {}
    for c in range(K):
        for nb in itertools.product(range(-1, K), repeat=4):
            best = None
            for g in G:
                w = tuple(nb[DIRS.index(sim.app(g, d))] for d in DIRS)
                if best is None or w < best[0]:
                    best = (w, [g])
                elif w == best[0]:
                    best[1].append(g)
            cv = (c,) + best[0]
            gs = best[1]
            # allowed canonical moves: unambiguous ones
            allowed = []
            for m in MOVES:
                imgs = {sim.app(g, m) for g in gs}
                if len(imgs) == 1:
                    allowed.append(m)
            canon[(c,) + nb] = (cv, gs[0], allowed)
    return canon


class Search:
    def __init__(self, K, T, maxrules, budget, minrad):
        self.K, self.T, self.maxrules, self.budget, self.minrad = K, T, maxrules, budget, minrad
        self.canon = build_tables(K)
        self.found = []
        self.nodes = 0

    def view(self, conf, p):
        return (conf[p],) + tuple(conf.get((p[0] + d[0], p[1] + d[1]), -1) for d in DIRS)

    def step(self, conf, rules):
        """returns ('need', cv, allowed) | ('ok', newconf) | ('dead', reason)"""
        moves = {}
        for p in conf:
            v = self.view(conf, p)
            cv, g, allowed = self.canon[v]
            r = rules.get(cv)
            if r is None:
                return ('need', cv, allowed)
            m, nc = r
            gm = sim.app(g, m)
            moves[p] = ((p[0] + gm[0], p[1] + gm[1]), nc)
        new = {}
        for p, (q, c) in moves.items():
            if q in new:
                return ('dead', 'collision')
            new[q] = c
        for p, (q, c) in moves.items():
            if q != p and q in moves and moves[q][0] == p:
                return ('dead', 'swap')
        return ('ok', new)

    @staticmethod
    def norm(conf):
        mx = min(p[0] for p in conf); my = min(p[1] for p in conf)
        return frozenset(((p[0] - mx, p[1] - my), c) for p, c in conf.items())

    def run(self, init):
        self.init = init
        self.t0 = time.time()
        self.nodes = 0
        self.dfs(dict(init), {}, 0, set(), set(init))

    def dfs(self, conf, rules, t, seen, visited):
        while t < self.T:
            self.nodes += 1
            if self.nodes > self.budget:
                return
            st = self.step(conf, rules)
            if st[0] == 'dead':
                return
            if st[0] == 'need':
                _, cv, allowed = st
                if len(rules) >= self.maxrules:
                    return
                for m in allowed:
                    for nc in range(self.K):
                        rules[cv] = (m, nc)
                        self.dfs(dict(conf), rules, t, set(seen), set(visited))
                        del rules[cv]
                        if self.nodes > self.budget:
                            return
                return
            conf = st[1]
            t += 1
            visited.update(conf)
            n = self.norm(conf)
            if n in seen:
                return   # periodic up to translation: bounded or a line
            seen.add(n)
            # quick spread check: if robots are far apart from each other, likely escaping
            if t % 64 == 0:
                xs = [p[0] for p in conf]; ys = [p[1] for p in conf]
                span = max(xs) - min(xs) + max(ys) - min(ys)
                if span > 8 * (t ** 0.5) + 40:
                    return
                if t >= 512:
                    r = sim.full_radius(visited, next(iter(self.init)))
                    if r < (t ** 0.5) / 16:
                        return
        r = sim.full_radius(visited, next(iter(self.init)))
        if r >= self.minrad:
            self.found.append((dict(rules), dict(self.init), r, len(visited)))
            print('FOUND rules=%d radius=%d visited=%d' % (len(rules), r, len(visited)), flush=True)
            print(fmt(rules, self.init), flush=True)


def fmt(rules, init):
    names = 'ABCDEFGH'
    ch = lambda x: '.' if x < 0 else names[x]
    nd = {(0, 1): 'front', (0, -1): 'back', (-1, 0): 'left', (1, 0): 'right', (0, 0): 'idle'}
    out = ['****** OPTIONS ******', 'chirality: false', 'dimension: 2', '', '****** INITIAL CONFIGURATIONS ******', 'default:infinite-grid[60,60,1],-1']
    xs = [p[0] for p in init]; ys = [p[1] for p in init]
    for y in range(max(ys), min(ys) - 1, -1):
        out.append(''.join(ch(init.get((x, y), -1)) for x in range(min(xs), max(xs) + 1)))
    out += ['', '', '****** RULES ******']
    for cv, (m, nc) in sorted(rules.items()):
        c, n, e, s, w = cv
        out.append('\n %s\n%s%s%s -> %s, %s\n %s' % (ch(n), ch(w), ch(c), ch(e), nd[m], names[nc], ch(s)))
    return '\n'.join(out) + '\n'


def initial_configs(K, W, H, nrob=5):
    cells = [(x, y) for x in range(W) for y in range(H)]
    seen = set()
    for pos in itertools.combinations(cells, nrob):
        # connected within Chebyshev distance 2 (robots should see each other early)
        for cols in itertools.product(range(K), repeat=nrob):
            if cols[0] != 0:
                continue  # color permutation symmetry (weak)
            conf = dict(zip(pos, cols))
            # canonical under D4 + translation
            keys = []
            for g in G:
                tc = {sim.app(g, p): c for p, c in conf.items()}
                keys.append(Search.norm(tc))
            k = min(keys, key=lambda f: sorted(f))
            if k in seen:
                continue
            seen.add(k)
            yield conf


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('-k', type=int, default=2)
    ap.add_argument('-T', type=int, default=2000)
    ap.add_argument('--maxrules', type=int, default=24)
    ap.add_argument('--budget', type=int, default=200000)
    ap.add_argument('--minrad', type=int, default=8)
    ap.add_argument('--box', default='3x3')
    ap.add_argument('--shard', default='0/1')
    a = ap.parse_args()
    W, H = map(int, a.box.split('x'))
    si, sn = map(int, a.shard.split('/'))
    S = Search(a.k, a.T, a.maxrules, a.budget, a.minrad)
    t0 = time.time()
    for i, init in enumerate(initial_configs(a.k, W, H)):
        if i % sn != si:
            continue
        S.run(init)
        if i % 50 == 0:
            print('# init', i, 'nodes', S.nodes, 'found', len(S.found), 'elapsed %.0fs' % (time.time() - t0), flush=True)
    print('# done, found', len(S.found))
