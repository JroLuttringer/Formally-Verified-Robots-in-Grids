"""Shape-guided lazy synthesis for 3 colors.

Start: a walking pair (front A, back B) that walks 1 node per round, plus three lone robots
(bottom beacon, pebble, top beacon) at chosen places and colors. The pair's walking rules and
"a lone robot stays still" are fixed in advance; every other rule is chosen lazily (DFS) the first
time a robot needs it. A branch is kept if it survives T rounds without collision, without
repeating a configuration up to translation, and the fully explored square keeps growing.
"""
import sys, itertools, time, argparse
import sim
from synth import build_tables, Search, MOVES, fmt

A, B, C = 0, 1, 2


class Search2(Search):
    def __init__(self, K, T, maxrules, budget, minrad, center):
        super().__init__(K, T, maxrules, budget, minrad)
        self.center = center

    def set_rule(self, rules, conf, p, move, newc):
        v = self.view(conf, p)
        cv, g, allowed = self.canon[v]
        for m in MOVES:
            if sim.app(g, m) == move:
                assert m in allowed, (v, move)
                if cv in rules:
                    assert rules[cv] == (m, newc), 'conflicting preset'
                rules[cv] = (m, newc)
                return
        raise ValueError

    def preset(self):
        r = {}
        self.set_rule(r, {(0, 0): B, (0, 1): A}, (0, 0), (0, 1), B)   # back robot follows
        self.set_rule(r, {(0, 0): B, (0, 1): A}, (0, 1), (0, 1), A)   # front robot leads
        for c in range(self.K):
            self.set_rule(r, {(0, 0): c}, (0, 0), (0, 0), c)          # lone robots stay
        return r

    def run(self, init):
        self.init = init
        self.nodes = 0
        self.dfs(dict(init), self.preset(), 0, set(), set(init))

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
                return
            seen.add(n)
            if t % 100 == 0:
                xs = [p[0] for p in conf]; ys = [p[1] for p in conf]
                span = max(xs) - min(xs) + max(ys) - min(ys)
                if span > 6 * t ** 0.5 + 60:      # robots flying apart
                    return
                if t >= 1500:
                    r = sim.full_radius(visited, self.center)
                    if r < t ** (1 / 3) / 3 - 2:
                        return
        r = sim.full_radius(visited, self.center)
        if r >= self.minrad:
            self.found.append((dict(rules), dict(self.init), r, len(visited)))
            print('FOUND rules=%d radius=%d visited=%d' % (len(rules), r, len(visited)), flush=True)
            print(fmt(rules, self.init), flush=True)


def templates(K):
    out = []
    for h in (3, 5):
        for (da, b) in ((6, 8), (3, 5), (4, 7)):
            a = h + da
            for dx0 in (0, 1):
                for dx1 in range(-2, 3):
                    for dx2 in range(-2, 3):
                        if dx0 == 0 and (dx1 < 0 or (dx1 == 0 and dx2 < 0)):
                            continue   # mirror image of another template
                        for c0, c1, c2 in itertools.product(range(K), repeat=3):
                            init = {(dx0, 0): c0, (0, h): B, (0, h + 1): A, (dx1, a): c1, (dx2, a + b): c2}
                            if len(init) < 5:
                                continue
                            out.append(init)
    return out


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('-T', type=int, default=6000)
    ap.add_argument('--maxrules', type=int, default=40)
    ap.add_argument('--budget', type=int, default=1000000)
    ap.add_argument('--minrad', type=int, default=12)
    ap.add_argument('--shard', default='0/1')
    a = ap.parse_args()
    si, sn = map(int, a.shard.split('/'))
    tl = templates(3)
    print('# templates', len(tl), flush=True)
    t0 = time.time()
    tot = 0
    for i, init in enumerate(tl):
        if i % sn != si:
            continue
        S = Search2(3, a.T, a.maxrules, a.budget, a.minrad, center=(0, 0))
        S.run(init)
        tot += S.nodes
        if (i // sn) % 20 == 0:
            print('# template', i, 'nodes', S.nodes, 'total', tot, 'elapsed %.0fs' % (time.time() - t0), flush=True)
    print('# done')
