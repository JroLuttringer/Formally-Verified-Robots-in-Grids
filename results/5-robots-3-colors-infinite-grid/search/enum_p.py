"""List every deterministic rule set that realises meeting P (pair state s1 -> s2) within a few rounds,
then test each one against meetings T, M, B with the adversary-aware solver."""
import sys, time, itertools, json
import sim
from synth import MOVES
from cegis import L, F, X, view, CANON
import cegis_ps


def enum_P(S, tmax=10, budget=2_000_000):
    name, s0, goal, _, box = [s for s in S.specs() if s[0] == 'P'][0]
    sols = []
    nodes = [0]

    def step(conf, rules):
        moves = {}
        for p in conf:
            cv, g, allowed = CANON[view(conf, p)]
            if cv in S.preset:
                m, nc = S.preset[cv]
            elif cv in rules:
                m, nc = rules[cv]
            else:
                return 'need', (cv, allowed)
            gm = sim.app(g, m)
            moves[p] = ((p[0] + gm[0], p[1] + gm[1]), nc)
        new = {}
        for p, (q, c) in moves.items():
            if q in new:
                return 'dead', None
            new[q] = c
        for p, (q, c) in moves.items():
            if q != p and q in moves and moves[q][0] == p:
                return 'dead', None
        for q in new:
            if not (box[0] <= q[0] <= box[1] and box[2] <= q[1] <= box[3]):
                return 'dead', None
        return 'ok', new

    def dfs(conf, rules, t, seen):
        nodes[0] += 1
        if nodes[0] > budget:
            return
        while True:
            if goal(conf, t):
                sols.append(dict(rules))
                return
            if t >= tmax:
                return
            st, info = step(conf, rules)
            if st == 'dead':
                return
            if st == 'need':
                cv, allowed = info
                for m in allowed:
                    for nc in range(3):
                        rules[cv] = (m, nc)
                        dfs(dict(conf), rules, t, set(seen))
                        del rules[cv]
                return
            conf = info
            t += 1
            k = frozenset(conf.items())
            if k in seen:
                return
            seen.add(k)

    dfs(dict(s0), {}, 0, set())
    return sols, nodes[0]


class Fixed(cegis_ps.PS):
    def __init__(self, roles, dts, fixed, names):
        self.fixed = fixed
        self.names = names
        super().__init__(roles, dts)

    def _presets(self):
        super()._presets()
        for cv, act in self.fixed.items():
            self.preset[cv] = act

    def specs(self):
        return [s for s in super().specs() if s[0] in self.names]


if __name__ == '__main__':
    roles = tuple(int(x) for x in sys.argv[1].split(','))   # pebble, marker, top, bottom
    tmax = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    dts = (-2, -1, 0, 1)
    S = cegis_ps.PS(roles, dts)
    t0 = time.time()
    sols, n = enum_P(S, tmax)
    print('roles', roles, 'P solutions', len(sols), 'nodes', n, '%.0fs' % (time.time() - t0), flush=True)
    stats = {}
    for i, sol in enumerate(sols):
        res = []
        for ev in ('M', 'T', 'B'):
            Q = Fixed(roles, dts, sol, (ev,))
            r, info = Q.solve(max_iter=10**6, tlimit=60)
            res.append(r)
            if r != 'SAT':
                break
        stats[tuple(res)] = stats.get(tuple(res), 0) + 1
        if res[-1] == 'SAT' and len(res) == 3:
            Q = Fixed(roles, dts, sol, ('M', 'T', 'B'))
            r, info = Q.solve(max_iter=10**6, tlimit=300)
            print('CANDIDATE', i, r, sol, info[0] if r == 'SAT' else info, flush=True)
        if i % 50 == 0:
            print('#', i, stats, '%.0fs' % (time.time() - t0), flush=True)
    print('done', stats, flush=True)
