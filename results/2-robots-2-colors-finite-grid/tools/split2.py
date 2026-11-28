"""Test of ICDCN'21 Thm 3.5 (2 robots, 2 colours, range 1, common chirality).

Candidate algorithm 'Split': the pair crosses the grid in the only travelling mode the
proof allows (B leading, R following, interior views V1/V2).  At a wall the robots
SPLIT: B walks clockwise, R walks counter-clockwise along the wall, each turns back
at its corner (changing colour), and they re-form a pair where they meet.  The meeting
row is the mirror row shifted by one, which breaks the 'same turn rotated by pi'
symmetry the proof's case analysis relies on.

Rules are written in the global frame of the LEFT wall (wall on the West side) and
extended to every wall by rotation (common chirality, well-defined algorithm).
Symbols: '.' empty, 'W' wall, '*' anything except a robot (wall or empty).
"""
import sys, collections
sys.path.insert(0, r'D:\PNP\robots\factcheck\tools')
from lumi import Rule, World, Algo, parse_diamond, successors, key

SETS = {'*': {'.', 'W'}}
SPLIT = [
    # travelling (interior): R follows B, B moves away from R
    ('T1', ' B\n.R.\n .', 'up', None),
    ('T2', ' R\n.B.\n .', 'down', None),
    # arrival of the leader B at the wall, then split
    ('A1', ' .\nWBR\n .', 'up', None),
    ('A2', ' .\nWB.\n R', 'up', None),
    ('A3', ' B\nWR.\n .', 'down', None),
    # lone walkers: B clockwise, R counter-clockwise
    ('L1', ' .\nWB.\n .', 'up', None),
    ('L2', ' .\nWR.\n .', 'down', None),
    # corners: turn back and swap colour
    ('K1', ' W\nWB.\n .', 'down', 'R'),
    ('K2', ' .\nWR.\n W', 'up', 'B'),
    # meeting -> re-form a pair heading East
    ('M1', ' R\nWB.\n .', 'right', None),
    ('M2', ' .\nWR.\n B', 'down', None),
    ('M3', ' .\nWRB\n .', 'right', None),
]


def build(table):
    rules = []
    for name, d, mv, nc in table:
        c, pat = parse_diamond(d, 1, SETS)
        rules.append(Rule(c, {o: frozenset(s) for o, s in pat.items()}, mv, nc, name))
    return rules


def run(rules, m, n, init, max_rounds=200000):
    """deterministic run; returns (status, info, coverage-of-cycle, period, algo)"""
    world = World(('grid', n, m), 1)
    algo = Algo(rules)
    seen, hist = {}, []
    conf = dict(init)
    for t in range(max_rounds):
        k = key(conf)
        if k in seen:
            cyc = hist[seen[k]:]
            cov = set(p for kk in cyc for p, _ in kk)
            return 'cycle', seen[k], cov, len(cyc), algo
        seen[k] = t
        hist.append(k)
        s = successors(world, algo, conf)
        if len(s) != 1:
            return 'nondet', t, None, None, algo
        if s[0][1]:
            return s[0][1], t, conf, None, algo
        conf = s[0][0]
    return 'timeout', max_rounds, None, None, algo


def show(conf, m, n):
    return '\n'.join(''.join(dict(conf).get((x, y), '.') for x in range(n)) for y in range(m - 1, -1, -1))


if __name__ == '__main__':
    rules = build(SPLIT)
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    res = collections.Counter()
    used = set()
    for m in range(lo, hi + 1):
        for n in range(lo, hi + 1):
            # start at a centre, in the travelling mode, heading West (B leading)
            cx, cy = (n - 1) // 2, (m - 1) // 2
            init = {(cx, cy): 'B', (cx + 1, cy): 'R'}
            st, t, cov, per, algo = run(rules, m, n, init)
            used |= {rules[i].name for i in algo.used}
            allv = m * n
            if st == 'cycle':
                miss = allv - len(cov)
                tag = 'OK' if miss == 0 else 'miss %d' % miss
            else:
                tag = st
            res[tag if tag == 'OK' else tag.split()[0]] += 1
            if tag != 'OK' and (m <= lo + 2 or n <= lo + 2) or len(sys.argv) > 3:
                print('%2dx%-2d %s (t=%s, period=%s)' % (m, n, tag, t, per))
                if st not in ('cycle',):
                    print(show(cov, m, n))
                    print('no-rule views:', list(algo.norule)[:3])
    print(dict(res), 'rules used', sorted(used))
