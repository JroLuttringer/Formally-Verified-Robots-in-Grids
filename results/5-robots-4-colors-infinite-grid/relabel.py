"""Recolor a known execution with as few colors as possible.

Take the geometric trajectory of a reference algorithm (robot positions per round).
Find colors col[r][t] in 0..k-1 such that a single deterministic rule table
(colored view up to symmetry -> move-orbit, new color) reproduces every move.
A view with a nontrivial stabilizer maps to the orbit of the move (a
non-deterministic rule); option --det forbids those.
"""
import sys, itertools, argparse
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import sim

ap = argparse.ArgumentParser()
ap.add_argument('algo')
ap.add_argument('-k', type=int, required=True)
ap.add_argument('-T', type=int, default=600)
ap.add_argument('--branch', type=int, default=0)
ap.add_argument('--det', action='store_true')
ap.add_argument('--out', default=None)
args = ap.parse_args()

ref = sim.parse(args.algo)
hist = sim.run(ref, args.T, args.branch, log_missing=False)

# robot tracks: follow robots through rounds using the reference actions
robots = sorted(ref.init)
pos = [[p] for p in robots]
moves = [[] for _ in robots]
for t in range(args.T):
    conf, nxt = hist[t], hist[t + 1]
    for r in range(len(robots)):
        p = pos[r][-1]
        a = ref.act(conf[p], sim.view_of(conf, p))
        cands = [m for m in (a[0] if a else [(0, 0)]) if (p[0] + m[0], p[1] + m[1]) in nxt]
        # with symmetric choice, pick the one consistent with nxt (unique in practice)
        if len(cands) != 1:
            # disambiguate: the target must hold the robot's new color and not be explained otherwise
            nc = a[1] if a else conf[p]
            cands = [m for m in cands if nxt[(p[0] + m[0], p[1] + m[1])] == nc]
        assert len(cands) >= 1, (t, r)
        m = cands[0]
        moves[r].append(m)
        pos[r].append((p[0] + m[0], p[1] + m[1]))
# sanity: positions distinct and match
for t in range(args.T + 1):
    assert set(pos[r][t] for r in range(len(robots))) == set(hist[t]), t

R = len(robots)
K = args.k
G = sim.group(ref.chirality)
pool = IDPool()
col = lambda r, t, c: pool.id(('c', r, t, c))
clauses = []
for r in range(R):
    for t in range(args.T + 1):
        lits = [col(r, t, c) for c in range(K)]
        clauses.append(lits)
        for a, b in itertools.combinations(lits, 2):
            clauses.append([-a, -b])
clauses.append([col(0, 0, 0)])

EMPTY = -1
def canon(center, nb):
    """nb: tuple N,E,S,W of ints (color or -1). returns (canonical key, list of g with g(canon)=view)"""
    best = None
    for g in G:
        # canonical candidate w = g^{-1}(view): w[d] = view[g d]
        w = tuple(nb[sim.DIRS.index(sim.app(g, d))] for d in sim.DIRS)
        if best is None or w < best[0]:
            best = (w, [g])
        elif w == best[0]:
            best[1].append(g)
    return (center,) + best[0], best[1]

def ginv(g):
    for h in G:
        if sim.mul(g, h) == ((1, 0), (0, 1)):
            return h

act_vars = {}  # (cv) -> {(moveorbit, c'): var}
def actvar(cv, morb, c2):
    d = act_vars.setdefault(cv, {})
    key = (morb, c2)
    if key not in d:
        d[key] = pool.id(('a', cv, morb, c2))
    return d[key]

for t in range(args.T):
    occ = {pos[r][t]: r for r in range(R)}
    for r in range(R):
        p = pos[r][t]
        nbr = [occ.get((p[0] + d[0], p[1] + d[1])) for d in sim.DIRS]
        involved = [r] + [x for x in nbr if x is not None]
        m = moves[r][t]
        for combo in itertools.product(range(K), repeat=len(involved)):
            cmap = dict()
            okc = True
            for x, c in zip(involved, combo):
                if x in cmap and cmap[x] != c:
                    okc = False
                cmap[x] = c
            if not okc:
                continue
            nb = tuple(EMPTY if x is None else cmap[x] for x in nbr)
            cv, gs = canon(cmap[r], nb)
            morb = frozenset(sim.app(ginv(g), m) for g in gs)
            if args.det and len(morb) > 1:
                clauses.append([-col(x, t, cmap[x]) for x in set(involved)])
                continue
            base = [-col(x, t, cmap[x]) for x in set(involved)]
            for c2 in range(K):
                clauses.append(base + [-col(r, t + 1, c2), actvar(cv, tuple(sorted(morb)), c2)])

# at most one action per canonical view
for cv, d in act_vars.items():
    vs = list(d.values())
    if len(vs) > 1:
        enc = CardEnc.atmost(vs, bound=1, vpool=pool, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)

print('k', K, 'T', args.T, 'vars', pool.top, 'clauses', len(clauses), 'views', len(act_vars), file=sys.stderr)
s = Cadical153(bootstrap_with=clauses)
ok = s.solve()
print('SAT' if ok else 'UNSAT')
if ok:
    model = set(l for l in s.get_model() if l > 0)
    names = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'
    rules = []
    for cv, d in act_vars.items():
        for (morb, c2), v in d.items():
            if v in model:
                rules.append((cv, morb, c2))
    init = {}
    for r in range(R):
        for c in range(K):
            if col(r, 0, c) in model:
                init[pos[r][0]] = names[c]
    used_colors = sorted(set(init.values()) | set(names[c2] for _, _, c2 in rules) | set(names[x] for cv, _, _ in rules for x in cv if x >= 0))
    print('colors actually used:', len(used_colors), used_colors)
    if args.out:
        nd = {(0, 1): 'front', (0, -1): 'back', (-1, 0): 'left', (1, 0): 'right', (0, 0): 'idle'}
        ch = lambda x: '.' if x < 0 else names[x]
        with open(args.out, 'w') as f:
            f.write('****** OPTIONS ******\nchirality: %s\ndimension: 2\n\n****** INITIAL CONFIGURATIONS ******\n' % ('true' if ref.chirality else 'false'))
            xs = [p[0] for p in init]; ys = [p[1] for p in init]
            for y in range(max(ys), min(ys) - 1, -1):
                f.write(''.join(init.get((x, y), '.') for x in range(min(xs), max(xs) + 1)) + '\n')
            f.write('\n\n****** RULES ******\n')
            for cv, morb, c2 in sorted(rules):
                c, n, e, s_, w = cv
                mv = nd[morb[0]] if len(morb) == 1 else '[' + ', '.join(nd[m] for m in morb) + ']'
                f.write('\n %s\n%s%s%s -> %s, %s\n %s\n' % (ch(n), ch(w), ch(c), ch(e), mv, names[c2], ch(s_)))
        print('wrote', args.out)
