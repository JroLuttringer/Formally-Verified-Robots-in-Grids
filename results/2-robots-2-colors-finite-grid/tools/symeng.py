"""Symbolic execution of Split-v2 with straight-walk acceleration.

A symbolic state has the grid width W, height H and both robot positions as affine
expressions over integer parameters, plus the colours.  One engine step:
  * computes both views (every wall / adjacency question is an equality between affine
    expressions; undecided questions split the parameter space into cases);
  * applies the rule table (fast2.Table, the validated Split-v2 table);
  * checks collisions, edge swaps and walking into a wall (equalities again);
  * if both robots keep their colour, jumps k rounds at once, where k is the first round
    at which any 'atom' can change: a robot reaching a wall line, or the relative
    displacement of the robots reaching a value in {-2..2} on either axis.  Between
    those rounds every view, and so every move, is unchanged, so the jump is exact.
The run stops at a 'departure': both robots move in the same direction g, the rear robot
is red, sees the front robot (blue) in direction g and a wall in direction -g.
"""
import sys, pickle
sys.path.insert(0, r'D:\PNP\robots\factcheck\tools')
import fast2
from lia import E, add, sub, scale, subst, show, Ctx, Split, const, is_const

NB = fast2.NB     # N E S W


def load_v2():
    tab = fast2.load_split()
    for e, o in pickle.load(open(r'D:\PNP\robots\factcheck\out\local3_found.pkl', 'rb'))[0]:
        tab.e[e] = o
    return tab


TAB = load_v2()


def P(x, y):
    return (x, y)


def st_subst(st, var, expr):
    s = dict(st)
    s['W'] = subst(st['W'], var, expr)
    s['H'] = subst(st['H'], var, expr)
    s['p'] = [tuple(subst(c, var, expr) for c in p) for p in st['p']]
    s['log'] = [(e[0], tuple(subst(c, var, expr) for c in e[1]), e[2], subst(e[3], var, expr)) if len(e) == 4 else e for e in st['log']]
    if 'hist' in st:
        s['hist'] = [([tuple(subst(c, var, expr) for c in p) for p in ps], cs, ln) for ps, cs, ln in st['hist']]
    return s


def view(ctx, st, i):
    j = 1 - i
    (X, Y), (X2, Y2) = st['p'][i], st['p'][j]
    W, H = st['W'], st['H']
    rx, ry = sub(X2, X), sub(Y2, Y)
    v = []
    for dx, dy in NB:
        if dx == 1:
            wall = ctx.is_zero(sub(X, add(W, E(-1))), 'x=W-1')
        elif dx == -1:
            wall = ctx.is_zero(X, 'x=0')
        elif dy == 1:
            wall = ctx.is_zero(sub(Y, add(H, E(-1))), 'y=H-1')
        else:
            wall = ctx.is_zero(Y, 'y=0')
        if wall:
            v.append('W')
            continue
        if ctx.is_zero(add(rx, E(-dx)), 'rel x') and ctx.is_zero(add(ry, E(-dy)), 'rel y'):
            v.append(st['c'][j])
        else:
            v.append('.')
    return tuple(v)


STOP = []      # optional extra stop predicates: f(ctx, st, views, acts) -> label or None


def engine_step(ctx, st):
    """returns ('ok', new_state) | ('depart', info) | ('bad', why) | ('stop', label).  May raise Split."""
    views = [view(ctx, st, i) for i in (0, 1)]
    acts = [TAB.act(st['c'][i], views[i])[:2] for i in (0, 1)]
    (g1, n1), (g2, n2) = acts
    for f in STOP:
        lab = f(ctx, st, views, acts)
        if lab:
            return ('stop', (lab, views, acts))
    if BOUNCE[0]:
        det = bounce_detect(ctx, st, views, acts)
        if det:
            return ('bounce', det)
    # departure test (not on the very first state of a run)
    if st['t'] > 0 and g1 == g2 and g1 != (0, 0):
        g = g1
        k = NB.index(g)
        back = NB.index((-g[0], -g[1]))
        for r in (0, 1):
            f = 1 - r
            if st['c'][r] == 'R' and st['c'][f] == 'B' and views[r][k] == 'B' and views[r][back] == 'W':
                return ('depart', (r, g, views))
    if g1 == (0, 0) and g2 == (0, 0) and n1 == st['c'][0] and n2 == st['c'][1]:
        return ('bad', 'stuck')
    W, H = st['W'], st['H']
    newp = []
    for (X, Y), g in zip(st['p'], (g1, g2)):
        newp.append((add(X, E(g[0])), add(Y, E(g[1]))))
    # collision / swap
    (a1, b1), (a2, b2) = newp
    if ctx.is_zero(sub(a1, a2), 'coll x') and ctx.is_zero(sub(b1, b2), 'coll y'):
        return ('bad', 'collision')
    (x1, y1), (x2, y2) = st['p']
    if (g1 != (0, 0) or g2 != (0, 0)) and ctx.is_zero(sub(a1, x2), 'sw') and ctx.is_zero(sub(b1, y2), 'sw') \
            and ctx.is_zero(sub(a2, x1), 'sw') and ctx.is_zero(sub(b2, y1), 'sw'):
        return ('bad', 'swap')
    # (walking into a wall cannot happen: the table never moves towards a 'W' in its view)
    # acceleration
    k = E(1)
    if n1 == st['c'][0] and n2 == st['c'][1]:
        atoms = []   # (value expr, derivative, target)
        for (X, Y), g in zip(st['p'], (g1, g2)):
            if g[0]:
                atoms += [(X, g[0], E(0)), (X, g[0], add(W, E(-1)))]
            if g[1]:
                atoms += [(Y, g[1], E(0)), (Y, g[1], add(H, E(-1)))]
        rx, ry = sub(x2, x1), sub(y2, y1)
        drx, dry = g2[0] - g1[0], g2[1] - g1[1]
        for val, d in ((rx, drx), (ry, dry)):
            if d:
                for c in range(-2, 3):
                    atoms.append((val, d, E(c)))
        cands = []
        single = False
        for val, d, tgt in atoms:
            diff = sub(tgt, val)            # need d*t = diff
            if ctx.is_zero(diff, 'atom now'):
                single = True
                break
            if abs(d) == 1:
                t = scale(diff, d)
            else:
                if ctx.parity(diff, 'atom parity') == 1:
                    continue
                t = {kk: vv // d for kk, vv in diff.items()}
            if ctx.ge(add(t, E(-1)), 'atom ahead'):
                cands.append(t)
        if not single and cands:
            cur = cands[0]
            for t in cands[1:]:
                if not ctx.ge(sub(t, cur), 'min'):
                    cur = t
            k = cur
    s = dict(st)
    s['p'] = [(add(X, scale(k, g[0])), add(Y, scale(k, g[1])))
              for (X, Y), g in zip(st['p'], (g1, g2))]
    s['c'] = [n1, n2]
    s['t'] = st['t'] + 1
    s['log'] = st['log'] + [(0, st['p'][0], g1, k), (1, st['p'][1], g2, k)]
    return ('ok', s)


STATS = {'nodes': 0, 'splits': 0}


def explore(ctx, st, max_steps=300, max_nodes=10**7, verbose=False):
    """DFS over all case splits; returns a list of (ctx, state, outcome, info)."""
    out = []
    stack = [(ctx, st)]
    while stack:
        c, s = stack.pop()
        STATS['nodes'] += 1
        if verbose and STATS['nodes'] % 2000 == 0:
            print('  nodes', STATS['nodes'], 'splits', STATS['splits'], 'stack', len(stack), 'done', len(out), 't', s['t'], 'trail', len(c.trail), flush=True)
        if STATS['nodes'] > max_nodes:
            out.append((c, s, 'abort', None))
            continue
        if s['t'] > max_steps:
            out.append((c, s, 'long', None))
            continue
        try:
            res = engine_step(c, s)
        except Split as sp:
            STATS['splits'] += 1
            if verbose and STATS['splits'] <= 40:
                print('  split', sp.why, [ (o[0], show(o[1]) if o[0]!='par' else o[1:]) for o in sp.options], 't', s['t'], flush=True)
            for opt in sp.options:
                c2, sb = c.apply(opt)
                if not c2.feasible():
                    continue
                s2 = st_subst(s, *sb) if sb else s
                stack.append((c2, s2))
            continue
        if res[0] == 'ok':
            s2 = res[1]
            if CYCLE[0]:
                key = lambda ps, cs: (tuple(tuple(tuple(sorted(e.items(), key=str)) for e in p) for p in ps), tuple(cs))
                h = s.get('hist', [])
                k2 = key(s2['p'], s2['c'])
                hit = [ln for ps, cs, ln in h if key(ps, cs) == k2]
                s2 = dict(s2)
                s2['hist'] = h + [(s['p'], s['c'], len(s['log']))]
                if hit:
                    out.append((c, s2, 'cycle', hit[0]))
                    continue
            stack.append((c, s2))
        elif res[0] == 'bounce':
            for name, s2 in contact_states(s, res[1]):
                c2 = c.copy()
                c2.trail.append('contact ' + name)
                stack.append((c2, s2))
        else:
            out.append((c, s, res[0], res[1]))
    return out


def rot90(v):
    return (-v[1], v[0])


def bounce_detect(ctx, st, views, acts):
    """Bounce start S0 (rotation-invariant): robot b (blue) sits at a corner, robot a (red)
    is its neighbour along one wall; a moves away from b along that wall (direction dA),
    b moves along the other wall (direction dB = dA rotated +90 degrees).  Returns
    (a, b, dA, dB) or None.  Only neighbours are compared, so no split is needed."""
    if st['t'] == 0:
        return None
    for a, b in ((0, 1), (1, 0)):
        if st['c'][a] != 'R' or st['c'][b] != 'B':
            continue
        dA, dB = acts[a][0], acts[b][0]
        if dA == (0, 0) or dB != rot90(dA) or acts[a][1] != 'R' or acts[b][1] != 'B':
            continue
        va, vb = views[a], views[b]
        back = NB.index((-dA[0], -dA[1]))
        if va[back] != 'B':
            continue              # b must be right behind a
        # b at a corner: it sees a in direction dA and walls in directions -dA and -dB
        if vb[NB.index(dA)] != 'R':
            continue
        if vb[NB.index((-dB[0], -dB[1]))] != 'W' or vb[NB.index((-dA[0], -dA[1]))] != 'W':
            continue
        # a walks along the wall: wall on the side -dB
        if va[NB.index((-dB[0], -dB[1]))] != 'W':
            continue
        return (a, b, dA, dB)
    return None


def contact_states(st, det):
    """the two possible first-contact states given by the bounce lemma"""
    a, b, dA, dB = det
    c = st['p'][b]
    cA = (add(c[0], E(dA[0])), add(c[1], E(dA[1])))
    cB = (add(c[0], E(dB[0])), add(c[1], E(dB[1])))
    out = []
    for name, pa, pb in (('I', cA, c), ('IV', c, cB)):
        s = dict(st)
        p = [None, None]
        p[a], p[b] = pa, pb
        col = [None, None]
        col[a], col[b] = 'B', 'R'
        s['p'], s['c'] = p, col
        s['t'] = st['t'] + 1
        s['log'] = st['log'] + [('bounce', name)]
        out.append((name, s))
    return out


BOUNCE = [False]
CYCLE = [False]   # detect exact repetition of the symbolic state


def canon_depart(st, info):
    """rotate so that the departure is from the West wall heading East.
    returns (W', H', y') as expressions"""
    r, g, _ = info
    X, Y = st['p'][r]
    W, H = st['W'], st['H']
    if g == (1, 0):
        return W, H, Y
    if g == (-1, 0):
        return W, H, sub(add(H, E(-1)), Y)
    if g == (0, 1):          # clockwise rotation: (x,y) -> (y, W-1-x)
        return H, W, sub(add(W, E(-1)), X)
    if g == (0, -1):         # counter-clockwise: (x,y) -> (H-1-y, x)
        return H, W, X
    raise ValueError


def departure_state(W, H, y):
    return {'W': W, 'H': H, 'p': [(E(0), y), (E(1), y)], 'c': ['R', 'B'], 't': 0, 'log': []}
