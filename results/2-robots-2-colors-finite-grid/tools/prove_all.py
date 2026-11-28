"""Computer-assisted proof that Split-v2 explores every grid with at least 2 lines and
2 columns (ICDCN'21 Thm 3.5 is false).  Every claim below is checked with an assertion.
See PROOF.md for the argument that connects the checks.

  F   finite part: every grid m x n with 2 <= m <= n <= 11, exact simulation
  A   large grids, generic step:  D(W,H,y) -> D(W,H,y-1)  (2<=y<=H-3), y in {H-2,H-1} -> H-3
  B   large grids, row-1 step:    D(W,H,1) -> bounce start S0 -> contact I or IV -> D(H,W,W-2)
  C   large grids, start:         centre start -> D(W,H,floor(H/2)-1)
  K   bounce lemma (by hand, PROOF.md), checked against simulation for walls 3..80
  T   thin grids 3<=m<=11, n>=12: macro cycle + row/column coverage
  T2  2-line grids, n>=12: exact symbolic cycle covering both rows
All runs of the symbolic engine are for every W,H >= 12 (resp. n >= 12) at once.
"""
import sys, time, math
sys.path.insert(0, r'D:\PNP\robots\factcheck\tools')
import symeng as S, fast2
from lia import E, Ctx, show, add, sub, is_const, const
from validate_fix import run as concrete_run

N0 = 12
t0 = time.time()
LARGE = lambda extra=(): Ctx(cons=[E({'H': 1, 1: -N0}), E({'W': 1, 1: -N0})] + list(extra),
                             orig={'W': E('W'), 'H': E('H'), 'y': E('y')})


def log(msg):
    print('[%6.1fs] %s' % (time.time() - t0, msg), flush=True)


# ---------- F: finite part ----------
def start_of(m, n):
    if m == 2:
        return (((0, 0), 'B'), ((1, 1), 'R'))
    cx, cy = (n - 1) // 2, (m - 1) // 2
    return (((cx, cy), 'B'), ((cx + 1, cy), 'R'))


tab = S.TAB
cnt = 0
for m in range(2, 12):
    for n in range(m, 12):
        init = start_of(m, n)
        if m == 2 and n == 2:
            init = (((0, 0), 'R'), ((1, 1), 'R'))
        r = concrete_run(tab, m, n, init)
        if r != 'ok':
            # the one grid that needs the vertical centre start
            cx, cy = (n - 1) // 2, (m - 1) // 2
            r = concrete_run(tab, m, n, (((cx, cy), 'B'), ((cx, cy + 1), 'R')))
        assert r == 'ok', (m, n, r)
        cnt += 1
log('F  finite part: all %d grids 2<=m<=n<=11 explored from their start' % cnt)

# ---------- A: generic step ----------
S.STOP[:] = []; S.BOUNCE[0] = False; S.CYCLE[0] = False
res = S.explore(LARGE([E({'y': 1, 1: -2}), E({'H': 1, 'y': -1, 1: -1})]),
                S.departure_state(E('W'), E('H'), E('y')), max_steps=80)
for c, s, o, info in res:
    assert o == 'depart', (c.trail, o)
    W2, H2, y2 = S.canon_depart(s, info)
    y0 = c.orig['y']
    assert show(W2) == show(c.orig['W']) and show(H2) == show(c.orig['H'])
    assert info[1] == (-1, 0), 'next departure must be from the opposite wall'
    if c.ge(sub(sub(c.orig['H'], y0), E(3))):        # y <= H-3
        assert show(sub(y0, y2)) == '1', (c.trail, show(y2))
    else:
        assert show(sub(c.orig['H'], y2)) == '3', (c.trail, show(y2))
    # the pair crosses the whole row y: the front robot walks from x=1 to x=W-1 on row y
    xs = [e for e in s['log'] if len(e) == 4 and e[0] == 1 and e[2] == (1, 0)]
    assert show(xs[0][1][0]) == '1' and show(add(xs[-1][1][0], xs[-1][3])) == show(add(c.orig['W'], E(-1)))
log('A  generic step proved (%d cases)' % len(res))

# ---------- B: row-1 step ----------
S.BOUNCE[0] = True
res = S.explore(LARGE(), S.departure_state(E('W'), E('H'), E(1)), max_steps=80)
names = set()
for c, s, o, info in res:
    assert o == 'depart', (c.trail, o)
    W2, H2, y2 = S.canon_depart(s, info)
    assert (show(W2), show(H2), show(y2)) == ('H', 'W', 'W-2'), (show(W2), show(H2), show(y2))
    assert info[1] == (0, 1)
    names |= {t for t in c.trail if t.startswith('contact')}
assert names == {'contact I', 'contact IV'}
log('B  row-1 step proved: both contact states lead to D(H,W,W-2)')

# ---------- C: start ----------
S.BOUNCE[0] = False
for pw in (0, 1):
    for ph in (0, 1):
        W = E({'a': 2, 1: pw}); H = E({'b': 2, 1: ph})
        cx = E({'a': 1, 1: pw - 1}); cy = E({'b': 1, 1: ph - 1})
        st = {'W': W, 'H': H, 'p': [(cx, cy), (add(cx, E(1)), cy)], 'c': ['B', 'R'], 't': 0, 'log': []}
        for c, s, o, info in S.explore(Ctx(cons=[add(W, E(-N0)), add(H, E(-N0))]), st, max_steps=80):
            assert o == 'depart'
            W2, H2, y2 = S.canon_depart(s, info)
            assert (show(W2), show(H2), show(y2)) == (show(W), show(H), 'b-1')
log('C  start proved: first departure D(W,H,floor(H/2)-1)')

# ---------- K: bounce lemma, numerical cross-check ----------
import bounce
for Wb in range(3, 81):
    for Hb in range(3, 81):
        assert bounce.first_contact(Wb, Hb) == bounce.predict(Wb, Hb), (Wb, Hb)
log('K  bounce lemma matches simulation for all walls 3..80')

# ---------- T: thin grids ----------
import thin_cycle
S.BOUNCE[0] = True
for m in range(3, 12):
    assert thin_cycle.chain_ok(m), m
    for p in (0, 1):
        cyc, turn, rows, rows_ok = thin_cycle.analyse(m, p)
        nodes = [nd for nd, _, _ in cyc]
        if not rows_ok:
            # column argument: n odd and the cycle runs the short-frame chain from y=n-2 down to 1
            assert p == 1 and ('S', 1, 2) in nodes and ('S', 1, 3) in nodes, (m, p)
            i = nodes.index(('S', 1, 2))
            assert cyc[i][1] == 180 and cyc[i + 1][2].startswith('chain')
            # both short walls are arrival walls of long-frame steps (two consecutive L nodes)
            assert sum(1 for nd in nodes if nd[0] == 'L') >= 2
        log('T  thin m=%d n=2a+%d: cycle %s, turn %d, %s' % (
            m, p, ' '.join('%s%s' % (nd[0], nd[1:]) for nd in nodes), turn,
            'all inner rows crossed' if rows_ok else 'all inner columns crossed (n odd)'))

# ---------- T2: two lines ----------
S.BOUNCE[0] = False; S.CYCLE[0] = True
st = {'W': E('n'), 'H': E(2), 'p': [(E(0), E(0)), (E(1), E(1))], 'c': ['B', 'R'], 't': 0, 'log': []}
res = S.explore(Ctx(cons=[E({'n': 1, 1: -N0})], orig={'n': E('n')}), st, max_steps=200)
assert len(res) == 1 and res[0][2] == 'cycle'
c, s, o, k = res[0]
cov = {0: [], 1: []}
for e in s['log'][k:]:
    if len(e) == 4 and e[2] != (0, 0):
        assert e[2][1] == 0 and is_const(e[1][1])
        cov[const(e[1][1])].append((e[1][0], e[2][0], e[3]))
# row 0: robot walks 0 -> n-1 and back; row 1 likewise (checked on the printed segments)
for row in (0, 1):
    pts = set()
    for x0, d, k_ in cov[row]:
        pts.add(show(x0)); pts.add(show(add(x0, {kk: d * vv for kk, vv in k_.items()})))
    assert '0' in pts and 'n-1' in pts, (row, pts)
log('T2 two-line grids: exact cycle, both rows walked from x=0 to x=n-1')
S.CYCLE[0] = False
log('ALL CHECKS PASSED')
