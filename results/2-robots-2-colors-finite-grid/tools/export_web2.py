"""Export Split-v2 (Split + one changed rule X11: a red robot in a corner seeing a red
robot turns blue) to the robots.app.bramas.fr format, with starts for small grids."""
import sys, pickle, base64, urllib.parse
sys.path.insert(0, r'D:\PNP\robots\factcheck\tools')
from split2 import build, SPLIT
from lumi import Rule
import fast2
from validate_fix import run
ext = [Rule(c, p, mv, nc, nm) for c, p, mv, nc, nm in pickle.load(open(r'D:\PNP\robots\factcheck\out\split_extra.pkl', 'rb'))]
for r in ext:
    if r.name.startswith('X11'):
        assert r.center == 'R' and r.move == (0, 0); r.newcolor = 'B'; r.name = 'X11v2'
rules = build(SPLIT) + ext
tab = fast2.from_rules(rules)
fix = pickle.load(open(r'D:\PNP\robots\factcheck\out\local3_found.pkl', 'rb'))[0]
ref = fast2.load_split()
for e, o in fix: ref.e[e] = o
assert tab.e == ref.e, 'export table differs from validated table'
pickle.dump([(r.center, dict(r.pattern), r.move, r.newcolor, r.name) for r in ext], open(r'D:\PNP\robots\factcheck\out\split_v2_extra.pkl', 'wb'))

def start(m, n):
    cx, cy = (n - 1) // 2, (m - 1) // 2
    cands = [(((cx, cy), 'B'), ((cx + 1, cy), 'R'))]
    if m == 2: cands.insert(0, (((0, 0), 'B'), ((1, 1), 'R')))
    for s in cands:
        if run(tab, m, n, s) == 'ok': return s
    g, _ = fast2.good_cycles(tab, m, n)
    p, cp, q, cq = g[0][0]
    return (((p % n, p // n), cp), ((q % n, q // n), cq))

MV = {(0, 0): 'idle', (0, 1): 'front', (0, -1): 'back', (-1, 0): 'left', (1, 0): 'right'}
def st(r, o):
    s = r.pattern[o]; assert len(s) == 1, (r.name, s); return next(iter(s))
out = ['****** OPTIONS ******', 'chirality: true', 'visibilityRange: 1', 'dimension: 2',
       'colors: { R: "#e74c3c", B: "#3498db" }', '', '****** INITIAL CONFIGURATIONS ******', '']
GRIDS = [(3, 7), (3, 12), (3, 20), (2, 2), (2, 3), (2, 9), (4, 4), (5, 9), (10, 10), (13, 10)]
for (m, n) in GRIDS:
    s = dict(start(m, n))
    out.append('%dx%d: [%d,%d,1],3' % (m, n, n, m))
    for row in range(m):
        y = m - 1 - row
        out.append(''.join(s.get((x, y), '.') for x in range(n)))
    out.append(''); out.append('')
    print(m, n, s)
out += ['****** RULES ******', '']
for r in rules:
    out.append(' %s' % st(r, (0, 1)))
    nc = '' if r.newcolor == r.center else ', ' + r.newcolor
    out.append('%s%s%s -> %s%s' % (st(r, (-1, 0)), r.center, st(r, (1, 0)), MV[r.move], nc))
    out.append(' %s' % st(r, (0, -1)))
    out.append('')
txt = '\n'.join(out) + '\n'
open(r'D:\PNP\robots\factcheck\out\2-robots-2-colors-split-v2.web-algo', 'w', newline='\n').write(txt)
url = 'https://robots.app.bramas.fr/?url=' + urllib.parse.quote('data:text/plain;base64,' + base64.b64encode(txt.encode()).decode(), safe='')
open(r'D:\PNP\robots\factcheck\out\split_v2_url.txt', 'w').write(url)
print(len(rules), 'rules; url length', len(url))
