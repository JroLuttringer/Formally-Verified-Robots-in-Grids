"""Generate Typst figures (figs.typ) for the human-readable proof, straight from the simulator."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from evlib import run_branches, events, S, ALGO, G
import sim, shapes

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'figs.typ')
stop = lambda c: bool(shapes.detect_S(list(c.items()), G))
lines = []


def frame(c, box):
    x0, x1, y0, y1 = box
    return [''.join(c.get((x, y), '.') for x in range(x0, x1 + 1)) for y in range(y1, y0 - 1, -1)]


def lab(v, base, name):
    k = v - base
    if name is None:
        return str(v).replace('-', '−')
    if k == 0:
        return name
    return '%s%s%d' % (name, '+' if k > 0 else '−', abs(k))


def strip(var, h, t0, t1, box, ybase=0, yname=None, start_label=0, cols=9, marks=()):
    """one Typst variable holding a sequence of pictures h[t0..t1] of the window box"""
    x0, x1, y0, y1 = box
    ylabels = [lab(y, ybase, yname) for y in range(y1, y0 - 1, -1)]
    xlabels = [str(x).replace('-', '−') for x in range(x0, x1 + 1)]
    items = []
    for t in range(t0, t1 + 1):
        rows = frame(h[t], box)
        items.append('(t: "%s", rows: (%s,))' % (str(t - t0 + start_label), ', '.join('"%s"' % r for r in rows)))
    lines.append('#let %s = strip(cols: %d, ylabels: (%s,), xlabels: (%s,), (%s,))' % (
        var, cols, ', '.join('"%s"' % l for l in ylabels), ', '.join('"%s"' % l for l in xlabels), ', '.join(items)))


def evbox(e, margin=1):
    pts = set().union(*[x for _, x in e])
    xs = [p[0] for p in pts]; ys = [p[1] for p in pts]
    return (min(xs) - margin, max(xs) + margin, min(ys) - margin, max(ys) + margin)


# ---------- generic trip, a = b = 41, no detour (combo (0,1)), and the two detours
A = B = 41
fast = run_branches(S(A, B), (0, 1), stop)
evs = events(fast)
names = ['P', 'T', 'M', 'Bt']
bases = [(A, 'a'), (A + B, 'a+b'), (A, 'a'), (0, None)]
for nm, e, (yb, yn) in zip(names, evs, bases):
    t0, t1 = e[0][0], e[-1][0] + 1
    strip('ev' + nm, fast, t0, t1, evbox(e), yb, yn)
    print(nm, 'rounds', t0, t1, 'box', evbox(e))

# walking pair: 3 pictures
strip('walk', fast, 4, 8, (-1, 1, 7, 12), 0, None, start_label=0)

# detours at T and at Bt
def detour_strip(var, h0, tc, box, yb, yn):
    conf = h0[tc]
    s = sim.successors(ALGO, conf)
    seqs = []
    for first in s:
        h = [conf, first]
        c = first
        for _ in range(4):
            c = sim.successors(ALGO, c)[0]; h.append(c)
        seqs.append(h)
    # slow branch: the one whose round-3 picture equals the other's round-1 picture
    if seqs[1][3] == seqs[0][1]:
        fs, sl = seqs
    else:
        sl, fs = seqs
    strip(var + 'Fast', fs, 0, 2, box, yb, yn)
    strip(var + 'Slow', sl, 0, 4, box, yb, yn)

tT = [t for t in range(len(fast) - 1) if len(sim.successors(ALGO, fast[t])) > 1]
print('choice rounds', tT)
detour_strip('detT', fast, tT[0], evbox(evs[1]), A + B, 'a+b')
detour_strip('detB', fast, tT[1], evbox(evs[3]), 0, None)

# ---------- shape pictures: S(13,7) and the result of one trip
s0 = S(13, 7)
lines.append('#let shapeS = conf(ylabels: (%s,), xlabels: ("−1","0","1","2","3"), (%s,))' % (
    ', '.join('"%d"' % y for y in range(21, -2, -1)), ', '.join('"%s"' % r for r in frame(s0, (-1, 3, -1, 21)))))
s95 = S(9, 5)
lines.append('#let shapeStart = conf(ylabels: (%s,), xlabels: ("−1","0","1"), (%s,))' % (
    ', '.join('"%d"' % y for y in range(15, -2, -1)), ', '.join('"%s"' % r for r in frame(s95, (-1, 1, -1, 15)))))
h = run_branches(S(13, 7), (0, 1), stop)
lines.append('#let shapeS2 = conf(ylabels: (%s,), xlabels: ("−1","0","1","2","3"), (%s,))' % (
    ', '.join('"%d"' % y for y in range(21, -2, -1)), ', '.join('"%s"' % r for r in frame(h[-1], (-1, 3, -1, 21)))))
print('trip S(13,7) rounds', len(h) - 1)

# ---------- short trip b = 5 (a = 41): P, then T and M back to back
A5 = 41
h5 = run_branches(S(A5, 5), (0, 1), stop)
ev5 = events(h5)
print('b=5 events', [(e[0][0], e[-1][0]) for e in ev5])
e = ev5[1]
strip('evTM5', h5, e[0][0], e[-1][0] + 1, evbox(e), A5, 'a', cols=8)

# ---------- corner, a = 41
AC = 41
hc = run_branches(S(AC, 3), [0] * 40, stop)
# use fast choices: re-run choosing the fast successor each time
def fast_run(conf, T):
    h = [conf]
    for _ in range(T):
        s = sim.successors(ALGO, conf)
        if len(s) > 1:
            a0 = [s[0]]; c = s[0]
            b0 = [s[1]]; d = s[1]
            for _ in range(2):
                d = sim.successors(ALGO, d)[0]; b0.append(d)
            conf = s[0] if b0[2] == s[0] else s[1]
        else:
            conf = s[0]
        h.append(conf)
        if stop(conf) and len(h) > 5:
            break
    return h
hc = fast_run(S(AC, 3), 3000)
evc = events(hc)
print('corner rounds', len(hc) - 1, 'events', len(evc))
corner_rows = []
for i, e in enumerate(evc):
    t0, t1 = e[0][0], e[-1][0] + 1
    bx = evbox(e)
    top = bx[2] > 8
    if not top and bx[3] > 8:      # bottom turn with a static diagonal pair at the top in the union: keep the bottom only
        pts = [p for _, x in e for p in x if p[1] < 8]
        xs = [p[0] for p in pts]; ys = [p[1] for p in pts]
        bx = (min(xs) - 1, max(xs) + 1, min(ys) - 1, max(ys) + 1)
    strip('corner%d' % (i + 1), hc, t0, t1, bx, AC if top else 0, 'a' if top else None, cols=8)
    corner_rows.append((i + 1, top, t0, t1))
    print('corner event', i + 1, 'top' if top else 'bottom', t0, t1, bx)

# whole-configuration snapshots between corner events (positions only, relative to a)
def describe(c):
    out = []
    for (x, y), col in sorted(c.items(), key=lambda pc: (-pc[0][1], pc[0][0])):
        yy = ('a+%d' % (y - AC) if y > AC else ('a' if y == AC else 'a−%d' % (AC - y))) if y > AC // 2 else str(y).replace('-', '−')
        out.append('%s(%s, %s)' % (col, str(x).replace('-', '−'), yy))
    return ' '.join(out)
lines.append('#let corners = (%s,)' % ', '.join('corner%d' % (i + 1) for i in range(len(evc))))
lines.append('#let cornerTable = (')
for i, e in enumerate(evc):
    t1 = e[-1][0] + 1
    lines.append('  ("%d", "%s"),' % (i + 1, describe(hc[t1])))
lines.append(')')
lines.append('#let cornerStart = "%s"' % describe(hc[0]))

# ---------- rules
def rules_table():
    txt = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '5-robots-4-colors.web-algo'), encoding='utf-8').read()
    body = txt.split('****** RULES ******')[1].strip('\n')
    blocks = [b for b in body.split('\n\n') if b.strip()]
    items = []
    arrow = {'front': '↑', 'back': '↓', 'left': '←', 'right': '→', 'idle': '·', '[back, front]': '↑ or ↓'}
    for b in blocks:
        l = b.split('\n')
        n = l[0].strip(); s = l[2].strip()
        mid, act = l[1].split('->')
        w, cc, e = mid.strip()[0], mid.strip()[1], mid.strip()[2]
        mv, col = act.strip().rsplit(',', 1)
        items.append('rule("%s","%s","%s","%s","%s","%s","%s")' % (n, w, cc, e, s, arrow[mv.strip()], col.strip()))
    lines.append('#let rulesList = (%s,)' % ', '.join(items))
    print('rules', len(items))
rules_table()

open(OUT, 'w', encoding='utf-8').write('#import "lib.typ": *\n' + '\n'.join(lines) + '\n')
print('wrote', OUT)
