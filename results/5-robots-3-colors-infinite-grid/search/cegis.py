"""Counterexample-guided synthesis of 3-color rules for a given repeating shape.

Shape(a, b) (frame): bottom beacon (bx, 0) color cb; pair F at (0, h), L at (0, h+1), walking up;
pebble (px, a) color cp; top beacon (tx, a+b) color ct.
Spec:
  trip   : Shape(a, b) -> Shape(a+2, b-2) translated by (2, 0)            (several a, b)
  corner : Shape(a, 3) -> Shape(a0, a+5-a0) in any orientation / position   (several a)
The pair walks one node per round with 2 colors (preset rules); lone robots stay (preset).
A SAT solver proposes the other rules; each failed simulation adds a clause forbidding the exact
combination of rules that this simulation used. UNSAT = no deterministic 3-color rule table
realises this shape.
"""
import sys, itertools, time, argparse
import sim
from synth import build_tables, MOVES
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

L, F, X = 0, 1, 2
G = sim.group(False)
DIRS = sim.DIRS
CANON = build_tables(3)


def view(conf, p):
    return (conf[p],) + tuple(conf.get((p[0] + d[0], p[1] + d[1]), -1) for d in DIRS)


def norm(conf):
    mx = min(p[0] for p in conf); my = min(p[1] for p in conf)
    return frozenset(((p[0] - mx, p[1] - my), c) for p, c in conf.items())


class Synth:
    def __init__(self, tpl, a0=9, verbose=False):
        self.tpl = tpl
        self.a0 = a0
        self.s = Cadical153()
        self.var = {}        # (cv, action) -> var
        self.acts = {}       # cv -> list of actions
        self.preset = {}     # cv -> action
        self.nv = 0
        self.verbose = verbose
        self._presets()

    # ---------- variables
    def declare(self, cv):
        allowed = CANON_ALLOWED[cv]
        acts = [(m, c) for m in allowed for c in range(3)]
        self.acts[cv] = acts
        lits = []
        for act in acts:
            self.nv += 1
            self.var[(cv, act)] = self.nv
            lits.append(self.nv)
        enc = CardEnc.equals(lits=lits, bound=1, top_id=self.nv, encoding=EncType.seqcounter)
        self.nv = max(self.nv, enc.nv)
        for cl in enc.clauses:
            self.s.add_clause(cl)

    def set_preset(self, conf, p, move, newc):
        cv, g, allowed = CANON[view(conf, p)]
        for m in MOVES:
            if sim.app(g, m) == move:
                self.preset[cv] = (m, newc)
                return
        raise ValueError

    def _presets(self):
        pair = {(0, 0): F, (0, 1): L}
        self.set_preset(pair, (0, 0), (0, 1), F)
        self.set_preset(pair, (0, 1), (0, 1), L)
        for c in range(3):
            self.set_preset({(0, 0): c}, (0, 0), (0, 0), c)

    # ---------- shapes
    def shape(self, a, b):
        bx, h, px, tx, cb, cp, ct = self.tpl
        conf = {(bx, 0): cb, (0, h): F, (0, h + 1): L, (px, a): cp, (tx, a + b): ct}
        return conf if len(conf) == 5 else None

    def match(self, conf):
        """all (g, origin, a, b) such that conf = g(Shape(a, b)) + origin"""
        bx, h, px, tx, cb, cp, ct = self.tpl
        out = []
        for g in G:
            gi = [k for k in G if sim.mul(g, k) == ((1, 0), (0, 1))][0]
            rc = {sim.app(gi, p): c for p, c in conf.items()}
            for p, c in rc.items():
                if c != F or rc.get((p[0], p[1] + 1)) != L:
                    continue
                o = (p[0], p[1] - h)
                if rc.get((o[0] + bx, o[1])) != cb:
                    continue
                rest = {q: c2 for q, c2 in rc.items() if q not in (p, (p[0], p[1] + 1), (o[0] + bx, o[1]))}
                if len(rest) != 2:
                    continue
                P = [q for q, c2 in rest.items() if c2 == cp and q[0] == o[0] + px]
                for q in P:
                    T = [r for r, c3 in rest.items() if r != q and c3 == ct and r[0] == o[0] + tx and r[1] > q[1]]
                    if T and q[1] - o[1] > h + 1:
                        out.append((g, o, q[1] - o[1], T[0][1] - q[1]))
        return out

    # ---------- simulation with the current rule table
    def simulate(self, conf, rules, goal, tmax, box):
        """returns ('ok', used) | ('need', cv) | ('fail', set of rules responsible)"""
        prov = {p: frozenset() for p in conf}     # rules that influenced each robot
        used = set()
        seen = set()
        for t in range(tmax):
            moves = {}
            for p in conf:
                cv, g, _ = CANON[view(conf, p)]
                pv = set(prov[p])
                for d in DIRS:
                    q = (p[0] + d[0], p[1] + d[1])
                    if q in conf:
                        pv |= prov[q]
                if cv in self.preset:
                    m, nc = self.preset[cv]
                else:
                    if cv not in rules:
                        return 'need', cv
                    m, nc = rules[cv]
                    used.add(cv)
                    pv.add(cv)
                gm = sim.app(g, m)
                moves[p] = ((p[0] + gm[0], p[1] + gm[1]), nc, frozenset(pv))
            new = {}; newprov = {}
            for p, (q, c, pv) in moves.items():
                if q in new:
                    self.reason = 'collision'
                    return 'fail', set(pv) | set(newprov[q])
                new[q] = c; newprov[q] = pv
            for p, (q, c, pv) in moves.items():
                if q != p and q in moves and moves[q][0] == p:
                    self.reason = 'swap'
                    return 'fail', set(pv) | set(moves[q][2])
            conf, prov = new, newprov
            for p in conf:
                if not (box[0] <= p[0] <= box[1] and box[2] <= p[1] <= box[3]):
                    self.reason = 'box'
                    return 'fail', set(prov[p])
            if goal(conf, t + 1):
                return 'ok', used
            n = norm(conf)
            if n in seen:
                self.reason = 'repeat'
                return 'fail', used
            seen.add(n)
        self.reason = 'timeout'
        return 'fail', used

    def specs(self):
        out = []
        for a, b in [(9, 5), (9, 9), (11, 7), (13, 5), (9, 13), (13, 9), (15, 7), (17, 5), (11, 11)]:
            s0 = self.shape(a, b)
            tgt = self.shape(a + 2, b - 2)
            if s0 is None or tgt is None:
                return None
            tgt = frozenset(((p[0] + 2, p[1]), c) for p, c in tgt.items())
            out.append(('trip%d,%d' % (a, b), s0, (lambda T: lambda c, t: frozenset(c.items()) == T)(tgt),
                        6 * (a + b) + 120, (-12, 16, -12, a + b + 12)))
        for a in (11, 13, 17, 21):
            s0 = self.shape(a, 3)
            N2 = a + 5
            def goal(c, t, N2=N2):
                return any(m[2] == self.a0 and m[2] + m[3] == N2 for m in self.match(c))
            out.append(('corner%d' % a, s0, goal, 40 * a + 400, (-a - 20, a + 20, -a - 20, 2 * a + 20)))
        return out

    def solve(self, max_iter=200000, tlimit=600):
        specs = self.specs()
        if specs is None:
            return 'badshape', None
        t0 = time.time()
        it = 0
        while it < max_iter and time.time() - t0 < tlimit:
            it += 1
            if not self.s.solve():
                return 'UNSAT', it
            model = set(l for l in self.s.get_model() if l > 0)
            rules = {}
            for cv, acts in self.acts.items():
                for act in acts:
                    if self.var[(cv, act)] in model:
                        rules[cv] = act
            restart = False
            failed = False
            for name, s0, goal, tmax, box in specs:
                r, info = self.simulate(dict(s0), rules, goal, tmax, box)
                if r == 'need':
                    self.declare(info)
                    restart = True
                    break
                if r == 'fail':
                    if not info:
                        return 'UNSAT(preset)', it   # fails without any free rule
                    self.s.add_clause([-self.var[(cv, rules[cv])] for cv in info])
                    failed = True
                    break
            if restart or failed:
                continue
            return 'SAT', (rules, it)
        return 'TIMEOUT', it


def _allowed():
    return {cv: allowed for (cv, g, allowed) in CANON.values()}


CANON_ALLOWED = _allowed()


def fmt(rules, preset, init):
    from synth import fmt as f
    allr = dict(preset); allr.update(rules)
    return f(allr, init)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--tpl', help='bx,h,px,tx,cb,cp,ct')
    ap.add_argument('--tlimit', type=int, default=600)
    ap.add_argument('--all', action='store_true')
    a = ap.parse_args()
    tpls = [tuple(map(int, a.tpl.split(',')))] if a.tpl else []
    for tpl in tpls:
        S = Synth(tpl)
        t0 = time.time()
        r, info = S.solve(tlimit=a.tlimit)
        print(tpl, r, info if r != 'SAT' else info[1], 'vars', S.nv, 'views', len(S.acts), '%.1fs' % (time.time() - t0), flush=True)
        if r == 'SAT':
            print(fmt(info[0], S.preset, S.shape(9, 5)))
