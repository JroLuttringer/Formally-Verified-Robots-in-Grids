"""Event-level synthesis allowing adversary-chosen (symmetric) rules.

A rule may give a move that its view cannot tell apart from other moves (the view is symmetric);
the adversary then picks among them. The simulation explores every adversary choice: every branch
must reach the goal, with no collision, no cycle, inside the time limit.
"""
import sys, time, itertools
import sim
from synth import MOVES
from cegis import L, F, X, view, CANON
import cegis_ev
from pysat.card import CardEnc, EncType

G = sim.group(False)
DIRS = sim.DIRS


def stabilizers():
    """for each actual view: all g that map it to its canonical form"""
    out = {}
    for v in CANON:
        c, nb = v[0], v[1:]
        best = None
        for g in G:
            w = tuple(nb[DIRS.index(sim.app(g, d))] for d in DIRS)
            if best is None or w < best[0]:
                best = (w, [g])
            elif w == best[0]:
                best[1].append(g)
        out[v] = best[1]
    return out


STAB = stabilizers()


class Need(Exception):
    pass


class Fail(Exception):
    pass


class NDSynth(cegis_ev.EvSynth):
    def declare(self, cv):
        acts = [(m, c) for m in MOVES for c in range(3)]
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

    def options(self, conf, p, rules, used):
        v = view(conf, p)
        cv, g0, _ = CANON[v]
        if cv in self.preset:
            m, nc = self.preset[cv]
            gm = sim.app(g0, m)
            return [((p[0] + gm[0], p[1] + gm[1]), nc)]
        if cv not in rules:
            raise Need(cv)
        used.add(cv)
        m, nc = rules[cv]
        dests = sorted({sim.app(g, m) for g in STAB[v]})
        return [((p[0] + d[0], p[1] + d[1]), nc) for d in dests]

    def simulate(self, conf, rules, goal, tmax, box):
        used = set()
        done = set()
        onpath = set()

        def visit(conf, depth):
            k = frozenset(conf.items())
            if k in done:
                return
            if goal(conf, depth):
                done.add(k)
                return
            if k in onpath:
                self.reason = 'cycle'; raise Fail
            if depth >= tmax:
                self.reason = 'timeout'; raise Fail
            ps = list(conf)
            opts = [self.options(conf, p, rules, used) for p in ps]
            onpath.add(k)
            for choice in itertools.product(*opts):
                new = {}
                for q, c in choice:
                    if q in new:
                        self.reason = 'collision'; raise Fail
                    new[q] = c
                mv = {ps[i]: choice[i][0] for i in range(len(ps))}
                for a_, b_ in mv.items():
                    if b_ != a_ and mv.get(b_) == a_:
                        self.reason = 'swap'; raise Fail
                for q in new:
                    if not (box[0] <= q[0] <= box[1] and box[2] <= q[1] <= box[3]):
                        self.reason = 'box'; raise Fail
                visit(new, depth + 1)
            onpath.discard(k)
            done.add(k)

        try:
            visit(dict(conf), 0)
        except Need as e:
            return 'need', e.args[0]
        except Fail:
            return 'fail', used
        return 'ok', used
