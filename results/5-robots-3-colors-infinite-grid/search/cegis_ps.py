"""3-color trip with two pair states.

s1 = (front L, rear F), s2 = (front L, rear X). The pair changes state at each meeting, so it
can tell the pebble (met in state s1) from the top beacon (met in state s2) even with one color.
  P : s1 up col 0 passes pebble (-1,A)        -> marker at (1,A), s2 goes on up col 0
  T : s2 up col 0 meets top beacon (-1,A)     -> beacon at (1,A+dt), s1 goes down col 1
  M : s1 down col 1 meets marker (1,A) head-on -> pebble at (1,A+2), s2 goes on down col 1
  B : s2 down col 1 meets bottom beacon (0,0) -> beacon at (2,0), s1 goes up col 2
Rules may be adversary-chosen (symmetric views); every branch must reach the goal.
"""
import sys, time, itertools, argparse
import sim
from cegis import L, F, X
import cegis_nd

S1 = (L, F)
S2 = (L, X)


def pair_goal(others_opts, col, up, state, mind=3):
    """others_opts: list of alternative dicts for the lone robots"""
    front, rear = state
    alts = [frozenset(o.items()) for o in others_opts]

    def goal(conf, t):
        if len(conf) != len(others_opts[0]) + 2:
            return False
        for others in alts:
            if not all(conf.get(p) == c for p, c in others):
                continue
            rest = {p: c for p, c in conf.items() if (p, c) not in others}
            ps = sorted(rest)
            p1, p2 = ps
            if p1[0] != col or p2[0] != col or p2[1] != p1[1] + 1:
                continue
            lo, hi = rest[p1], rest[p2]
            if up and not (lo == rear and hi == front):
                continue
            if not up and not (lo == front and hi == rear):
                continue
            if all(abs(p[0] - q[0]) + abs(p[1] - q[1]) >= mind for p in ps for q, _ in others):
                return True
        return False
    return goal


class PS(cegis_nd.NDSynth):
    def __init__(self, roles, dts=(0,)):
        self.dts = dts
        super().__init__(roles)

    def _presets(self):
        for fr, re in (S1, S2):
            pair = {(0, 0): re, (0, 1): fr}
            self.set_preset(pair, (0, 0), (0, 1), re)
            self.set_preset(pair, (0, 1), (0, 1), fr)
        for c in range(3):
            self.set_preset({(0, 0): c}, (0, 0), (0, 0), c)

    def specs(self):
        p, m, t, bt = self.roles
        A = 20
        box = (-6, 8, -6, 40)
        out = []
        s = {(0, A - 6): F, (0, A - 5): L, (-1, A): p}
        out.append(('P', s, pair_goal([{(1, A): m}], 0, True, S2), 40, box))
        s = {(0, A - 6): X, (0, A - 5): L, (-1, A): t}
        out.append(('T', s, pair_goal([{(1, A + d): t} for d in self.dts], 1, False, S1), 40, box))
        s = {(1, A + 5): L, (1, A + 6): F, (1, A): m}
        out.append(('M', s, pair_goal([{(1, A + 2): p}], 1, False, S2), 40, box))
        s = {(1, 5): L, (1, 6): X, (0, 0): bt}
        out.append(('B', s, pair_goal([{(2, d): bt} for d in self.dts], 2, True, S1), 40, (-6, 8, -6, 20)))
        return out


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--tlimit', type=int, default=120)
    ap.add_argument('--shard', default='0/1')
    ap.add_argument('--dts', default='0')
    a = ap.parse_args()
    si, sn = map(int, a.shard.split('/'))
    dts = tuple(map(int, a.dts.split(',')))
    names = 'LFX'
    for i, roles in enumerate(itertools.product(range(3), repeat=4)):
        if i % sn != si:
            continue
        S = PS(roles, dts)
        t0 = time.time()
        r, info = S.solve(tlimit=a.tlimit)
        print('pebble=%s marker=%s top=%s bottom=%s' % tuple(names[x] for x in roles), r,
              info if r != 'SAT' else info[1], 'views', len(S.acts), getattr(S, 'reason', ''),
              '%.1fs' % (time.time() - t0), flush=True)
        if r == 'SAT':
            rules = info[0]
            print('  RULES', {k: v for k, v in rules.items()}, flush=True)


# ---- hand-designed meeting P (pebble L, marker L): see notes in runs/ps_notes.md
def hand_P(S):
    A = 0
    sp = S.set_preset
    # round 0: F(0,-1) L(0,0) pebble L(-1,0)
    sp({(0, -1): F, (0, 0): L, (-1, 0): L}, (0, 0), (0, 1), F)      # front steps up, turns F
    sp({(0, 0): L, (-1, 0): L}, (-1, 0), (0, 0), X)                 # lone L seeing one L: stay, turn X
    # round 1: X(-1,0) F(0,0) F(0,1)
    sp({(-1, 0): X, (0, 0): F, (0, 1): F}, (0, 0), (1, 0), X)        # old rear goes right, becomes the marker
    sp({(-1, 0): X, (0, 0): F}, (-1, 0), (1, 0), X)                 # X seeing one F: step towards it
    sp({(0, 0): F, (0, 1): F}, (0, 1), (0, 0), L)                   # F seeing one F: stay, turn L
    # round 2: marker X(1,0), X(0,0), L(0,1)
    sp({(0, 0): X, (1, 0): X}, (1, 0), (0, 0), L)                   # X seeing one X: stay, turn L
    sp({(0, 0): X, (1, 0): X, (0, 1): L}, (0, 0), (0, 1), X)        # new rear follows


class PST(PS):
    def _presets(self):
        super()._presets()
        hand_P(self)
