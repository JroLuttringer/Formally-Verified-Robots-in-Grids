"""Event-level synthesis: the trip is split into 4 meetings, each with a goal chosen by hand.

Frame: the pair walks up column 0 and down column 1 (fast pair: back F, front L).
  P : pair going up col 0 passes the pebble (-1, a)      -> marker at (1, a), pair goes on up col 0
  T : pair going up col 0 meets the top beacon (-1, c)   -> top beacon at (1, c), pair goes down col 1
  M : pair going down col 1 meets the marker (1, a)      -> pebble at (1, a+2), pair goes on down col 1
  B : pair going down col 1 meets bottom beacon (0, 0)   -> bottom beacon at (2, 0), pair goes up col 2
Each meeting starts from a fixed local picture, so a failure only blames the rules used in that meeting.
Role colors (pebble p, marker m, top t, bottom bt) are parameters.
"""
import sys, time, itertools, argparse
from cegis import Synth, L, F, X, fmt
import sim


def pair_goal(others, col, up, mind=3):
    others = frozenset(others.items())

    def goal(conf, t):
        rest = {p: c for p, c in conf.items() if (p, c) not in others}
        if len(rest) != 2 or len(conf) != len(others) + 2:
            return False
        if not all(conf.get(p) == c for p, c in others):
            return False
        ps = sorted(rest)
        (p1, c1), (p2, c2) = (ps[0], rest[ps[0]]), (ps[1], rest[ps[1]])
        if p1[0] != col or p2[0] != col or p2[1] != p1[1] + 1:
            return False
        if up and not (c1 == F and c2 == L):
            return False
        if not up and not (c1 == L and c2 == F):
            return False
        return all(abs(p[0] - q[0]) + abs(p[1] - q[1]) >= mind for p in ps for q, _ in others)
    return goal


class EvSynth(Synth):
    def __init__(self, roles, extra_corner=False):
        self.roles = roles
        super().__init__((0, 4, -1, -1, roles[3], roles[0], roles[2]))

    def specs(self):
        p, m, t, bt = self.roles
        A = 20
        box = (-6, 8, -6, 40)
        out = []
        # P: pebble at (-1, A)
        s = {(0, A - 6): F, (0, A - 5): L, (-1, A): p}
        out.append(('P', s, pair_goal({(1, A): m}, 0, True), 40, box))
        # T: top beacon at (-1, A)
        s = {(0, A - 6): F, (0, A - 5): L, (-1, A): t}
        out.append(('T', s, pair_goal({(1, A): t}, 1, False), 40, box))
        # M: marker at (1, A), pair coming down col 1
        s = {(1, A + 5): L, (1, A + 6): F, (1, A): m}
        out.append(('M', s, pair_goal({(1, A + 2): p}, 1, False), 40, box))
        # B: bottom beacon at (0, 0), pair coming down col 1
        s = {(1, 5): L, (1, 6): F, (0, 0): bt}
        out.append(('B', s, pair_goal({(2, 0): bt}, 2, True), 40, (-6, 8, -6, 20)))
        return out


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--tlimit', type=int, default=60)
    a = ap.parse_args()
    names = 'LFX'
    for roles in itertools.product(range(3), repeat=4):
        p, m, t, bt = roles
        if p == t:
            continue
        S = EvSynth(roles)
        t0 = time.time()
        r, info = S.solve(tlimit=a.tlimit)
        print('pebble=%s marker=%s top=%s bottom=%s' % tuple(names[x] for x in roles), r,
              info if r != 'SAT' else info[1], 'views', len(S.acts), '%.1fs' % (time.time() - t0), flush=True)
        if r == 'SAT':
            rules = info[0]
            print('  rules:', len(rules))
