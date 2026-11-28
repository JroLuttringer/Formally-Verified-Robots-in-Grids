"""Computer-assisted proof that a 5-robot algorithm explores the infinite grid.

S(a, b) denotes (in some orientation g in D4 and some translation) the configuration
  Bb = A at (0,0); group D at (0,8), A at (0,9); pebble C at (-1, a); top beacon A at (-1, a+b).
Obligations checked here (each over ALL adversary branches, via engine.run):
  T  : S(a,b) -> S(a+2,b-2) (same orientation, translated by (2,0)) for symbolic a,b >= theta
  TA : same, for each concrete small a and symbolic b
  TB : same, for each concrete small b >= 5 and symbolic a
  C  : S(a,3) -> rot180 S(9, a-4) for symbolic a   (corner turn)
  B  : from the initial configuration, S(9, N0-9) is reached (concrete).
Coverage: each trip covers, column by column, the two columns x=0,1 for all rows between beacons.
"""
import sys, sim, engine
from engine import Aff, Cluster, State
from shapes import detect_S, BEA, GRP0, GRP1, PEB

M = 8
ALGO = sim.parse(sys.argv[1])
G8 = sim.group(False)
Gpat = [((0, 0), GRP0), ((0, 1), GRP1)]


def S(a, b):
    a = a if isinstance(a, Aff) else Aff(a)
    b = b if isinstance(b, Aff) else Aff(b)
    return State([Cluster(Aff(0), Aff(0), [((0, 0), BEA)]),
                  Cluster(Aff(0), Aff(8), Gpat),
                  Cluster(Aff(-1), a, [((0, 0), PEB)]),
                  Cluster(Aff(-1), a + b, [((0, 0), BEA)])])


def robots_of(s):
    return [r for c in s.cl for r in c.robots()]


def stop(s):
    if s.time == Aff(0):
        return False
    return bool(detect_S(robots_of(s), G8))


def cover_column(records, x, lo, hi):
    """do the records cover every cell (x, y) for lo <= y <= hi ?"""
    iv = []
    for r in records:
        if r[0] == 'pt':
            if (r[1] - x) == Aff(0):
                iv.append((r[2], r[2]))
        else:
            _, rx, ry, vx, vy, k = r
            if vx != 0 or (rx - x) != Aff(0):
                if vx == 0 and vy == 0 and (rx - x) == Aff(0):
                    iv.append((ry, ry))
                continue
            if vy == 0:
                iv.append((ry, ry)); continue
            end = ry + (k - 1) * vy
            iv.append((ry, end) if vy > 0 else (end, ry))
    reach = lo - 1
    while engine.less(reach, hi):
        best = None
        for s, e in iv:
            try:
                if not engine.less(reach + 1, s) and engine.less(reach, e):
                    if best is None or engine.less(best, e):
                        best = e
            except engine.Undecidable:
                continue
        if best is None:
            return False, reach
        reach = best
    return True, reach


def run_case(a, b, label):
    engine.THETA_NEEDED[0] = 0
    g = engine.run(ALGO, S(a, b), M, stop, max_events=400000)
    cov = g.check_and_cover()
    res = []
    for k in g.terminal:
        s = g.nodes[k]
        m = detect_S(robots_of(s), G8)
        assert len(m) == 1, m
        gi, a2, b2, (bp, _) = m[0]
        res.append((gi, a2, b2, bp, s.time, cov[k]))
    return res, engine.THETA_NEEDED[0], len(g.nodes)


def check_trip(a, b, label):
    res, th, n = run_case(a, b, label)
    ok = True
    A = a if isinstance(a, Aff) else Aff(a)
    B = b if isinstance(b, Aff) else Aff(b)
    for gi, a2, b2, bp, t, cov in res:
        good = gi == 0 and (a2 - A) == Aff(2) and (B - b2) == Aff(2) and bp[0] == Aff(2) and bp[1] == Aff(0)
        c0 = cover_column(cov, Aff(0), Aff(8), A + B)
        c1 = cover_column(cov, Aff(1), Aff(0), A + B)
        ok &= good and c0[0] and c1[0]
        print('  %-4s a=%-4r b=%-4r -> orient %d a=%r b=%r Bb=%r rounds=%r cover x0:%s x1:%s' % (label, a, b, gi, a2, b2, bp, t, c0[0], c1[0]))
    th = max(th, engine.THETA_NEEDED[0])  # include assumptions used by the coverage check
    print('  %-4s branches end:%d nodes:%d theta:%d  %s' % (label, len(res), n, th, 'OK' if ok else 'FAIL'))
    return ok, th


if __name__ == '__main__':
    a, b = Aff.sym('a'), Aff.sym('b')
    allok = True
    print('T: generic trip')
    ok, thT = check_trip(a, b, 'T')
    allok &= ok
    print('TA: small a (odd), symbolic b')
    thA = 0
    for av in range(9, max(thT, 19) + 1, 2):
        ok, th = check_trip(av, b, 'TA')
        allok &= ok; thA = max(thA, th)
    print('TB: small b (odd, >=5), symbolic a')
    thB = 0
    for bv in range(5, max(thT, 19) + 1, 2):
        ok, th = check_trip(a, bv, 'TB')
        allok &= ok; thB = max(thB, th)
    print('C: corner turn S(a,3)')
    res, thC, n = run_case(a, 3, 'C')
    for gi, a2, b2, bp, t, cov in res:
        okc = gi == 2 and a2 == Aff(9) and (b2 - (a - 4)) == Aff(0) and bp[0] == Aff(7) and (bp[1] + a + 5) == Aff(0)
        allok &= okc
        print('  corner -> orient %d a=%r b=%r Bb(frame)=%r rounds=%r %s' % (gi, a2, b2, bp, t, 'OK' if okc else 'FAIL'))
    print('  corner branches end:%d theta %d nodes %d' % (len(res), thC, n))
    print('thresholds: T', thT, 'TA', thA, 'TB', thB, 'C', thC)
    N0 = 38
    need = (thT <= 21 and thA <= N0 - 19 and thB <= 21 and thC <= N0 - 3)
    print('thresholds compatible with N0=%d: %s' % (N0, need))
    allok &= need
    print('B: base case from the initial configuration, every branch reaches S(9, %d) (any orientation)' % (N0 - 9))
    st = State([Cluster(Aff(0), Aff(0), list(ALGO.init.items()))])
    def stopB(s):
        return any((m[1] + m[2]) == Aff(N0) and m[1] == Aff(9) for m in detect_S(robots_of(s), G8))
    def stopB_strict(s):
        for m in detect_S(robots_of(s), G8):
            if (m[1] + m[2]).k > N0:
                raise RuntimeError('passed N0 without the expected shape')
        return stopB(s)
    gB = engine.run(ALGO, st, M, stopB_strict, max_events=10**6)
    gB.check_and_cover()
    for k in gB.terminal:
        print('  reached', detect_S(robots_of(gB.nodes[k]), G8)[0][:3], 'at round', gB.nodes[k].time)
    print('  base: terminals %d nodes %d (all branches end in the target: graph check passed)' % (len(gB.terminal), len(gB.nodes)))
    print('ALL TRIP OBLIGATIONS', 'OK' if allok else 'FAILED')
