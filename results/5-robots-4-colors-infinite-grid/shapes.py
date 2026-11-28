import sim
import os
BEA, GRP0, GRP1, PEB = os.environ.get('SHAPE', 'A,D,A,C').split(',')
GRP = (GRP0, GRP1)  # colors at Bb+(0,8), Bb+(0,9)
def detect_S(robots, G):
    """robots: list of ((x,y), color) with x,y numbers or Aff. Returns list of (gidx, a, b, Bb_abs) matches."""
    out = []
    for gi, g in enumerate(G):
        gi_inv = [h for h in G if sim.mul(g, h) == ((1, 0), (0, 1))][0]
        rs = [((gi_inv[0][0] * p[0] + gi_inv[0][1] * p[1], gi_inv[1][0] * p[0] + gi_inv[1][1] * p[1]), c) for p, c in robots]
        def eq(u, v):
            d = u - v
            return (d == 0) if not hasattr(d, 'concrete') else (d.concrete() and d.k == 0)
        for (bp, bc) in rs:
            if bc != BEA: continue
            g0 = [r for r in rs if eq(r[0][0], bp[0]) and eq(r[0][1], bp[1] + 8) and r[1] == GRP[0]]
            g1 = [r for r in rs if eq(r[0][0], bp[0]) and eq(r[0][1], bp[1] + 9) and r[1] == GRP[1]]
            if not (g0 and g1): continue
            rest = [r for r in rs if r[0] != bp and r is not g0[0] and r is not g1[0]]
            rest = [r for r in rs if not (eq(r[0][0], bp[0]) and eq(r[0][1], bp[1])) and r not in (g0[0], g1[0])]
            P = [r for r in rest if r[1] == PEB and eq(r[0][0], bp[0] - 1)]
            T = [r for r in rest if r[1] == BEA and eq(r[0][0], bp[0] - 1)]
            if len(rest) == 2 and len(P) == 1 and len(T) == 1:
                out.append((gi, P[0][0][1] - bp[1], T[0][0][1] - P[0][0][1], (bp, gi)))
    return out
if __name__ == '__main__':
    import sys
    a = sim.parse(sys.argv[1]); T = int(sys.argv[2])
    h = sim.run(a, T, 0)
    G = sim.group(False)
    for t, c in enumerate(h):
        m = detect_S(list(c.items()), G)
        for gi, A, B, (bp, _) in m:
            print(t, 'orient', gi, 'a', A, 'b', B, 'Bb(in frame)', bp)
