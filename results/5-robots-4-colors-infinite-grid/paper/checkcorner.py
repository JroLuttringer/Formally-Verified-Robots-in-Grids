import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from evlib import *
import detours
stop=lambda c: bool(shapes.detect_S(list(c.items()),G))
def sig(a):
    h=run_branches(S(a,3),[0]*40,stop)
    out=[]
    for e in events(h):
        pts=set().union(*[x for _,x in e]); ys=[p[1] for p in pts]
        an=(0,a) if min(ys)>8 else (0,0)
        out.append(tuple(frozenset(((p[0],p[1]-(a if p[1]>a//2 else 0)),h[t][p]) for p in x) for t,x in e))
    m=shapes.detect_S(list(h[-1].items()),G)[0]
    return out, len(h)-1, m[:3], m[3][0]
ra,rl,rm,rb=sig(41)
print('ref events',len(ra),'len',rl,rm,rb)
for a in range(9,82,2):
    s,l,m,bp=sig(a)
    dt=detours.check(S(a,3),l)
    okd=all(r is not None for _,r in dt) and len(dt)==10
    print(a, 'same' if s==ra else 'DIFF(%d events)'%len(s), 'len-22a',l-22*a, m, bp, 'detours ok' if okd else 'DETOUR?')
