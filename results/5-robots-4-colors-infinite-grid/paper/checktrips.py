import sys, os, itertools; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from evlib import *
stop=lambda c: bool(shapes.detect_S(list(c.items()),G))
def anchors(a,b): return [(0,a),(0,a+b),(1,a),(0,0)]   # P, T, M, Bt
def local(h,e,anc):
    pts=set().union(*[x for _,x in e])
    return tuple(frozenset(((p[0]-anc[0],p[1]-anc[1]),h[t][p]) for p in h[t] if p in pts) for t,_ in e) , len(h)
def sig(a,b,combo):
    h=run_branches(S(a,b),combo,stop); ev=events(h)
    return [ (tuple(frozenset(((p[0]-an[0],p[1]-an[1]),h[t][p]) for p in x) for t,x in e)) for e,an in zip(ev,anchors(a,b))], len(ev), len(h)-1
ref={c:sig(41,41,c) for c in itertools.product((0,1),repeat=2)}
bad=[]
for a in range(9,45,2):
    for b in range(5,45,2):
        for c in ref:
            s,n,L=sig(a,b,c); r,rn,rL=ref[c]
            if a==9:
                ok = n==4 and s[1:]==r[1:] and s[0]==r[0][len(r[0])-len(s[0]):]
            else:
                ok = n==4 and s==r
            ok &= (L-rL)==4*(a+b-82) - (8 if a==9 and False else 0)
            if not ok: bad.append((a,b,c,n,L-rL-4*(a+b-82)))
print('bad', bad[:20], len(bad))
