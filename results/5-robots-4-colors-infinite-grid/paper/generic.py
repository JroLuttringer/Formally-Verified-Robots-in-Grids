import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from events import *
import shapes
G=sim.group(False)
def trip(a,b,ch):
    conf=S(a,b); h=[conf]
    for t in range(1,4000):
        s=sim.successors(ALGO,conf); conf=s[min(ch,len(s)-1)]; assert conf is not None
        h.append(conf)
        if shapes.detect_S(list(conf.items()),G): return h
def blocks(h,R=3):
    out=[];cur=None
    for t,c in enumerate(h):
        n=near(c,R)
        if n:
            if cur and cur[-1][0]==t-1: cur.append((t,n))
            else: cur=[(t,n)]; out.append(cur)
    res=[]
    for bl in out:
        pts=set().union(*[n for _,n in bl])
        mx=min(p[0] for p in pts); my=min(p[1] for p in pts)
        res.append(tuple(frozenset(((p[0]-mx,p[1]-my),h[t][p]) for p in n) for t,n in bl))
    return res
ref={ch:blocks(trip(41,41,ch)) for ch in (0,1)}
print('generic blocks', [len(x) for x in ref[0]], [len(x) for x in ref[1]])
for a in range(9,30,2):
    row=[]
    for b in range(3,30,2):
        ok=all(blocks(trip(a,b,ch))==ref[ch] for ch in (0,1)) if b>=5 else None
        row.append('.' if ok else ('-' if ok is None else 'X'))
    print('a=%2d'%a, ''.join(row), '  (b=3,5,...,29)')
