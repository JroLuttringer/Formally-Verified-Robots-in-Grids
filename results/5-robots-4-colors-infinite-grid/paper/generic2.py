import sys, os, itertools; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from events import *
import shapes
G=sim.group(False)
def trip(a,b,choices):
    conf=S(a,b); h=[conf]; ch=list(choices)
    for t in range(1,4000):
        s=sim.successors(ALGO,conf)
        k=ch.pop(0) if len(s)>1 else 0
        conf=s[k]; assert conf is not None
        h.append(conf)
        if shapes.detect_S(list(conf.items()),G): return h
from generic import blocks
combos=list(itertools.product((0,1),repeat=2))
ref={c:blocks(trip(41,41,c)) for c in combos}
for c in combos: print(c,[len(x) for x in ref[c]])
for a in range(9,30,2):
    row=[]
    for b in range(5,30,2):
        ok=True
        for c in combos:
            bl=blocks(trip(a,b,c)); r=ref[c]
            if a==9:
                ok&= bl[1:]==r[1:] and bl[0]==r[0][len(r[0])-len(bl[0]):]
            else: ok&= bl==r
        row.append('.' if ok else 'X')
    print('a=%2d'%a, ''.join(row), '  (b=5,...,29)')
