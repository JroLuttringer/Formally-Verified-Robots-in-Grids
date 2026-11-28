import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from evlib import *
def det_run(conf, n):
    h=[conf]
    for _ in range(n):
        s=sim.successors(ALGO,conf)
        assert len(s)==1, 'second choice inside detour'
        conf=s[0]; h.append(conf)
    return h
def check(conf0, T):
    conf=conf0; out=[]
    for t in range(T):
        s=sim.successors(ALGO,conf)
        if len(s)>1:
            assert len(s)==2 and all(x is not None for x in s)
            A=det_run(s[0],12); B=det_run(s[1],12)
            res=None
            for k in range(0,8):
                if B[k+2]==A[k]: res=('choice1 is 2 rounds slower, merge after',k+1); break
                if A[k+2]==B[k]: res=('choice0 is 2 rounds slower, merge after',k+1); break
            out.append((t,res))
            # which robot has the symmetric view
        conf=s[0]
    return out
for a,b,T in [(21,21,170),(21,5,110),(21,3,545),(31,3,770)]:
    print(a,b,check(S(a,b),T))
