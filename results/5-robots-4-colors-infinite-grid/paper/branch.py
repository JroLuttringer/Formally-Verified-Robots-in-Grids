import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trace import *
import sim
def key(c): return frozenset(c.items())
def explore(conf, t0, box, maxT=40):
    """run all branches in lockstep from conf (time t0) until they merge"""
    fr=[conf]
    for t in range(t0, t0+maxT):
        nxt=[]
        for c in fr:
            for s in sim.successors(ALGO,c):
                assert s is not None
                if key(s) not in map(key,nxt): nxt.append(s)
        print('round',t+1,'branches',len(nxt))
        for c in nxt: print(pic(c,box)); print()
        fr=nxt
        if len(fr)==1 and t>t0: break
if __name__=='__main__':
    a,b,t0=map(int,sys.argv[1:4]); box=tuple(map(int,sys.argv[4:8]))
    h=run(S(a,b),t0)
    explore(h[-1],t0,box)
