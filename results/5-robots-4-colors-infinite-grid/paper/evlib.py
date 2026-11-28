import sys, os, itertools; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trace import S, pic, ALGO
import sim, shapes
G=sim.group(False)
def d(p,q): return abs(p[0]-q[0])+abs(p[1]-q[1])
def run_branches(conf, choices, stop):
    h=[conf]; ch=list(choices)
    for t in range(1,5000):
        s=sim.successors(ALGO,conf)
        k=ch.pop(0) if len(s)>1 else 0
        conf=s[k]; assert conf is not None; h.append(conf)
        if stop(conf): return h
def is_pair(c,p,q): return d(p,q)==1
def events(h):
    """event = rounds where some robot has >=2 robots within distance 2, or some robot that is not one of a mutually-adjacent isolated pair has a neighbour"""
    act=[]
    for t,c in enumerate(h):
        ps=list(c); a=set()
        for p in ps:
            nb=[q for q in ps if q!=p and d(p,q)<=2]
            if len(nb)>=2: a|={p,*nb}
            elif len(nb)==1:
                q=nb[0]; nbq=[r for r in ps if r!=q and d(q,r)<=2]
                if d(p,q)==2 and not (p in a): a|={p,q}
        act.append(a)
    # static diagonal pairs (distance 2, both lonely, both idle) are not events: drop sets where nobody changes
    ev=[];cur=None
    for t in range(len(h)-1):
        a=act[t]
        changed={p for p in a if h[t+1].get(p)!=h[t][p]}
        if a and changed:
            if cur and cur[-1][0]>=t-2: cur.append((t,a))
            else: cur=[(t,a)]; ev.append(cur)
    return ev
if __name__=='__main__':
    a,b=int(sys.argv[1]),int(sys.argv[2])
    stop=lambda c: bool(shapes.detect_S(list(c.items()),G))
    for combo in itertools.product((0,1),repeat=int(sys.argv[3]) if len(sys.argv)>3 else 2):
        h=run_branches(S(a,b),combo,stop)
        print('combo',combo,'length',len(h)-1)
        for e in events(h):
            pts=set().union(*[x for _,x in e])
            xs=[p[0] for p in pts]; ys=[p[1] for p in pts]
            print('  rounds %d..%d  x[%d,%d] y[%d,%d]'%(e[0][0],e[-1][0],min(xs),max(xs),min(ys),max(ys)))
