import sys, os; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); import sim
sys.path.insert(0,'.')
ALGO = sim.parse(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '5-robots-4-colors.web-algo'))
def S(a,b):
    return {(0,0):'A',(0,8):'D',(0,9):'A',(-1,a):'C',(-1,a+b):'A'}
def pic(conf, box=None):
    xs=[p[0] for p in conf]; ys=[p[1] for p in conf]
    x0,x1,y0,y1 = box or (min(xs)-1,max(xs)+1,min(ys)-1,max(ys)+1)
    return '\n'.join(''.join(conf.get((x,y),'.') for x in range(x0,x1+1)) for y in range(y1,y0-1,-1))
def run(conf, T, ch=0):
    h=[conf]
    for t in range(T):
        s=sim.successors(ALGO,conf)
        k=ch(t,len(s)) if callable(ch) else min(ch,len(s)-1)
        conf=s[k]; assert conf is not None
        h.append(conf)
    return h
if __name__=='__main__':
    a,b=int(sys.argv[1]),int(sys.argv[2]); T=int(sys.argv[3])
    h=run(S(a,b),T)
    prev=None
    for t,c in enumerate(h):
        # who moved / recolored
        if prev is not None:
            moved=[(p,c2) for p,c2 in c.items() if prev.get(p)!=c2]
        print(t, sorted(c.items()))
        prev=c
