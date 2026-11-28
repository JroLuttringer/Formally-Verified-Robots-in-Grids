import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trace import *
def clusters(c, D=1):
    ps=list(c); par={p:p for p in ps}
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for i,p in enumerate(ps):
        for q in ps[i+1:]:
            if abs(p[0]-q[0])+abs(p[1]-q[1])<=D: par[f(p)]=f(q)
    g={}
    for p in ps: g.setdefault(f(p),[]).append(p)
    return list(g.values())
def near(c, R=3):
    cl=clusters(c); out=set()
    for A in cl:
        if len(A)>=3: out|=set(A)
    for i,A in enumerate(cl):
        for B in cl[i+1:]:
            if min(abs(p[0]-q[0])+abs(p[1]-q[1]) for p in A for q in B)<=R: out|=set(A)|set(B)
    return out
if __name__=='__main__':
    a,b,T=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); ch=int(sys.argv[4]) if len(sys.argv)>4 else 0
    h=run(S(a,b),T,ch)
    blocks=[]; cur=None
    for t,c in enumerate(h):
        n=near(c)
        if n:
            if cur and cur[-1][0]==t-1: cur.append((t,n))
            else: cur=[(t,n)]; blocks.append(cur)
    for bl in blocks:
        pts=set().union(*[n for _,n in bl])
        xs=[p[0] for p in pts]; ys=[p[1] for p in pts]
        box=(min(xs)-1,max(xs)+1,min(ys)-1,max(ys)+1)
        print('== rounds %d..%d  x %d..%d  y %d..%d'%(bl[0][0],bl[-1][0],*box))
        rows=[pic(h[t],box).split('\n') for t,_ in bl]
        for i in range(0,len(rows),12):
            chunk=rows[i:i+12]
            print('  '.join('%-*d'%(box[1]-box[0]+1,bl[i+j][0]) for j in range(len(chunk))))
            for r in range(len(chunk[0])): print('  '.join(x[r] for x in chunk))
            print()
