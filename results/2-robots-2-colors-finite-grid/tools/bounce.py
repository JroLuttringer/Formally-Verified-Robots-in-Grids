"""Bounce lemma: from the bounce start S0 (A: red at (W-1,1) heading N, B: blue at the SE
corner heading W) the walkers move independently until they first become adjacent.
Prediction: if gcd(H-1,W-1)=1 the first contact is state I at round tau_I (the CRT solution
of tau=0 mod 2(W-1), tau=-2 mod 2(H-1)); otherwise state IV at round lcm(2(H-1),2(W-1))-1.
  state I : A blue at (W-1,1), B red at (W-1,0)
  state IV: A blue at (W-1,0), B red at (W-2,0)
Part 1 checks the prediction numerically; part 2 runs the symbolic engine from I and IV."""
import sys, math; sys.path.insert(0, r'D:\PNP\robots\factcheck\tools')
import symeng as S, fast2
from lia import E, Ctx, show
def first_contact(W,H):
    a,ca,b,cb=(W-1,1),'R',(W-1,0),'B'; t=0
    while True:
        mv=[]
        for (p,c,q,cq) in ((a,ca,b,cb),(b,cb,a,ca)):
            view=tuple('W' if not(0<=p[0]+dx<W and 0<=p[1]+dy<H) else (cq if (p[0]+dx,p[1]+dy)==q else '.') for dx,dy in fast2.NB)
            g,nc,_=S.TAB.act(c,view); mv.append((g,nc))
        (g1,n1),(g2,n2)=mv
        a2=(a[0]+g1[0],a[1]+g1[1]); b2=(b[0]+g2[0],b[1]+g2[1])
        assert a2!=b2, 'collision'
        a,b,ca,cb=a2,b2,n1,n2; t+=1
        if abs(a[0]-b[0])+abs(a[1]-b[1])==1: return t,(a,ca),(b,cb)
def predict(W,H):
    PA,PB=2*(H-1),2*(W-1); L=PA*PB//math.gcd(PA,PB)
    if math.gcd(H-1,W-1)==1:
        tau=next(t for t in range(0,L,PB) if (t+2)%PA==0 and t>0)
        return tau,((W-1,1),'B'),((W-1,0),'R')
    return L-1,((W-1,0),'B'),((W-2,0),'R')
if __name__=='__main__':
    bad=0;n=0
    for W in range(4,61):
        for H in range(4,61):
            n+=1
            if first_contact(W,H)!=predict(W,H): bad+=1; print('MISMATCH',W,H,first_contact(W,H),predict(W,H))
    print('part 1: checked',n,'grids, mismatches',bad)
    N0=int(sys.argv[1]) if len(sys.argv)>1 else 12
    for name,st in (('I',{'W':E('W'),'H':E('H'),'p':[(E({'W':1,1:-1}),E(1)),(E({'W':1,1:-1}),E(0))],'c':['B','R'],'t':0,'log':[]}),
                    ('IV',{'W':E('W'),'H':E('H'),'p':[(E({'W':1,1:-1}),E(0)),(E({'W':1,1:-2}),E(0))],'c':['B','R'],'t':0,'log':[]})):
        ctx=Ctx(cons=[E({'H':1,1:-N0}),E({'W':1,1:-N0})],orig={'H':E('H'),'W':E('W')})
        for c,s,o,info in S.explore(ctx,st,max_steps=80):
            print('part 2: state',name,c.trail,o,[show(x) for x in S.canon_depart(s,info)] if o=='depart' else info,'steps',s['t'])
