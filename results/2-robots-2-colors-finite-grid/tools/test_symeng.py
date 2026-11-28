"""Compare the symbolic engine (on concrete numbers) with a plain round-by-round run."""
import sys, random; sys.path.insert(0, r'D:\PNP\robots\factcheck\tools')
import symeng as S, fast2
from lia import E, Ctx, const
def concrete_next(W,H,pos,col,maxr=200000):
    a,b=pos; ca,cb=col; t=0
    while t<maxr:
        mv=[];views=[]
        for (p,c,q,cq) in ((a,ca,b,cb),(b,cb,a,ca)):
            view=tuple('W' if not(0<=p[0]+dx<W and 0<=p[1]+dy<H) else (cq if (p[0]+dx,p[1]+dy)==q else '.') for dx,dy in fast2.NB)
            g,nc,_=S.TAB.act(c,view); mv.append((g,nc)); views.append(view)
        (g1,n1),(g2,n2)=mv
        if t>0 and g1==g2 and g1!=(0,0):
            k=fast2.NB.index(g1); back=fast2.NB.index((-g1[0],-g1[1]))
            for r,(cr,cf) in ((0,(ca,cb)),(1,(cb,ca))):
                if cr=='R' and cf=='B' and views[r][k]=='B' and views[r][back]=='W':
                    return ('depart',t,(a,b)[r],g1)
        a2=(a[0]+g1[0],a[1]+g1[1]); b2=(b[0]+g2[0],b[1]+g2[1])
        if a2==b2: return ('bad','collision')
        if a2==b and b2==a and a2!=a: return ('bad','swap')
        if g1==(0,0) and g2==(0,0) and n1==ca and n2==cb: return ('bad','stuck')
        a,b,ca,cb=a2,b2,n1,n2; t+=1
    return ('long',)
random.seed(3); bad=0; n=0
for _ in range(300):
    W=random.randint(2,30); H=random.randint(2,30); y=random.randint(0,H-1)
    st=S.departure_state(E(W),E(H),E(y))
    res=S.explore(Ctx(),st,max_steps=100000)
    assert len(res)==1
    c,s,o,info=res[0]
    cn=concrete_next(W,H,((0,y),(1,y)),('R','B'))
    if o=='depart':
        r,g,_=info; X,Y=s['p'][r]
        mine=('depart',(const(X),const(Y)),g)
        theirs=('depart',cn[2],cn[3]) if cn[0]=='depart' else cn
    else:
        mine=(o,info); theirs=cn
    n+=1
    if mine!=theirs: bad+=1; print('DIFF',W,H,y,mine,theirs)
print('compared',n,'diffs',bad)
