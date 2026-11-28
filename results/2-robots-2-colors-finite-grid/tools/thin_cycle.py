"""Thin grids m x n (3 <= m <= 11, n >= 12 symbolic): build the macro graph of departures,
find the eventual cycle from the centre start, track frame orientation, and check coverage.

Nodes: ('L', y)      long frame  D(n, m, y), y concrete
       ('S', k, off) short frame D(m, n, y) with y = off (k=0) or y = n - off (k=1)
The short-frame generic step S(y) -> S(y-1) (2 <= y <= n-3) is taken from the engine run
with y symbolic; a run S(top) -> ... -> S(1) is collapsed into one 'chain' edge.
Coverage rule: every node is covered if every row is crossed in full, where rows 0 and m-1
are walked by the short-frame walkers and inner rows must be crossed by long-frame
departures (in the cycle, or in its 180-degree turned copy when the cycle turns by 180)."""
import sys, collections; sys.path.insert(0, r'D:\PNP\robots\factcheck\tools')
import symeng as S
from lia import E, Ctx, show, add, sub, is_const, const
S.STOP[:]=[]; S.BOUNCE[0]=True
N0=12
ANG={(1,0):0,(0,1):90,(-1,0):180,(0,-1):270}
def classify(W2,H2,y2,m):
    """canonical result -> node; W2,H2,y2 in terms of n (or a, n=2a+p)"""
    if is_const(W2) and const(W2)==m:      # short frame: width m, height n
        if is_const(y2): return ('S',0,const(y2))
        return ('S',1,None)                 # y2 = n - off, resolved by caller
    assert is_const(H2) and const(H2)==m, (W2,H2)
    assert is_const(y2)
    return ('L',const(y2))
def results(m, node, nexpr):
    """engine outcomes of a node for n = nexpr (affine in 'a'); returns set of (node, angle)"""
    if node[0]=='L':
        st=S.departure_state(nexpr,E(m),E(node[1]))
    else:
        y = E(node[2]) if node[1]==0 else sub(nexpr,E(node[2]))
        st=S.departure_state(E(m),nexpr,y)
    ctx=Ctx(cons=[add(nexpr,E(-N0))],orig={})
    out=set()
    for c,s,o,info in S.explore(ctx,st,max_steps=120):
        if o!='depart': return {('FAIL',o,str(c.trail))}
        W2,H2,y2=S.canon_depart(s,info)
        nd=classify(W2,H2,y2,m)
        if nd==('S',1,None):
            off=sub(nexpr,y2); assert is_const(off), show(y2); nd=('S',1,const(off))
        out.add((nd,ANG[info[1]]))
    return out
def chain_ok(m):
    """engine check of the short-frame generic step for symbolic y: S(y)->S(y-1), angle 180,
    for 2<=y<=n-3 ; returns True if every branch agrees"""
    ctx=Ctx(cons=[E({'n':1,1:-N0}),E({'y':1,1:-2}),E({'n':1,'y':-1,1:-3})],orig={'n':E('n'),'y':E('y')})
    for c,s,o,info in S.explore(ctx,S.departure_state(E(m),E('n'),E('y')),max_steps=80):
        if o!='depart': return False
        W2,H2,y2=S.canon_depart(s,info)
        if not (is_const(W2) and const(W2)==m and show(sub(c.orig['y'],y2))=='1' and info[1]==(-1,0)): return False
    return True
def analyse(m, p):
    n=E({'a':2,1:p})                       # n = 2a+p, a >= 6
    # centre start
    cx=E({'a':1,1:p-1}); cy=E((m-1)//2)
    st={'W':n,'H':E(m),'p':[(cx,cy),(add(cx,E(1)),cy)],'c':['B','R'],'t':0,'log':[]}
    ctx=Ctx(cons=[add(n,E(-N0))],orig={})
    first=set()
    for c,s,o,info in S.explore(ctx,st,max_steps=120):
        assert o=='depart', (o,info)
        W2,H2,y2=S.canon_depart(s,info); nd=classify(W2,H2,y2,m)
        if nd==('S',1,None): nd=('S',1,const(sub(n,y2)))
        first.add(nd)
    assert len(first)==1, first
    node=first.pop()
    # walk the macro graph
    path=[]; seen={}
    angle=0
    while node not in seen:
        seen[node]=len(path)
        if node[0]=='S' and not (node[1]==0 and node[2]<=1) and not (node[1]==1 and node[2]==1):
            # chain: y = top down to 1, each step turns by 180
            top = ('n-%d'%node[2]) if node[1]==1 else str(node[2])
            # number of generic steps from y=top to y=1 is top-1; parity in terms of n=2a+p
            steps = (2*0+p - node[2] - 1) % 2 if node[1]==1 else (node[2]-1) % 2
            # special entry points y=n-1, n-2 are separate engine nodes (not generic)
            if node[1]==1 and node[2] in (1,2):
                res=results(m,node,n); assert len(res)==1, (node,res); nxt,ang=res.pop()
                path.append((node,ang,'step')); node=nxt; continue
            path.append((node,(180*steps)%360,'chain to S(1)')); node=('S',0,1); continue
        res=results(m,node,n)
        assert len(res)==1, (node,res)
        nxt,ang=res.pop()
        path.append((node,ang,'step')); node=nxt
    cyc=path[seen[node]:]
    turn=sum(a for _,a,_ in cyc)%360
    # rows crossed by long-frame departures, in the frame of the first cycle node
    i0=next(i for i,(nd,_,_) in enumerate(cyc) if nd[0]=='L')
    cyc=cyc[i0:]+cyc[:i0]           # rotate the cycle so that it starts at a long-frame node
    th=0; rows=set()
    for nd,a,_ in cyc:
        if nd[0]=='L':
            assert th in (0,180), th
            rows.add(nd[1] if th==0 else m-1-nd[1])
        th=(th+a)%360
    if turn==180: rows |= {m-1-r for r in rows}
    assert turn in (0,180), turn
    inner=set(range(1,m-1))
    return cyc, turn, rows, inner<=rows
if __name__=='__main__':
    for m in range(3,12):
        ok=chain_ok(m)
        for p in (0,1):
            cyc,turn,rows,cov=analyse(m,p)
            print('m=%d n=2a+%d chain-lemma %s | cycle: %s | turn %d | long-frame rows %s | inner rows covered: %s'%(
                m,p,ok,' -> '.join('%s%s'%(nd[0],nd[1:] ) for nd,_,_ in cyc),turn,sorted(rows),cov),flush=True)
