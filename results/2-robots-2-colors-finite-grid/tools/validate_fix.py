"""validate a modified table: for every grid m<=n in a range, find a start that explores it.
Tries cheap standard starts first (deterministic run), full configuration graph only if
needed and small.  Prints grids with no good start and which start kind worked."""
import sys, time, pickle, collections; sys.path.insert(0, r'D:\PNP\robots\factcheck\tools')
import fast2
def run(tab, m, n, init, maxr=10**7):
    # init: ((x,y),c),((x,y),c)
    (a,ca),(b,cb)=init; seen={}; cov=set(); hist=[]
    for t in range(maxr):
        k=(a,ca,b,cb) if a<b else (b,cb,a,ca)
        if k in seen:
            cyc=hist[seen[k]:]; cov=set(p for s in cyc for p in (s[0],s[2]))
            return 'ok' if len(cov)==m*n else 'miss'
        seen[k]=t; hist.append(k)
        mv=[]
        for (p,c,q,cq) in ((a,ca,b,cb),(b,cb,a,ca)):
            view=tuple('W' if not(0<=p[0]+dx<n and 0<=p[1]+dy<m) else (cq if (p[0]+dx,p[1]+dy)==q else '.') for dx,dy in fast2.NB)
            g,nc,_=tab.act(c,view); mv.append(((p[0]+g[0],p[1]+g[1]),nc))
        (a2,ca2),(b2,cb2)=mv
        for x,y in (a2,b2):
            if not(0<=x<n and 0<=y<m): return 'wall'
        if a2==b2: return 'collision'
        if a2==b and b2==a: return 'swap'
        a,ca,b,cb=a2,ca2,b2,cb2
    return 'timeout'
def std_starts(m,n):
    cx,cy=(n-1)//2,(m-1)//2
    yield 'centre', (((cx,cy),'B'),((cx+1,cy),'R'))
    if m>=2: yield 'centre-v', (((cx,cy),'B'),((cx,cy+1),'R'))
def solve(tab,m,n,full_limit=400):
    for name,init in std_starts(m,n):
        if run(tab,m,n,init)=='ok': return name
    if m*n<=full_limit:
        g,_=fast2.good_cycles(tab,m,n)
        if g:
            s=g[0][0]; return 'other:%s'%(str(((s[0]%n,s[0]//n),s[1],(s[2]%n,s[2]//n),s[3])))
    return None
if __name__=='__main__':
    tab=fast2.load_split()
    for e,o in pickle.load(open(r'D:\PNP\robots\factcheck\out\local3_found.pkl','rb'))[int(sys.argv[1])]: tab.e[e]=o
    mlo,mhi,nhi=map(int,sys.argv[2:5])
    kinds=collections.Counter(); bad=[]; t0=time.time()
    for m in range(mlo,mhi+1):
        for n in range(max(m,2),nhi+1):
            r=solve(tab,m,n)
            kinds[r.split(':')[0] if r else None]+=1
            if r is None: bad.append((m,n))
            elif r.startswith('other') and len(sys.argv)>5: print(m,n,r)
        print('m=%d done %.0fs bad'%(m,time.time()-t0),[b for b in bad if b[0]==m],dict(kinds),flush=True)
