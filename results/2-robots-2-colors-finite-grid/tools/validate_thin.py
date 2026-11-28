import sys, time, pickle; sys.path.insert(0, r'D:\PNP\robots\factcheck\tools')
import fast2
from validate_fix import run
tab=fast2.load_split()
for e,o in pickle.load(open(r'D:\PNP\robots\factcheck\out\local3_found.pkl','rb'))[int(sys.argv[1])]: tab.e[e]=o
N=int(sys.argv[2]); t0=time.time()
def start(m,n):
    if m==2: return (((0,0),'B'),((1,1),'R'))
    cx,cy=(n-1)//2,(m-1)//2; return (((cx,cy),'B'),((cx+1,cy),'R'))
for m in (list(map(int,sys.argv[3].split(","))) if len(sys.argv)>3 else range(2,10)):
    bad=[]
    for n in range(max(m,2), N+1):
        r=run(tab,m,n,start(m,n))
        if r!='ok':
            cx,cy=(n-1)//2,(m-1)//2
            if run(tab,m,n,(((cx,cy),'B'),((cx,cy+1),'R')))!='ok': bad.append((n,r))
    print('m=%d n..%d bad'%(m,N),bad[:20],'%.0fs'%(time.time()-t0),flush=True)
