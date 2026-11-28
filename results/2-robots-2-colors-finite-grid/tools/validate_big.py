import sys, time, pickle; sys.path.insert(0, r'D:\PNP\robots\factcheck\tools')
import fast2
from validate_fix import run
tab=fast2.load_split()
for e,o in pickle.load(open(r'D:\PNP\robots\factcheck\out\local3_found.pkl','rb'))[int(sys.argv[1])]: tab.e[e]=o
lo,hi=int(sys.argv[2]),int(sys.argv[3]); bad=[]; t0=time.time(); cnt=0
for m in range(lo,hi+1):
    for n in range(m,hi+1):
        cx,cy=(n-1)//2,(m-1)//2; cnt+=1
        r=run(tab,m,n,(((cx,cy),'B'),((cx+1,cy),'R')))
        if r!='ok':
            r2=run(tab,m,n,(((cx,cy),'B'),((cx,cy+1),'R')))
            if r2!='ok': bad.append((m,n,r,r2))
    if m%10==0: print('m=%d %.0fs bad'%(m,time.time()-t0),bad[-5:],flush=True)
print('grids',cnt,'bad',len(bad),bad[:20])
