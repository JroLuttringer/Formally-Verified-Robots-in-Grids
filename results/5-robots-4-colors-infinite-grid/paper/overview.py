import sys, os; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import sim
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
import numpy as np
algo=sim.parse(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),'5-robots-4-colors.web-algo'))
T=int(sys.argv[1]) if len(sys.argv)>1 else 60000
conf=dict(algo.init); first={p:0 for p in conf}
for t in range(1,T+1):
    s=sim.successors(algo,conf); conf=s[0]
    for p in conf:
        if p not in first: first[p]=t
xs=[p[0] for p in first]; ys=[p[1] for p in first]
x0,y0=min(xs),min(ys); W=max(xs)-x0+1; H=max(ys)-y0+1
img=np.full((H,W),np.nan)
for (x,y),t in first.items(): img[y-y0,x-x0]=t
fig,ax=plt.subplots(figsize=(4.2,4.2*H/W))
m=ax.imshow(img,origin='lower',cmap='viridis',interpolation='nearest')
for p,c in conf.items(): ax.plot(p[0]-x0,p[1]-y0,'o',ms=3,color={'A':'#e74c3c','B':'#3498db','C':'#2ecc71','D':'#f1c40f'}[c],mec='k',mew=0.4)
ax.set_xticks([]); ax.set_yticks([])
cb=fig.colorbar(m,ax=ax,fraction=0.046,pad=0.03); cb.set_label('round of first visit',fontsize=8); cb.ax.tick_params(labelsize=7)
fig.tight_layout(); fig.savefig(os.path.join(os.path.dirname(os.path.abspath(__file__)),'overview.svg'))
print('visited',len(first),'box',W,H)
