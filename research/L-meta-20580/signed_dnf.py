"""Exact candidate dictionary for DNF terms made of signed row and column inputs."""
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix
p=Path(__file__).resolve().parent
r=json.loads((p/'rows.json').read_text())
def calc(rows,tag):
 full=(1<<32)-1
 cols=[sum(((v>>j)&1)<<i for i,v in enumerate(rows)) for j in range(32)]
 edges=[(i,j) for i in range(32) for j in range(32) if rows[i]>>j&1]
 supports={full}
 for c in cols:supports.update(a&c for a in tuple(supports))
 rects={(a,sum(1<<j for j,c in enumerate(cols) if a&c==a)) for a in supports if a}
 rects.update((1<<i,c) for i,c in enumerate(rows))
 rects.update((a,1<<j) for j,a in enumerate(cols))
 rects.update((1<<i,1<<j) for i,j in edges)
 rects=sorted((a,b) for a,b in rects if a and b)
 def cost(mask):return 1 if mask.bit_count()==1 else 32-mask.bit_count()
 weights=np.array([cost(a)+cost(b) for a,b in rects])
 A=csc_matrix(np.array([[(a>>i)&(b>>j)&1 for a,b in rects] for i,j in edges],dtype=float))
 lp=linprog(weights,A_ub=-A,b_ub=-np.ones(len(edges)),bounds=(0,None),method='highs')
 w=-lp.ineqlin.marginals; factor=10**6
 dual=np.maximum(0,np.floor(w*factor+1e-6)).astype(np.int64)
 while np.max(A.T@dual-weights*factor)>0:
  dual=np.maximum(0,dual-1)
 lower=(int(dual.sum())+factor-1)//factor
 sol=milp(weights,integrality=np.ones(len(rects)),bounds=Bounds(0,1),constraints=LinearConstraint(A,1,np.inf),options={'time_limit':180,'mip_rel_gap':0})
 boxes=[rects[i] for i,x in enumerate(sol.x) if x>.5]
 data=dict(rows=rows,weight=list(map(int,dual)),scale=factor,lower=lower,upper=round(sol.fun),rectangles=boxes,dictionary=len(rects))
 (p/('dnf-'+tag+'.json')).write_text(json.dumps(data)+'\n')
 print(tag,'dictionary',len(rects),'LP',lp.fun,'dual lower',lower,'primal',round(sol.fun),'terms',len(boxes),'MILP',sol.message,flush=True)
calc(r,'positive')
calc([x^0xffffffff for x in r],'negative')
