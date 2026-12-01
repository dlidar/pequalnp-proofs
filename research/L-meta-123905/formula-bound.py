"""Construct and independently check a signed partition lower bound on monotone formulas."""
from itertools import combinations
from fractions import Fraction
from math import lcm
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
M=16133349;P=[i for i in range(25) if M>>i&1];N=[i for i in range(25) if not M>>i&1]
def lit(v,j):return j in (v//5,5+v%5)
rects=[([i for i,p in enumerate(P) if lit(p,s)],[j for j,n in enumerate(N) if not lit(n,s)]) for s in range(10)]
def separation(w):
 for ps,ns in rects:
  for bits in range(1,1<<len(ps)):
   rr=[p for k,p in enumerate(ps) if bits>>k&1]
   cc=[n for n in ns if sum(w[p,n] for p in rr)>0]
   if cc:yield sum(w[p,n] for p in rr for n in cc),rr,cc
rows=[];seen=set()
for _ in range(500):
 kw=linprog(-np.ones(len(P)*len(N)),A_ub=np.array(rows) if rows else None,b_ub=np.ones(len(rows)) if rows else None,bounds=(-5,1),method='highs')
 assert kw.success
 w=kw.x.reshape(len(P),len(N))
 viol=sorted(separation(w),reverse=True)
 if viol[0][0]<1+1e-7:break
 for v,r,c in viol:
  if v<=1+1e-7:break
  key=(tuple(r),tuple(c))
  if key in seen:continue
  seen.add(key);a=np.zeros_like(w)
  for i in r:a[i,c]=1
  rows.append(a.ravel())
else:raise ValueError('iteration limit')
f=[Fraction(float(x)).limit_denominator(10000) for x in w.ravel()];den=lcm(*(x.denominator for x in f));W=np.array([int(den*x) for x in f],dtype=object).reshape(w.shape)
cap=max(v for v,_,_ in separation(W));tot=sum(W.ravel())
assert cap>0
Path('monotone-weights.json').write_text(json.dumps(dict(positive=P,negative=N,weights=W.tolist(),maximum=cap,total=tot)))
print('total',tot,'max',cap,'leaf lower',(tot+cap-1)//cap,'constraints',len(rows),flush=True)
