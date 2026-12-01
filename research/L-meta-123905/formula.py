"""Minimum formula tree on the 25 one-each rows. Enumerate the smaller root operand."""
from functools import lru_cache
import json
ALL=(1<<25)-1
goal=16133349
raw=[sum(1<<i for i in range(25) if j in (i//5,5+i%5)) for j in range(10)]
cost=[raw];tree=dict(zip(raw,range(10)))
def prepare(k):
 while len(cost)<=k:
  n=len(cost);new=[]
  def add(z,rep):
   if z not in tree: tree[z]=rep;new.append(z)
  for a in cost[n-1]:add(ALL^a,('not',tree[a]))
  for i in range((n-1)//2+1):
   for a in cost[i]:
    for b in cost[n-i-1]:
     add(a|b,('or',tree[a],tree[b]));add(a&b,('and',tree[a],tree[b]))
  cost.append(new)
@lru_cache(maxsize=300000)
def cover(p,n,k):
 for a in raw:
  if not (p&~a or n&a): return tree[a]
 if k==0:return None
 for s in range((k-1)//2+1):
  for a in cost[s]:
   if a&n==0 and a&p:
    b=cover(p&~a,n,k-s-1)
    if b is not None:return ('or',tree[a],b)
   if p&~a==0 and n&~a:
    b=cover(p,n&a,k-s-1)
    if b is not None:return ('and',tree[a],b)
 b=cover(n,p,k-1)
 if b is not None:return ('not',b)
def compile_gates(e,gs):
 if isinstance(e,int):return e
 ij=[compile_gates(x,gs) for x in e[1:]];gs.append([e[0],ij]);return 9+len(gs)
for k in range(7,18):
 prepare((k-1)//2); r=cover(goal,ALL^goal,k)
 print(k,r,flush=True)
 if r is not None:
  gs=[];o=compile_gates(r,gs);assert len(gs)==k
  open('formula-witness.json','w').write(json.dumps([gs,o]));break
