"""Evaluate both independently obtained circuits on every cell of the promise."""
import json
from pathlib import Path
d=Path(__file__).resolve().parent
table=16133349
def validate(gs,o):
 assert len(gs)==11 and 0<=o<10+len(gs)
 for row in range(25):
  w=[j in (row//5,5+row%5) for j in range(10)]
  for op,ij in gs:
   assert op in ('and','or','not') and len(ij)==(1 if op=='not' else 2) and all(0<=i<len(w) for i in ij)
   v=[w[i] for i in ij]
   w.append(not v[0] if op=='not' else all(v) if op=='and' else any(v))
  assert w[o]==bool(table>>row&1)
a,o=json.loads((d/'formula-witness.json').read_text())
validate(a,o)
gs=[]
for line in (d/'solve.log').read_text().split('found 11 nodes ')[1].splitlines()[1:]:
 op,a,b=map(int,line.split());gs.append([['and','or','not'][op],[a] if op==2 else [a,b]])
validate(gs,20)
(d/'shared-witness.json').write_text(json.dumps([gs,20])+'\n')
print('two 11-gate witnesses on 25 promised inputs')
