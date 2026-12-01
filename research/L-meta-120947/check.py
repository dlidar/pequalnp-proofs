from pathlib import Path
import json,re
edges=[(0,3),(0,4),(3,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(0,7),(1,7),(2,7),(4,7),(5,7)]
def graph(es,r): return any(r>>i & r>>j & 1 for i,j in es)
def table(n,es,name):
 ps=[1<<i|1<<j for i,j in es]
 ns=[r for r in range(1<<n) if not graph(es,r) and all(graph(es,r|1<<j) for j in range(n) if not r>>j&1)]
 ws=[sum((r>>j&1)<<i for i,r in enumerate(ps+ns)) for j in range(n)]
 Path(name).write_text(' '.join(map(str,[len(ps),len(ns),n,*ws])))
vs=[0,1,3,4,5,6,7]
es=[(vs.index(i),vs.index(j)) for i,j in edges if i in vs and j in vs]
for r in range(256):
 row=sum(((bool(r&6) if i==1 else (r>>i&1))<<k) for k,i in enumerate(vs))
 assert graph(edges,r)==graph(es,row)
table(7,es,'case7')
table(8,edges,'case8')
data=Path('L_meta_120946.lean').read_text().split('def onWit : List Gate := ')[1].splitlines()[0]
gates=[(op,int(a),int(b)) for op,a,b in re.findall(r'⟨\.(and|or), \[(\d+), (\d+)\]⟩',data)]
assert len(gates)==14
for r in range(256):
 w=[bool(r>>j&1) for j in range(8)]
 for op,a,b in gates:w.append(w[a] and w[b] if op=='and' else w[a] or w[b])
 assert w[-1]==graph(edges,r)
print('14 gates checked on all 256 rows')
