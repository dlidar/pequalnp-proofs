import json,subprocess
from itertools import combinations,product
from pathlib import Path
rs=json.loads(Path('minor-cache.json').read_text())
core=18446744060824321760
for g in rs:
 if g['restriction'] or g.get('cache'):continue
 a,b,sa,sb=[g[k] for k in ['a','b','sa','sb']]
 for x,y in combinations(sorted(set(range(6))-{a,b}),2):
  keep=[i for i in range(6) if i not in (x,y)]
  for v,u in product(range(2),repeat=2):
   if not any((core>>r^core>>(r^(1<<y)))&1 for r in range(64) if (r>>x&1)==v):continue
   t=h=0
   for r in range(32):
    bits=dict(zip(keep,[r>>j&1 for j in range(4)]))
    bits[x]=v;bits[y]=u
    idx=sum(z<<j for j,z in bits.items())
    t|=(core>>idx&1)<<r
    h|=((bits[a]^sa)&(bits[b]^sb))<<r
   if subprocess.check_output(['./cached-four',str(t),str(h),'6'],text=True).strip()=='excluded':
    g['two']=[x,y,v,u,t,h];break
  if 'two' in g:break
print('excluded',sum(bool(g['restriction'] or g.get('cache') or g.get('two')) for g in rs),'of',len(rs))
Path('minor-two.json').write_text(json.dumps(rs,indent=2)+'\n')
