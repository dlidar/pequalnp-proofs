from pathlib import Path
from functools import lru_cache
from itertools import combinations,product
import json,subprocess
F=(1<<64)-1
core=18446744060824321760
raw=tuple(sum((r>>i&1)<<r for r in range(64)) for i in range(6))
def norm(w,f):return min(w,w^f)
def gate(u,v,s,t):return (u^(F if s else 0))&(v^(F if t else 0))
@lru_cache(None)
def fold(w,i,value):
 rs=[r for r in range(64) if (r>>i&1)==value]
 return sum(((w>>r)&1)<<j for j,r in enumerate(rs))
@lru_cache(None)
def exclude(t,k,signals):
 return subprocess.check_output(['./minor-signals',*map(str,[t,k,*signals])],text=True).strip()=='excluded'
d=json.loads(Path('minor-two.json').read_text())
remaining=[g for g in d if not (g['restriction'] or g.get('cache') or g.get('two'))]
results=[]
for g in remaining:
 a,b,sa,sb=[g[k] for k in ['a','b','sa','sb']]
 first=gate(raw[a],raw[b],sa,sb)
 wires=(*raw,first)
 records=[]
 for i,j in combinations(range(7),2):
  for s,t in product(range(2),repeat=2):
   second=gate(wires[i],wires[j],s,t)
   if norm(second,F) in {0,*map(lambda w:norm(w,F),wires)}:continue
   proof=None
   for x,v in product(range(6),range(2)):
    goal=fold(core,x,v)
    words=[fold(w,x,v) for w in (*wires,second)]
    # A live prefix output with constant restricted value forces a suffix
    # gate to disappear if no later prefix gate reads that output.
    spend=(x not in {a,b,i,j} or words[-1] in (0,0xffffffff)
           or (6 not in (i,j) and words[-2] in (0,0xffffffff)))
    budget=7-int(spend)
    signals=tuple(sorted({norm(w,0xffffffff) for w in words}-{0}))
    if exclude(goal,budget,signals):
     proof=[x,v,budget,goal,list(signals)]
     break
   records.append(dict(i=i,j=j,s=s,t=t,proof=proof))
  Path('second-count').write_text(str((a,b,sa,sb,i,j,len(records))))
 print(a,b,sa,sb,'excluded',sum(p['proof'] is not None for p in records),'of',len(records),flush=True)
 results.append(dict(first=[a,b,sa,sb],seconds=records))
 Path('second-minors.json').write_text(json.dumps(results,indent=2)+'\n')
