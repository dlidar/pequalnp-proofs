from itertools import product,combinations
from functools import lru_cache
import json,subprocess
from pathlib import Path
F=(1<<64)-1
goal=18446744060824321760
raw=tuple(sum((r>>i&1)<<r for r in range(64)) for i in range(6))
def norm(w,f):return min(w,f^w)
def gate(ws,g):
 i,j,s,t=g
 return (ws[i]^(F if s else 0)) & (ws[j]^(F if t else 0))
@lru_cache(None)
def fold(w,x,v):
 return sum(((w>>r)&1)<<k for k,r in enumerate(r for r in range(64) if (r>>x&1)==v))
@lru_cache(None)
def no(t,k,ws):return subprocess.check_output(['./minor-signals',*map(str,[t,k,*ws])],text=True).strip()=='excluded'
def obstruction(ws,gates):
 depth=len(gates)
 used=set(j for i,j0,_,_ in gates for j in (i,j0))
 for x,v in product(range(6),range(2)):
  signals=[fold(w,x,v) for w in ws]
  spend=x not in used or any(i not in used and signals[i] in (0,0xffffffff) for i in range(6,6+depth))
  budget=9-depth-int(spend);t=fold(goal,x,v)
  distinct=tuple(sorted({norm(w,0xffffffff) for w in signals}-{0}))
  if no(t,budget,distinct):return (x,v,budget,t,distinct)
 return None
def extensions(prefix):
 ws=list(raw)
 for g in prefix:ws.append(gate(ws,g))
 current={norm(w,F) for w in ws}|{0}
 for i,j in combinations(range(len(ws)),2):
  for s,t in product(range(2),repeat=2):
   g=[i,j,s,t];z=gate(ws,g)
   if norm(z,F) in current:continue
   assert norm(z,F)!=norm(goal,F)
   yield g,obstruction([*ws,z],[*prefix,g])
spec=json.loads(Path('second-minors.json').read_text())
prefixes=[[a['first'],[g['i'],g['j'],g['s'],g['t']]] for a in spec for g in a['seconds'] if not g['proof']]
import sys
start=int(sys.argv[1]) if len(sys.argv)>1 else 3
if start>3:
 prefixes=[row[0] for line in Path(f"depth{start-1}.jsonl").read_text().splitlines() if (row:=json.loads(line))[1] is None]
for depth in range(start,10):
 left=[];count=0
 with open(f'depth{depth}.jsonl','w') as out:
  for prefix in prefixes:
   for g,proof in extensions(prefix):
    count+=1
    if proof is None:left.append([*prefix,g])
    out.write(json.dumps([[*prefix,g],proof],separators=(',',':'))+'\n')
 print('depth',depth,'ruled out',count-len(left),'of',count,'remaining',len(left),flush=True)
 prefixes=left
 if not left or len(left)>300:break
