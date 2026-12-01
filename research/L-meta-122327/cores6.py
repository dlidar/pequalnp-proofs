from cases import edges
from pathlib import Path
from itertools import combinations,permutations
import subprocess
seen=set()
for c in combinations(range(8),6):
 if any(not any(tuple(sorted([i,j])) in edges for j in c) for i in range(8) if i not in c):continue
 e=[(i,j) for i,j in combinations(range(6),2) if (c[i],c[j]) in edges]
 if set(x for t in e for x in t)!=set(range(6)):continue
 key=min(tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in e)) for p in permutations(range(6)))
 if key in seen:continue
 seen.add(key)
 goal=sum(1<<r for r in range(64) if any((r>>i)&(r>>j)&1 for i,j in e))
 msg=subprocess.check_output(['./core6',str(goal),'9'],text=True)
 print(c,msg.strip(),flush=True)
 if msg.startswith('excluded'):
  Path('strong-core6').write_text(str(c));break
