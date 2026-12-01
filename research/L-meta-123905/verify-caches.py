"""Check all reported decoder witnesses directly on each promise input."""
import itertools,json,collections
from pathlib import Path
pairs=set();counts=collections.Counter();descriptions=collections.Counter()
raw=[sum(1<<b for b in range(25) if i in (b//5,b%5+5)) for i in range(10)]
for line in Path('one-cache-results.txt').read_text().splitlines():
 i,j,op,k,out,*parts=line.split();i,j,k,out=map(int,(i,j,k,out))
 assert (i,j,op) not in pairs;pairs.add((i,j,op))
 gs=[['and' if op=='a' else 'or',[i,j]]]
 for s in range(0,len(parts),3):
  ac,a,b=parts[s:s+3];assert ac in ('a','o')
  gs.append(['and' if ac=='a' else 'or',[int(a),int(b)]])
 assert len(gs)==k+1
 for cell in range(25):
  v=[j in (cell//5,cell%5+5) for j in range(10)]
  for action,(a,b) in gs:
   assert 0<=a<len(v) and 0<=b<len(v)
   v.append((v[a] and v[b]) if action=='and' else (v[a] or v[b]))
  assert v[out]==bool((16133349>>cell)&1)
 if k==13 and not Path('cache-example.json').exists():Path('cache-example.json').write_text(json.dumps([gs,out]))
 counts[k]+=1;descriptions[k,op,(i<5)==(j<5)]+=1
expected={(i,j,op) for i,j in itertools.combinations(range(10),2) for op in ('a','o') if (raw[i]&raw[j] if op=='a' else raw[i]|raw[j]) not in [0,(1<<25)-1,*raw]}
assert pairs==expected and counts=={13:21,14:49}
print('Validated 70 witnesses on all 25 cells:',sorted(descriptions.items()))
