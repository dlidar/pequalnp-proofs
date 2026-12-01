"""Reconstruct the restrictions and validate every finite search leaf independently."""
import itertools,json,subprocess
from pathlib import Path
from functools import lru_cache
edges=[tuple(map(int,l.split())) for l in Path('core-edges').read_text().splitlines()]
graph=lambda r:any((r>>i)&(r>>j)&1 for i,j in edges)
assert all(any(graph(r)!=graph(r^(1<<j)) for r in range(64)) for j in range(6))
def pack(bits):return sum(int(b)<<i for i,b in enumerate(bits))
def wires(prog,r):
 z=[bool(r>>j&1) for j in range(6)]
 for a,b,sa,sb in prog:z.append((z[a]^bool(sa)) and (z[b]^bool(sb)))
 return z
def truth(prog):
 rows=[wires(prog,r) for r in range(64)]
 return [pack(col) for col in zip(*rows)]
@lru_cache(None)
def check(n,k,t,cs):
 result=subprocess.check_output(['./minor-independent',*map(str,[n,k,t,*cs])],text=True).strip()
 assert result=='excluded',(n,k,t,cs)
def projected(prog,ids):
 rows=[wires(prog,r) for r in ids]
 return pack(graph(r) for r in ids),[pack(col) for col in zip(*rows)]
def pin(prog,x,v,k,t,cs):
 target,words=projected(prog,[r for r in range(64) if (r>>x&1)==v])
 assert target==t
 used={idx for op in prog for idx in op[:2]}
 saves=(x not in used or any(i not in used and w in (0,2**32-1) for i,w in enumerate(words) if i>=6))
 assert len(prog)+k+int(saves)==9
 check(5,k,t,tuple(sorted(set(min(w,(2**32-1)^w) for w in words[6:])-{0})))
def legal(prefix,op):
 z=truth(prefix+[op]);f=2**64-1
 return z[-1] not in (0,f) and all(z[-1] not in (x,x^f) for x in z[:-1])
def signops(n):
 return [(i,j,s,t) for i,j in itertools.combinations(range(n),2) for s,t in itertools.product(range(2),repeat=2)]
def remaining(base,rows):
 result=[]
 for p in base:
  expected={tuple(g) for g in signops(6+len(p)) if legal(list(p),list(g))}
  assert expected=={tuple(last) for last,_ in rows[tuple(tuple(g) for g in p)]}
  for last,cert in rows[tuple(tuple(g) for g in p)]:
   seq=p+[list(last)]
   assert truth(seq)[-1] not in (pack(graph(r) for r in range(64)),pack(not graph(r) for r in range(64)))
   if cert is None:result.append(seq)
   else:pin(seq,*cert)
 return result
def read(path):return json.loads(Path(path).read_text())
records=read('minor-two.json')
assert [(g['a'],g['b'],g['sa'],g['sb']) for g in records]==signops(6)
left=[]
for g in records:
 op=[g[k] for k in ['a','b','sa','sb']];k=g['restriction']
 if k:
  x,y=k['x'],k['y'];assert {x,y}==set(op[:2])
  def bit(r):
   w=(r>>y)&1
   return {'false':0,'true':1,'equal':w,'opposite':1-w}[k['op']]
  keep=[i for i in range(6) if i!=x]; ids=[]
  for row in range(32):
   r=sum((row>>j&1)<<i for j,i in enumerate(keep));ids.append(r|(bit(r)<<x))
  t,w=projected([op],ids);assert t==k['cofactor'] and t not in (0,2**32-1)
  assert w[-1] in (0,2**32-1) or w[-1] in w[:6] or (w[-1]^(2**32-1)) in w[:6]
  b=7 if w[-1] in (0,2**32-1) else 8
  assert b==k['budget'];check(5,b,t,())
 elif (k:=g.get('cache')):
  pin([op],k['x'],k['v'],k['budget'],k['target'],[k['gate']])
 else:
  assert not g.get('two');left.append([op])
print('initial',len(left),'surviving out of 60',flush=True)
sec=read('second-minors.json');rows={}
for group in sec:
 rows[(tuple(group['first']),)]=[([r[k] for k in ('i','j','s','t')],r['proof']) for r in group['seconds']]
left=remaining(left,rows);print(2,len(left),flush=True)
for depth in range(3,10):
 if not left:break
 rows={}
 for line in Path(f'depth{depth}.jsonl').read_text().splitlines():
  path,cert=json.loads(line)
  rows.setdefault(tuple(tuple(g) for g in path[:-1]),[]).append((path[-1],cert))
 left=remaining(left,rows);print(depth,len(left),'unique leaf checks',check.cache_info().misses,flush=True)
assert not left
print('all signed prefixes excluded',flush=True)
