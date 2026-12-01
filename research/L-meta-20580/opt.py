"""Search exact covers and synthesize shared Boolean gates. Validate all 1,024 rows at each improvement."""
import collections, fcntl, itertools, json, os, random, time
from pathlib import Path
p=Path(__file__).resolve().parent
rng=random.Random(20580); ALL=(1<<32)-1
rows=json.loads((p/'rows.json').read_text())
cols=[sum((r>>j&1)<<i for i,r in enumerate(rows)) for j in range(32)]
raw=[sum(1<<(32*i+j) for j in range(32)) for i in range(32)]+[sum(1<<(32*i+j) for i in range(32)) for j in range(32)]
target=sum(row<<(32*i) for i,row in enumerate(rows))
def bits(a):
 while a:
  b=a&-a;yield b.bit_length()-1;a-=b
def trim(rects):
 cnt=[[0]*32 for _ in rows]
 for a,b in rects:
  for i in bits(a):
   for j in bits(b):cnt[i][j]+=1
 options=[(idx,side,bit) for idx,t in enumerate(rects) for side in range(2) for bit in bits(t[side])]
 rng.shuffle(options)
 for idx,side,u in options:
  if not(rects[idx][side]>>u&1):continue
  opp=list(bits(rects[idx][1-side]))
  cells=[(v,u) if side else (u,v) for v in opp]
  if all(cnt[i][j]>=2 for i,j in cells):
   rects[idx][side]^=1<<u
   for i,j in cells:cnt[i][j]-=1
 return [v for v in rects if all(v)]
def mutate(boxes):
 v=[list(t) for t in boxes]
 for _ in range(rng.randint(1,5)):
  idx=rng.randrange(len(v));s=rng.randrange(2);a,b=v[idx][s],v[idx][1-s]
  eligible=sum(1<<j for j,r in enumerate(cols if s else rows) if r&b==b)&~a
  if eligible:v[idx][s]|=1<<rng.choice(list(bits(eligible)))
 return trim(v)
def partition(rects,paired):
 remain=list(range(len(rects)));result=[]
 if not paired:rng.shuffle(remain)
 while remain:
  i=remain.pop(0); a,b=rects[i]
  choices=[j for j in remain if not(a&rects[j][0] or b&rects[j][1])]
  if choices:
   j=choices[0] if paired else rng.choice(choices);remain.remove(j);c,d=rects[j]
   result.append((a|d<<32,c|b<<32))
  else:result.append((a,b<<32))
 return result
def synth(products):
 sets=[set(bits(m)) for prod in products for m in prod]
 gates=[];memo={}
 def gate(op,x,y):
  if x==y:return x
  k=(op,min(x,y),max(x,y))
  if k not in memo:memo[k]=64+len(gates);gates.append(k)
  return memo[k]
 while True:
  pairs=collections.Counter(pair for s in sets for pair in itertools.combinations(sorted(s),2))
  if not pairs:break
  high=max(pairs.values())
  if high==1:break
  pair=rng.choice([z for z,n in pairs.items() if n==high]);x,y=pair
  z=gate('or',x,y)
  for s in sets:
   if x in s and y in s:s.difference_update(pair);s.add(z)
 out=[]
 for s in sets:
  wires=sorted(s)
  while len(wires)>1:wires=[gate('or',wires[i],wires[i+1]) for i in range(0,len(wires)-1,2)]+(wires[-1:] if len(wires)%2 else [])
  out.append(wires[0])
 out=[gate('and',a,b) for a,b in zip(out[::2],out[1::2])]
 while len(out)>1:out=[gate('or',out[i],out[i+1]) for i in range(0,len(out)-1,2)]+(out[-1:] if len(out)%2 else [])
 return gates,out[0]
def run():
 lock=(p/'solver.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 best=999;archive=[];start=time.monotonic()
 base=[json.loads((p/('cover'+s+'.json')).read_text()) for s in ('15','16')]
 n=0
 while time.monotonic()-start<1200 and not (p/'lost').exists() and not (p/'stop').exists():
  if n%9==0 or not archive:boxes=rng.choice(base)
  else:boxes=rng.choice(archive)[1]
  if n>2 and rng.random()<.8:boxes=mutate(boxes)
  products=partition(boxes,n in (0,1) or rng.random()<.35)
  gates,out=synth(products);cost=len(gates)
  if cost<best:
   v=raw[:]
   for op,x,y in gates:v.append(v[x]&v[y] if op=='and' else v[x]|v[y])
   assert v[out]==target
   best=cost;tmp=p/'candidate.tmp';tmp.write_text(json.dumps(dict(gates=gates,output=out,boxes=boxes,products=products))+'\n');os.replace(tmp,p/'best.json')
   print('exact circuit',best,'gates, iteration',n,flush=True)
   if cost<=150:break
  if not any(v==boxes for _,v in archive):
   archive.append((cost,boxes));archive.sort(key=lambda k:k[0]);archive=archive[:22]
  n+=1
 (p/'outcome').write_text('witness\n' if best<=150 else 'bounded heuristic ended\n')
 print('evaluated',n,'best',best,flush=True)
if __name__=='__main__':run()
