"""Generate finite Lean certificates for individual first-gate states."""
import functools,itertools,json,sys,subprocess
from pathlib import Path
cl=[0,1,4,5,6,7]
edges=[tuple(map(int,l.split())) for l in Path('core-edges').read_text().splitlines()]
target=sum(1<<r for r in range(64) if any(r>>a&r>>b&1 for a,b in edges))
raw=tuple(sum((r>>i&1)<<r for r in range(64)) for i in range(6))
neg=[x for x in range(64) if target>>x&1==0];pos=[x for x in range(64) if target>>x&1]
rows=[neg[i%len(neg)] for i in range(62)]+[neg[0]]*2+[pos[i%len(pos)] for i in range(62)]+[pos[0]]*2
# The two extra rows have folded back to row zero on both sides.
assert len(set(rows))==64 and len(neg)==10
@functools.lru_cache(maxsize=250000)
def separate(s):
 for i in neg:
  conf=target
  for a in s:
   conf &= a if a>>i&1 else ~a
   if not conf:break
  if conf:return False
 return True
@functools.lru_cache(maxsize=300000)
def word(a):return sum((a>>r&1)<<j for j,r in enumerate(rows))
def words(s):return tuple(sorted(word(a) for a in s))
def leanseq(t):return '['+','.join(map(hex,t))+']'
def tree(xs):
 if not xs:return '.nil'
 i=len(xs)//2
 return '(.node '+leanseq(xs[i])+' '+tree(xs[:i])+' '+tree(xs[i+1:])+')'
def children(s,k):
 for i,j in itertools.combinations(range(len(s)),2):
  a,b=s[i],s[j]
  rem=s[:i]+s[i+1:j]+s[j+1:]
  for z in {a&b,a|b,a&~b,b&~a}:
   for keep in [(),(a,),(b,),(a,b)]:
    if len(rem)+len(keep)>k or z in rem or z in keep:continue
    t=tuple(sorted((*rem,*keep,z)))
    if separate(t):yield t
roots=sorted(set(children(tuple(sorted(raw)),8)),key=words)
P=Path('parts');P.mkdir(exist_ok=True)
def family(i):
 s=roots[i];layers={8:{s}}
 for k in range(8,0,-1):layers[k-1]={child for parent in layers[k] for child in children(parent,k-1)}
 assert all((target,) not in v for v in layers.values())
 return layers
def emit(i,layers):
 ns='R'+str(i);s='import Step\nnamespace Research.Core122327.'+ns+'\nopen Binary\nset_option maxRecDepth 24000\nset_option maxHeartbeats 0\n'
 for k in range(9):
  xs=sorted(map(words,layers[k]))
  s+=f'def t{k} : BinaryTree (List W) := '+tree(xs)+'\n'
  expr='closed_nil _' if k==0 else f'strong_next {k-1} (by decide) _ _ c{k-1}'
  s+=f'theorem c{k} : Closed {k} t{k} := {expr} (by decide +kernel)\n'
 start=leanseq(words(roots[i]))
 s+=f'theorem ok (g : W) (hg : g = goal ∨ g = ~~~goal) : ¬ live basicOps g 8 ({start} : List W).toFinset := c8 g hg _ (by decide) (by decide) (by decide +kernel)\nend Research.Core122327.{ns}\n'
 (P/f'Part{i}.lean').write_text(s)
if __name__=='__main__':
 print('roots',len(roots),flush=True)
 # Try narrow first gates before larger certificates.
 for i in sorted(range(len(roots)),key=lambda i:len(set(children(roots[i],7)))):
  d=family(i);emit(i,d);print(i,sum(map(len,d.values())),flush=True)
 (P/'generated').touch()
