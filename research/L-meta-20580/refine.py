"""Full-table steepest descent over all one-gate substitutions, including NOT, with spare slots at the output."""
import json
from pathlib import Path
from opt import raw,target
p=Path(__file__).resolve().parent;full=(1<<1024)-1
def eval_gate(op,a,b):return a&b if op=='and' else a|b if op=='or' else a^full
def values(gs):
 w=raw[:]
 for op,a,b in gs:w.append(eval_gate(op,w[a],w[b]))
 return w
def prune(gs,o):
 s={o}
 for i in reversed(range(len(gs))):
  if i+64 in s:s.update(gs[i][1:])
 v={};g=[]
 for i,(op,a,b) in enumerate(gs,64):
  if i not in s:continue
  a,b=v.get(a,a),v.get(b,b)
  if a==b and op!='not':v[i]=a
  else:v[i]=64+len(g);g.append((op,a,b))
 return g,v.get(o,o)
def optimise(name):
 d=json.loads((p/(name+'-subcover.json')).read_text());gs,o=d['gates'],d['output']
 for rnd in range(30):
  w=values(gs);z=w[o];best=(z^target).bit_count();choice=None
  def consider(e,kind,gate):
   nonlocal best,choice
   if e<best:best=e;choice=(kind,gate)
  if len(gs)<150:
   for op in ['or','and']:
    for a,v in enumerate(w):consider((eval_gate(op,z,v)^target).bit_count(),'add',(op,a,o))
  if len(gs)<149:
   for a,x in enumerate(w):
    for b in range(a):
     y=w[b]
     for op in ['and','or']:
      v=eval_gate(op,x,y)
      for comb in ['or','and']:
       consider((eval_gate(comb,z,v)^target).bit_count(),'two',(op,a,b,comb))
  for i,(_,_,_) in enumerate(gs):
   wire=i+64; ends=[]
   for value in (0,full):
    v=w[:wire]+[value]
    for op,a,b in gs[i+1:]:v.append(eval_gate(op,v[a],v[b]))
    ends.append(v[o])
   lo,hi=ends;care=lo^hi;fixed=((lo^target)&~care).bit_count()
   if fixed>=best:continue
   need=(lo^target)&care;sub=[x&care for x in w[:wire]]
   for a,x in enumerate(sub):
    consider(fixed+(care^x^need).bit_count(),i,('not',a,a))
    for b in range(a+1):
     y=sub[b]
     consider(fixed+((x&y)^need).bit_count(),i,('and',a,b))
     consider(fixed+((x|y)^need).bit_count(),i,('or',a,b))
  if choice is None:break
  kind,g=choice
  if kind=='add':o=64+len(gs);gs.append(g)
  elif kind=='two':
   op,a,b,c=g;wire=64+len(gs);gs.extend([(op,a,b),(c,o,wire)]);o=wire+1
  else:gs[kind]=g
  gs,o=prune(gs,o)
  assert (values(gs)[o]^target).bit_count()==best
 z=values(gs)[o];d=dict(gates=gs,output=o,errors=(z^target).bit_count(),fp=(z&~target).bit_count(),fn=(target&~z).bit_count())
 print(name,len(gs),'gates,',d['fp'],'FP',d['fn'],'FN, rounds',rnd,flush=True)
 return d
if __name__=='__main__':
 best=None
 for name in ['OneNotPartial','Mixed','OneNot','PR54059']:
  d=optimise(name)
  if best is None or d['errors']<best:
   best=d['errors'];(p/'refined.json').write_text(json.dumps(d)+'\n')
