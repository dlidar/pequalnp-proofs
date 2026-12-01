"""Minimize shared OR synthesis of the fixed 32 operand supports by integer programming."""
import fcntl,itertools,json,os,warnings
from pathlib import Path
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
from opt import raw,target
p=Path(__file__).resolve().parent
def solve(sets):
 needed=set(sets);single={1<<j for j in range(64)}
 multi=needed-single
 for a,b in itertools.combinations(sets,2):
  inter=a&b;z=inter
  while z:
   if z.bit_count()>=2:multi.add(z)
   z=(z-1)&inter
 masks=sorted(multi,key=lambda s:(s.bit_count(),s));nodes=sorted(single)+masks
 act={z:i for i,z in enumerate(masks)}
 n=len(masks);cost=[-1]*n;low=[int(z in needed) for z in masks];index={};ri=[];ci=[];va=[];lower=[];upper=[]
 def rule(xs,l,u):
  i=len(lower);lower.append(l);upper.append(u)
  for k,v in xs:ri.append(i);ci.append(k);va.append(v)
 for a in masks:
  choices=[b for b in nodes if a!=b and a&b==b];q=act[a]
  for b in choices:
   j=n;index[a,b]=j;n+=1;cost.append(1);low.append(0)
   if b in act:rule([(j,1),(act[b],-1)],-np.inf,0)
  for bit in range(64):
   if a>>bit&1:rule([(index[a,b],1) for b in choices if b>>bit&1]+[(q,-1)],0,np.inf)
 A=coo_matrix((va,(ri,ci)),shape=(len(lower),n)).tocsc()
 with warnings.catch_warnings():
  warnings.simplefilter('ignore',RuntimeWarning)
  res=milp(cost,integrality=np.ones(n),bounds=Bounds(low,1),constraints=LinearConstraint(A,lower,upper),options=dict(time_limit=420,mip_rel_gap=0,threads=1))
 if res.x is None:print('no incumbent',res.message,flush=True);return
 assign=res.x>.5;gs=[];lookup={};wire={1<<j:j for j in range(64)}
 def gate(op,a,b):
  key=(op,min(a,b),max(a,b))
  if key not in lookup:lookup[key]=64+len(gs);gs.append(key)
  return lookup[key]
 for a in masks:
  if not assign[act[a]]:continue
  children=[b for b in nodes if (a,b) in index and assign[index[a,b]]]
  covered=0
  for b in children:covered|=b
  assert covered==a
  ws=[wire[b] for b in children]
  while len(ws)>1:ws=[gate('or',ws[i],ws[i+1]) for i in range(0,len(ws)-1,2)]+(ws[-1:] if len(ws)%2 else [])
  wire[a]=ws[0]
 outs=[gate('and',wire[a],wire[b]) for a,b in zip(sets[::2],sets[1::2])]
 while len(outs)>1:outs=[gate('or',outs[i],outs[i+1]) for i in range(0,len(outs)-1,2)]+(outs[-1:] if len(outs)%2 else [])
 out=outs[0];v=raw[:]
 for op,a,b in gs:v.append(v[a]|v[b] if op=='or' else v[a]&v[b])
 assert v[out]==target
 data=dict(gates=gs,output=out,solver_status=res.message,model_cost=int(round(res.fun)),optimizer_lower_bound=res.mip_dual_bound)
 (p/'network.json').write_text(json.dumps(data)+'\n')
 print('exact circuit',len(gs),'model',res.fun,'solver bound',res.mip_dual_bound,res.message,flush=True)
if __name__=='__main__':
 lock=(p/'network.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 solve(list(map(int,(p/'reference-terms').read_text().split())))
 (p/'network-done').touch()
