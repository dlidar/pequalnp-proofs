"""Enumerate every selection of terminal OR terms, charging shared ancestors exactly once."""
import json,re
from pathlib import Path
from opt import raw,target
p=Path(__file__).resolve().parent; full=(1<<1024)-1
def terms_of(gs,o):
 if o<64 or gs[o-64][0]!='or':return [o]
 _,a,b=gs[o-64];return terms_of(gs,a)+terms_of(gs,b)
def evaluate(name,gs,o):
 values=raw[:]; deps=[0]*64
 for i,(op,a,b) in enumerate(gs):
  values.append(values[a]&values[b] if op=='and' else (values[a]|values[b] if op=='or' else values[a]^full))
  deps.append(deps[a]|deps[b]|(1<<i))
 terms=sorted(set(terms_of(gs,o)))
 assert len(terms)<=21
 front=[(0,0,0)];best={};hist={};budget=150
 for t,wire in enumerate(terms):
  front+= [(d|deps[wire],v|values[wire],s|(1<<t)) for d,v,s in front]
 for d,v,s in front[1:]:
  cost=d.bit_count()+s.bit_count()-1
  if cost>budget:continue
  errors=(v^target).bit_count()
  prev=best.get(cost)
  if prev is None or errors<prev[0]:best[cost]=(errors,s)
  hist[(cost,errors)]=hist.get((cost,errors),0)+1
 err,cost,chosen=min((err,cost,s) for cost,(err,s) in best.items())
 keep=front[chosen][0]; wires={}; new=[]
 for i,(op,a,b) in enumerate(gs):
  if (keep>>i)&1:wires[64+i]=64+len(new);new.append((op,wires.get(a,a),wires.get(b,b)))
 out=[wires.get(t,t) for i,t in enumerate(terms) if (chosen>>i)&1]
 while len(out)>1:
  a=out.pop(0);b=out.pop(0);out.append(64+len(new));new.append(('or',a,b))
 result=dict(gates=new,output=out[0],errors=err,fp=(front[chosen][1]&~target).bit_count(),fn=(target&~front[chosen][1]).bit_count())
 assert cost==len(new) and cost<=budget
 (p/(name+'-subcover.json')).write_text(json.dumps(result)+'\n')
 print(name,len(gs),'gates;',len(terms),'terms;',len(front)-1,'nonempty subsets;',cost,'gates at best',result['fp'],'FP',result['fn'],'FN',flush=True)
 return result
def from_lean(n):
 if (p/(n+'-input.json')).exists():
  d=json.loads((p/(n+'-input.json')).read_text());return d['gates'],d['output']
 s=(p/('reference-'+n+'.lean')).read_text()
 code=s.split('def codes')[1].split('def circuit')[0]
 gs=[(['and','or','not'][int(op)],int(a),int(b)) for op,a,b in re.findall(r'\((\d+),(\d+),(\d+)\)',code)]
 return gs,63+len(gs)
if __name__=='__main__':
 candidates=[]
 for name in ['OneNot','OneNotPartial']:
  gs,o=from_lean(name);candidates.append(evaluate(name,gs,o))
 gs=[('or' if op else 'and',a,b) for op,a,b in json.loads((p/'sourcegates.json').read_text())];candidates.append(evaluate('PR54059',gs,253))
 src=json.loads((p/'archived-exact.json').read_text());candidates.append(evaluate('Mixed',src['gates'],src['output']))
 best=min(candidates,key=lambda d:d['errors'])
 (p/'best-subcover.json').write_text(json.dumps(best)+'\n')
