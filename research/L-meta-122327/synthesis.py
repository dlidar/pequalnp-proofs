import json,sys,itertools,subprocess,time,fcntl
from pathlib import Path
from cases import edges,test
p=Path(__file__).resolve().parent
engine=p.parent/'lean-runtime/toolchains/leanprover--lean4---v4.36.0/bin/cadical'
def trial(rows,n,seconds,fixed=None,flip=False):
 clauses=[];nv=0
 def v():
  nonlocal nv
  nv+=1;return nv
 def one(a):
  clauses.append(a);clauses.extend([-x,-y] for x,y in itertools.combinations(a,2))
 wire=[[v() for r in rows] for k in range(8+n)]
 for i in range(8):clauses.extend([x if r>>i&1 else -x] for x,r in zip(wire[i],rows))
 op=[];idx=[]
 for k in range(8,8+n):
  ops=[v() for _ in range(3)];one(ops);op.append(ops)
  selects=[[v() for i in range(k)] for _ in range(2)];idx.append(selects)
  args=[]
  for sels in selects:
   one(sels);a=[v() for r in rows];args.append(a)
   for o,w in zip(sels,wire[:k]):
    for u,t in zip(w,a):clauses.extend([[-o,-u,t],[-o,u,-t]])
  for a,b,y in zip(*args,wire[k]):
   cs=[[(a,-y),(b,-y),(-a,-b,y)],[(-a,y),(-b,y),(a,b,-y)],[(a,y),(-a,-y)]]
   for tag,c in zip(ops,cs):clauses.extend([-tag,*cl] for cl in c)
  for i in range(k):
   for j in range(i):clauses.append([ops[2],-selects[0][i],-selects[1][j]])
   clauses.append([-ops[2],-selects[0][i],selects[1][i]])
 for i,j in itertools.combinations(op,2):clauses.append([-i[2],-j[2]])
 for j,(x,r) in enumerate(zip(wire[-1],rows)):clauses.append([x if bool(test(r))^(flip and j==0) else -x])
 if fixed is not None:
  assert len(fixed)==n
  for (kind,a,b),tags,(s,t) in zip(fixed,op,idx):
   a,b=sorted((a,b));clauses.extend([[tags[['a','o','n'].index(kind)]],[s[a]],[t[b]]])
 fn=p/'search.cnf';fn.write_text(f'p cnf {nv} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
 with (p/'cadical.log').open('w') as out:r=subprocess.run([str(engine),'-q','-t',str(seconds),str(fn)],stdout=out,timeout=seconds+15)
 if r.returncode!=10:return r.returncode,[]
 model={int(z) for l in (p/'cadical.log').read_text().splitlines() if l.startswith('v ') for z in l[2:].split()}
 gates=[(['a','o','n'][next(i for i,x in enumerate(ts) if x in model)],*[next(i for i,x in enumerate(sel) if x in model) for sel in sels]) for ts,sels in zip(op,idx)]
 return 10,gates
def wrong(gs):
 bad=[]
 for r in range(256):
  sig=[bool(r>>i&1) for i in range(8)]
  for op,a,b in gs:sig.append(sig[a] and sig[b] if op=='a' else sig[a] or sig[b] if op=='o' else not sig[a])
  if sig[-1]!=bool(test(r)):bad.append(r)
 return bad
if __name__=='__main__':
 lock=(p/'solver.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 gold=json.loads((p/'witness.json').read_text());assert not wrong(gold)
 rows=sorted({(1<<a)|(1<<b) for a,b in edges}|{r for r in range(256) if not test(r) and all(test(r|1<<j) for j in range(8) if not r>>j&1)}|{0,255,*[1<<i for i in range(8)]})
 assert trial(rows,len(gold),20,gold)[0]==10 and trial(rows,len(gold),20,gold,True)[0]==20
 # A control with an actual inverter tests its sign and the single-inverter constraint.
 assert trial(rows,len(gold)+1,20,[*gold,['n',7+len(gold),7+len(gold)]])[0]==20
 print('13-gate positive control, corrupted target and complemented output controls passed',flush=True)
 end=time.monotonic()+1200
 while time.monotonic()<end and not (p/'lost').exists():
  code,gs=trial(rows,12,max(1,int(end-time.monotonic())))
  if code==20:status='UNSAT pending independent certificate';break
  if code!=10:status='UNKNOWN';break
  bad=wrong(gs)
  if not bad:
   assert sum(g[0]=='n' for g in gs)<=1
   (p/'candidate.json').write_text(json.dumps(gs));status='candidate checked on 256 rows';break
  assert set(bad).isdisjoint(rows);rows+=bad[:10];print('refined',len(rows),flush=True)
 else:status='UNKNOWN'
 (p/'outcome').write_text(status);print(status,flush=True)
