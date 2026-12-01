import subprocess,time,os,sys,fcntl,json
from pathlib import Path
p=Path.cwd(); w=p.parent;g=(p/'kernel.lock').open('a');fcntl.flock(g,fcntl.LOCK_EX|fcntl.LOCK_NB)
raw=(w/'current').read_bytes();assert json.loads(raw)['gap']['id']=='L-meta-122327'
def live():return (w/'current').exists() and (w/'current').read_bytes()==raw and not (p/'lost').exists()
def build(name,where,timeout):
 r=w.parent;bins=w/'lean-runtime/toolchains/leanprover--lean4---v4.36.0/bin'
 env=os.environ.copy();env['PATH']=str(bins)+':'+env['PATH']; env['LEAN_PATH']=':'.join(map(str,[p/'parts',p,w/'121426/base/lean/.lake/build/lib/lean',*(r/'repo/lean/.lake/packages').glob('*/.lake/build/lib/lean')]))
 with (where/(name+'.log')).open('w') as f:
  try:v=subprocess.run([str(bins/'lean'),'-o',name+'.olean',name+'.lean'],cwd=where,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=timeout)
  except subprocess.TimeoutExpired:return False
 return v.returncode==0 and (where/(name+'.olean')).exists()
assert live() and build('Step',p,300)
parts=p/'parts';failed=set()
while live():
 fs=sorted(parts.glob('Part*.lean'),key=lambda f:f.stat().st_size)
 todo=[f for f in fs if not f.with_suffix('.olean').exists() and f.name not in failed]
 if not todo:
  if (parts/'generated').exists():break
  time.sleep(5);continue
 f=todo[0];name=f.stem;print('checking', name,f.stat().st_size,flush=True)
 if build(name,parts,600):print('verified',name,flush=True)
 else:
  failed.add(f.name);print('check failed',name,flush=True)
  if len(failed)>=2:break
if not live():print('lease lost',flush=True);sys.exit()
count=len(list(parts.glob('Part*.olean')))
print('checked first-gate cases',count,flush=True)
if not failed and (parts/'generated').exists() and count==len(list(parts.glob('Part*.lean'))):
 if build('Final',parts,900):
  t=(parts/'Final.log').read_text()
  if "'Research.Core122327.exact_negation' depends on axioms: [propext, Classical.choice, Quot.sound]" in t:
   (p/'exact-verified').touch();print('verified exact negation',flush=True)
(p/'replay-done').touch()
