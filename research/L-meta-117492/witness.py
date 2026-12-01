from cases import edges,test
from pathlib import Path
import json
p=Path(__file__).parent
cols=list(map(int,(p/'case8').read_text().split()))[3:]
where={v:i for i,v in enumerate(cols)}
g=[]
for ln in (p/'search12.log').read_text().splitlines()[1:]:
 op,a,b,v=ln.split();g.append([op,where[int(a)],where[int(b)]]);where[int(v)]=7+len(g)
assert len(g)<=12
for x in range(256):
 w=[bool(x>>i&1) for i in range(8)]
 for op,a,b in g:w.append((w[a] and w[b]) if op=='a' else w[a] or w[b])
 assert w[-1]==test(x)
(p/'witness.json').write_text(json.dumps(g)+'\n');print('Checked',len(g),'gates on 256 inputs.')
