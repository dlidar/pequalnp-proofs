"""Generate smaller kernel decisions for large or memory-sensitive roots."""
import json, sys
from pathlib import Path
plan=json.loads(Path('refined-plan.json').read_text())
roots=json.loads(Path('plan.json').read_text())['roots']
cap=plan['cap']; sizes=plan['sizes']
requested=set(map(int,sys.argv[1:])) if len(sys.argv)>1 else {i for i,r in enumerate(roots) if sum(r[2])>=20000}|{1}
for i in sorted(requested):
 t,m,_=roots[i]
 lines=['import Blocks','namespace PEqualNP.Outside.Table123905']
 def render(path,expr,k,name):
  counts=sizes[path]; key=path.replace('/','_'); layer='l'+key
  lines.append(f'def {layer} := nextLayer {k-1} ({expr})')
  pos=0; children=[]
  while pos<len(counts):
   end=pos+1;n=counts[pos]
   while end<len(counts) and n+counts[end]<=cap:
    n+=counts[end];end+=1
   child=f'x{key}_{pos}'; span=f'piece {layer} {pos} {end-pos}'
   if n>cap:
    assert end==pos+1
    render(path+'/'+str(pos),span,k-1,child)
   else:
    lines.append('set_option maxRecDepth 32000 in')
    lines.append(f'theorem {child} : Ban {k-1} ({span}) := leaf_checked (by decide +kernel)')
   children.append(child);pos=end
  lines.append(f'theorem {name} : Ban {k} ({expr}) := by')
  lines.append('  apply ban_advance (by decide +kernel)')
  lines.append(f'  change Ban {k-1} ({layer}.drop 0)')
  lines.extend(f'  apply ban_tail {c}' for c in children)
  lines.append(f'  exact ban_end (a := {len(counts)}) (by decide +kernel)')
 render(str(i),f'[rootAt {t} {m}]',10,'block'+str(i))
 lines.append('end PEqualNP.Outside.Table123905')
 path=Path(f'B{i}.lean')
 tmp=path.with_suffix('.temp');tmp.write_text('\n'.join(lines)+'\n');tmp.replace(path)
