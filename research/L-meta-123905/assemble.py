"""Generate the exact statement, independent audit and a single project submission file."""
import json,re
from pathlib import Path
N='PEqualNP.Outside.Table123905'
dest='PEqualNP.Outside.V_meta_123905__k11'
public=Path('template.txt')
if not public.exists():
 public.write_text(json.loads(Path('../current').read_text())['gap']['template']+'\n')
goal=public.read_text().replace('@@VALUE@@','11').strip()
exact='theorem '+dest+' : '+goal+' := by\n  refine ⟨Table16133349.upper, ?_⟩\n  intro C hg _ hr\n  exact '+N+'.lower_from_ban '+N+'.checkedStarts C hg hr\n'
Path('Exact.lean').write_text('import Joined\nimport Witness\n'+exact)
Path('Audit.lean').write_text('import Exact\nexample : '+goal+' := '+dest+'\n#print axioms '+dest+'\n')
mods=['Witness','Core','Orientation','Force','Fast','State','Frontier','Framework','Blocks']+sorted((p.stem for p in Path('.').glob('B[0-9]*.lean')),key=lambda s:int(s[1:]))+['Joined']
chunks=['import Mathlib\nimport PEqualNP.Defs.Represents\nimport PEqualNP.Defs.NestedCoverCircuit\n']
for name in mods:
 s=Path(name+'.lean').read_text()
 s='\n'.join(l for l in s.splitlines() if not (l.startswith('import ') or l.startswith('#print ') or l.lstrip().startswith('--')))
 s=s.replace('namespace Table16133349','namespace '+dest+'.Witness').replace('end Table16133349','end '+dest+'.Witness')
 chunks.append(s.replace(N,dest+'.Aux'))
chunks.append(exact.replace('Table16133349.upper',dest+'.Witness.upper').replace(N,dest+'.Aux'))
out='\n\n'.join(chunks)+'\n'
Path('V_meta_123905__k11.lean').write_text(out)
assert len(out.encode())<=512*1024
print(len(mods),'modules',len(out.encode()),'bytes')
