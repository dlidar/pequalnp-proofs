"""Independently verify an integer affine basis and enumerate Boolean parallelograms."""
from itertools import combinations
from pathlib import Path
import json, sys
p=Path(sys.argv[1])
cert=json.loads((p/'basis.json').read_text())
basis=cert['basis']; arity=len(basis)-1
R=set(cert['relation'])
assert set(basis) <= R
for m in range(1<<arity):
    y=[1]+[(m>>i)&1 for i in range(arity)]
    weights=[sum(a*b for a,b in zip(row,y)) for row in cert['inverse']]
    assert sum(weights)==1
    assert all(sum(w*(n>>i&1) for w,n in zip(weights,basis))==y[i+1] for i in range(arity))
seen={m:[] for m in range(1<<arity) if m not in R}
for a,b in combinations(sorted(R),2):
    for c in R:
        if (a&b)&~c or c&~(a|b):continue
        m=a^b^c
        if m in seen:seen[m].append((a,b,c))
stats={m:{'count':len(ts),'witness':ts[0] if ts else None} for m,ts in seen.items()}
(p/'triple-counts.json').write_text(json.dumps(stats,indent=2)+'\n')
print('Verified',1<<arity,'integral coordinates;',sum(bool(v) for v in seen.values()),'of',len(seen),'omitted points have three-term representations')
