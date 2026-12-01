"""Find small signed restrictions that rule out first gates in the six-input core."""
from itertools import combinations, product
from functools import lru_cache
from pathlib import Path
import json, subprocess

core = int('18446744060824321760')
full = (1 << 32) - 1

@lru_cache(None)
def excluded(target, budget):
    if target & 1:
        target ^= full
    if any(all((target >> r ^ target >> (r ^ (1 << i))) & 1 == 0
               for r in range(32)) for i in range(5)):
        return False
    out = subprocess.check_output(['./core', str(target), str(budget)], text=True)
    return out.startswith('excluded')

records = []
for a, b in combinations(range(6), 2):
    for sa, sb in product(range(2), repeat=2):
        best = None
        for x, y in [(a, b), (b, a)]:
            keep = [i for i in range(6) if i != x]
            for op in ['false','true','equal','opposite']:
                target = gate = 0
                for row in range(32):
                    bits = dict(zip(keep, [(row >> j) & 1 for j in range(5)]))
                    bits[x] = {'false':0,'true':1,'equal':bits[y],'opposite':1-bits[y]}[op]
                    idx = sum(v << i for i, v in bits.items())
                    target |= ((core >> idx) & 1) << row
                    gate |= ((bits[a] ^ sa) & (bits[b] ^ sb)) << row
                budget = 7 if gate in (0,full) else 8
                if excluded(target,budget):
                    best = dict(x=x,y=y,op=op,budget=budget,cofactor=target)
                    break
            if best: break
        records.append(dict(a=a,b=b,sa=sa,sb=sb,restriction=best))
Path('minors.json').write_text(json.dumps(records,indent=2)+'\n')
print('first signed gates with direct five-input exclusions',sum(x['restriction'] is not None for x in records),'of',len(records))
