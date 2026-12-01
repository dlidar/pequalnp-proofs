from itertools import combinations
from pathlib import Path
import json
root = Path(__file__).resolve().parent
cert = json.loads((root / 'basis.json').read_text())
claims = json.loads((root / 'triples.json').read_text())
relation = set(cert['relation'])
basis = cert['basis']
assert set(basis) <= relation
assert set(range(64)) - relation == set(map(int, claims))
def row(n):
    return [n >> i & 1 for i in range(6)]
for m in range(64):
    y = [1] + row(m)
    weights = [sum(a*b for a,b in zip(coordinates, y)) for coordinates in cert['inverse']]
    assert sum(weights) == 1
    for i in range(6):
        assert sum(w * row(b)[i] for w,b in zip(weights, basis)) == y[i+1]
counts = {m: 0 for m in range(64) if m not in relation}
for a,b in combinations(sorted(relation),2):
    for c in relation:
        bits = [i+j-k for i,j,k in zip(row(a),row(b),row(c))]
        if all(i in (0,1) for i in bits):
            m = sum(bit << i for i,bit in enumerate(bits))
            if m in counts:
                counts[m] += 1
assert all(claims[str(m)][0] == count for m,count in counts.items())
print('Verified 64 integral coordinates and counts for all 18 omitted masks.')
