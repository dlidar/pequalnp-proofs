from pathlib import Path
import json

root = Path(__file__).resolve().parent
edges = [(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),
         (1,6),(3,6),(4,6),(0,7),(1,7),(2,7),(4,7),(5,7)]
vertices = [0,2,3,4,5,6,7]
quotient = [(vertices.index(a), vertices.index(b)) for a,b in edges if 1 not in (a,b)]

def evaluate(n, gates, mask):
    wires = [bool(mask >> bit & 1) for bit in range(n)]
    for op,a,b in gates:
        assert op in ("a","o") and 0 <= a < len(wires) and 0 <= b < len(wires)
        wires.append((wires[a] and wires[b]) if op == "a" else (wires[a] or wires[b]))
    return wires[-1]

def check(n, es, names, casefile, cost):
    def target(r):
        return any((r >> a) & (r >> b) & 1 for a,b in es)
    positive = [(1 << a) | (1 << b) for a,b in es]
    negative = [r for r in range(1 << n) if not target(r) and
                all(target(r | (1 << j)) for j in range(n) if not r >> j & 1)]
    columns = [sum(((r >> j) & 1) << i for i,r in enumerate(positive + negative)) for j in range(n)]
    assert [len(positive),len(negative),n,*columns] == list(map(int,(root/casefile).read_text().split()))
    for name in names:
        gates = json.loads((root/name).read_text())
        assert len(gates) == cost
        assert all(evaluate(n,gates,r) == bool(target(r)) for r in range(1 << n))
        print(name, cost, "gates verified on", 1 << n, "inputs")

check(8, edges, ["witness.json","twin-upper.json"], "case8", 14)
check(7, quotient, ["quotient/witness.json"], "quotient.case", 13)
