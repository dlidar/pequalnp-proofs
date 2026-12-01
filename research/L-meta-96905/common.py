import ast
import json
from pathlib import Path
D=Path(__file__).resolve().parent
T=0xfeeaece0eee8e880
M=(1<<64)-1
RAW=[sum(((x>>j)&1)<<x for x in range(64)) for j in range(6)]
def values(gates):
    wires=RAW.copy()
    for op,a,b in gates:
        assert 0<=a<len(wires) and 0<=b<len(wires)
        wires.append(wires[a]&wires[b] if op=='and' else wires[a]|wires[b] if op=='or' else M^wires[a])
    return wires
def parse(expr):
    gates=[]; seen={}
    def go(e):
        if isinstance(e,ast.Constant):return e.value
        a,b=sorted([go(e.left),go(e.right)])
        g=('and' if isinstance(e.op,ast.BitAnd) else 'or',a,b)
        if g not in seen:
            seen[g]=len(gates)+6;gates.append(g)
        return seen[g]
    out=go(ast.parse(expr,mode='eval').body)
    assert values(gates)[out]==T
    return gates
def boundary(value):
    return [x for x in range(64) if (T>>x&1)==value and all((T>>(x^(1<<j))&1)!=value for j in range(6) if (x>>j&1)==value)]
if __name__=='__main__':
    w=parse((D/'formula.log').read_text().split('YES ')[1].strip())
    (D/'formula.json').write_text(json.dumps(w))
    print('exact witness size',len(w))
