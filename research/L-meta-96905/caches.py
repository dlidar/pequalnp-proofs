import json,itertools,subprocess
from common import *
data=[]
for a,b in itertools.combinations(range(6),2):
    for op in ['and','or']:
        result=subprocess.run([str(D/'formula'),'9',str(a),str(b),op],capture_output=True,text=True,check=True)
        s=next(l for l in result.stdout.splitlines() if ' YES ' in l)
        leaves=int(s.split()[0]);expr=s.split(' YES ')[1]
        tree=ast.parse(expr,mode='eval').body
        gates=[(op,a,b)]
        def build(e):
            if isinstance(e,ast.Constant):return e.value
            x=build(e.left);y=build(e.right)
            gates.append(('and' if isinstance(e.op,ast.BitAnd) else 'or',x,y))
            return len(gates)+5
        output=build(tree)
        assert values(gates)[output]==T and len(gates)==leaves
        data.append(dict(a=a,b=b,op=op,leaves=leaves,expr=expr,gates=gates))
        (D/'caches.json').write_text(json.dumps(data,indent=1))
        print(a,b,op,leaves,flush=True)
