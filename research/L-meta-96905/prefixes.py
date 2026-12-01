from common import *
import subprocess,itertools
from time import monotonic
def options(n):
    return [(op,a,b) for a,b in itertools.combinations(range(n),2) for op in ['and','or']]
def run():
    start=monotonic()
    # The simultaneous relabeling (0,1)(3,4) preserves all 64 rows.
    perm=[1,0,2,4,3,5]
    rename=lambda x:sum(((x>>j)&1)<<v for j,v in enumerate(perm))
    swap=lambda t:sum(((t>>x)&1)<<rename(x) for x in range(64))
    assert swap(T)==T
    unique={}
    for g in options(6):
        for h in options(7):
            w=values([g,h]);pairs=w[6:]
            if len(set(w))<8:continue
            key=min(tuple(sorted(pairs)),tuple(sorted(swap(x) for x in pairs)))
            if key not in unique:unique[key]=(g,h)
    print('representatives',len(unique),flush=True)
    result=[]
    for g,h in unique.values():
        args=[str(D/'formula'),'7']
        for op,a,b in (g,h):args.extend([str(a),str(b),op])
        proc=subprocess.run(args,capture_output=True,text=True,check=True)
        yes=[l for l in proc.stdout.splitlines() if ' YES ' in l]
        data=dict(prefix=[g,h],min_leaves=None)
        if yes:
            l,expr=yes[0].split(' YES ');gates=[g,h]
            def read(e):
                if isinstance(e,ast.Constant):return e.value
                a=read(e.left);b=read(e.right)
                gates.append(('and' if isinstance(e.op,ast.BitAnd) else 'or',a,b));return len(gates)+5
            y=read(ast.parse(expr,mode='eval').body)
            assert values(gates)[y]==T and len(gates)==int(l)+1
            data.update(min_leaves=int(l),gates=gates)
        result.append(data)
        if len(result)%20==0:print(len(result),'time',int(monotonic()-start),'best',min((r['min_leaves'] or 40)+1 for r in result),flush=True)
        (D/'prefixes.json').write_text(json.dumps(result))
if __name__=='__main__':run()
