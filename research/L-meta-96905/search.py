import itertools,subprocess,time,sys,shutil
from common import *
solver=next((D.parents[0]/'lean-runtime/toolchains').glob('*/bin/cadical'))
def run(k,rows,limit,fixed=None,flip=False):
    clauses=[]; n=0
    def var():
        nonlocal n
        n+=1;return n
    def unit_options(xs):
        clauses.append(xs)
        clauses.extend([[-a,-b] for a,b in itertools.combinations(xs,2)])
    wire=[[var() for r in rows] for i in range(6+k)]
    for w in range(6):
        for r,z in zip(rows,wire[w]):clauses.append([z if r>>w&1 else -z])
    sels=[]
    for d in range(6,6+k):
        ops=[var() for _ in range(3)]; unit_options(ops)
        sides=[];terms=[]
        for side in range(2):
            ss=[var() for x in range(d)];unit_options(ss);sides.append(ss)
            vs=[var() for r in rows]; terms.append(vs)
            for s,col in zip(ss,wire[:d]):
                for v,w in zip(vs,col):clauses.extend([[-s,-v,w],[-s,v,-w]])
        aop,oop,nop=ops
        # Canonical binary operand order; a NOT reads its first operand, with second dummy zero.
        clauses.append([-nop,sides[1][0]])
        for i,u in enumerate(sides[0]):
            clauses.extend([[nop,-u,-v] for v in sides[1][:i+1]])
        for a,b,z in zip(*terms,wire[d]):
            clauses.extend([[-aop,-a,-b,z],[-aop,a,-z],[-aop,b,-z],[-oop,a,b,-z],[-oop,-a,z],[-oop,-b,z],[-nop,a,z],[-nop,-a,-z]])
        if fixed:
            op,a,b=fixed[d-6];a,b=sorted((a,b)) if op!='not' else (a,0)
            clauses.extend([[ops[['and','or','not'].index(op)]],[sides[0][a]],[sides[1][b]]])
        sels.append((ops,sides))
    for r,z in zip(rows,wire[-1]):clauses.append([z if (T>>r&1)^int(flip and r==rows[0]) else -z])
    path=D/'search.cnf'
    with path.open('w') as out:
        print('p cnf',n,len(clauses),file=out)
        for c in clauses: print(*c,0,file=out)
    cmd=[str(solver),'-t',str(limit),str(path)]
    with (D/'cadical.log').open('w') as out:
        p=subprocess.run(cmd,stdout=out,stderr=subprocess.STDOUT)
    if p.returncode!=10:return p.returncode,[]
    yes={int(x) for l in (D/'cadical.log').read_text().splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0}
    gg=[]
    for ops,sides in sels:
        op=next(op for op,v in zip(['and','or','not'],ops) if v in yes)
        a,b=[next(i for i,v in enumerate(side) if v in yes) for side in sides]
        gg.append((op,a,b))
    return 10,gg
if __name__=='__main__':
    w=json.loads((D/'formula.json').read_text());full=list(range(64))
    for flip in (False,True):
        code,g=run(len(w),full,10,w,flip)
        print('control',flip,code,flush=True)
        assert code==(20 if flip else 10)
        if not flip:assert values(g)[-1]==T
    rows=boundary(1)+boundary(0);end=time.monotonic()+int(sys.argv[1]);k=int(sys.argv[2])
    while time.monotonic()<end:
        code,g=run(k,rows,max(1,int(end-time.monotonic())))
        print('search',len(rows),code,flush=True)
        if code!=10:
            if code==20: shutil.copyfile(D/'search.cnf',D/'uncertified-unsat.cnf')
            (D/'outcome').write_text({0:'UNKNOWN',20:'UNSAT pending certificate'}.get(code,'solver interruption'));break
        errors=values(g)[-1]^T
        if not errors:
            (D/'witness.json').write_text(json.dumps(g));(D/'outcome').write_text('SAT full table');break
        extra=[x for x in full if errors>>x&1];assert set(extra).isdisjoint(rows)
        rows+=extra[:4]
