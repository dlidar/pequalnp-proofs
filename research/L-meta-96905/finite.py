from common import *
import itertools
P,N=boundary(1),boundary(0)
A=[5,6,10,17,60]
# Minimum-leaf formulas on the full 64-row table, up to six leaves.
layers=[[],list(RAW)]
back={v:str(i) for i,v in enumerate(RAW)}
for s in range(2,7):
    seen=[]
    for k in range(1,s//2+1):
        for a in layers[k]:
            for b in layers[s-k]:
                for v,op in [(a&b,'&'),(a|b,'|')]:
                    if v not in back:
                        back[v]='('+back[a]+op+back[b]+')';seen.append(v)
    layers.append(seen)
def expr(e):
    if isinstance(e,ast.Constant):return f'(.var {e.value})'
    return '('+('.conj' if isinstance(e.op,ast.BitAnd) else '.disj')+' '+expr(e.left)+' '+expr(e.right)+')'
prices=[]
for i in range(32):
    pp=[p for p in P if all(not(i>>k&1) or (a&p)!=a for k,a in enumerate(A))]
    nn=[n for n in N if all((i>>k&1) or (n&a)!=n for k,a in enumerate(A))]
    opts=[(0,0,'.bot'),(M,0,'.top')]+[(v,j-1,None) for j in range(1,7) for v in layers[j]]
    v,j,e=next((v,j,e) for v,j,e in opts if all(v>>p&1 for p in pp) and all(not(v>>n&1) for n in nn))
    prices.append(dict(profile=i,cost=j,expr=e or back[v],P=pp,N=nn,lean=e or expr(ast.parse(back[v],mode='eval').body)))
(D/'profiles.json').write_text(json.dumps(prices,indent=1))
print([r['cost'] for r in prices])
