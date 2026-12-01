"""Optimal two-block monotone rectangle circuits on a 3+3 split, including nonmaximal rectangles."""
from common import *
from itertools import combinations
from functools import lru_cache
from collections import Counter
funs=[m for m in range(1,255) if all(not(m>>x&1) or m>>y&1 for x in range(8) for y in range(8) if x&y==x)]
raw=[170,204,240]
rest=[m for m in funs if m not in raw]
assert len(rest)==15
masks={m:1<<r for r,m in enumerate(rest)}
def mask(m):return masks.get(m,0)
ways={v:[] for v in rest}
for a,b in combinations(funs,2):
    for op,v in [('and',a&b),('or',a|b)]:
        if v in rest and v not in [a,b]: ways[v].append((mask(a)|mask(b),op,a,b))
inf=100
dist=[inf]*32768;dist[0]=0
parent=[None]*32768;finish=list(range(32768))
for s in range(32768):
    if dist[s]>=inf:continue
    for i,m in enumerate(rest):
        if s>>i&1:continue
        for need,op,a,b in ways[m]:
            if need&s==need:
                z=s|1<<i;dist[z]=z.bit_count();parent[z]=(s,m,op,a,b);break
for i in range(15):
    for s in range(32768):
        z=s|1<<i
        if dist[z]<dist[s]:dist[s]=dist[z];finish[s]=finish[z]
def joint(s):
    p=finish[s];g=[]
    while p:
        p,m,op,a,b=parent[p];g.append((m,op,a,b))
    return g[::-1]
def pack(x,S):return sum(((x>>j)&1)<<i for j,i in enumerate(S))
def solve(A,dual):
    B=tuple(i for i in range(6) if i not in A)
    t=(lambda x: 1-(T>>(63^x)&1)) if dual else (lambda x:T>>x&1)
    mins=[x for x in range(64) if t(x) and all(not t(x^(1<<i)) for i in range(6) if x>>i&1)]
    r=lambda x,S:sum(((x>>i)&1)<<j for j,i in enumerate(S))
    terms=[]
    for a in funs+[255]:
        for b in funs+[255]:
            if any(not t(pack(x,A)|pack(y,B)) for x in range(8) for y in range(8) if (a>>x)&(b>>y)&1):continue
            cover=sum((1<<i) for i,x in enumerate(mins) if (a>>r(x,A))&(b>>r(x,B))&1)
            if cover:terms.append((cover,mask(a),mask(b),int(a!=255 and b!=255)+1,a,b))
    best=100;solution=[];counts=0
    by=[[i for i,g in enumerate(terms) if g[0]>>j&1] for j in range(len(mins))]
    seen={}
    def search(left,ls,rs,termcost,chosen):
        nonlocal best,solution,counts
        counts+=1
        if dist[ls]+dist[rs]+termcost>=best:return
        if not left:best=dist[ls]+dist[rs]+termcost;solution=chosen;return
        key=(left,ls,rs)
        if seen.get(key,101)<=termcost:return
        seen[key]=termcost
        j=min((j for j in range(len(mins)) if left>>j&1),key=lambda j:len(by[j]))
        for i in sorted(by[j],key=lambda i:-(terms[i][0]&left).bit_count()):
            c,l,h,cost,a,b=terms[i]
            search(left&~c,ls|l,rs|h,termcost+cost,chosen+[i])
    search((1<<len(mins))-1,0,0,-1,[])
    gates=[]
    def gate(op,a,b):
        if dual:op={'and':'or','or':'and'}[op]
        gates.append((op,a,b));return len(gates)+5
    maps=[]
    for S,col in [(A,4),(B,5)]:
        m={val:i for val,i in zip(raw,S)}
        needed=0
        for i in solution:needed|=mask(terms[i][col])
        for val,op,a,b in joint(needed):m[val]=gate(op,m[a],m[b])
        maps.append(m)
    out=[]
    for i in solution:
        *_,a,b=terms[i];out.append(maps[1][b] if a==255 else maps[0][a] if b==255 else gate('and',maps[0][a],maps[1][b]))
    y=out[0]
    for w in out[1:]:y=gate('or',y,w)
    assert values(gates)[y]==T and len(gates)==best
    return dict(A=A,dual=dual,size=best,gates=gates,visited=counts)
if __name__=='__main__':
    results=[]
    for A in combinations(range(6),3):
        if 0 not in A:continue
        for dual in [False,True]:
            row=solve(A,dual);results.append(row)
            print(A,dual,row['size'],row['visited'],flush=True)
            (D/'cuts.json').write_text(json.dumps(results))
