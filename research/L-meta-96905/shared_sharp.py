"""Independent breadth-first check of all monotone circuits with up to four gates on seven rows."""
from common import *
from itertools import combinations
rows=[13,19,22,26,35,44,50]
base=tuple(sorted(set([0,127]+[sum((x>>i&1)<<j for j,x in enumerate(rows)) for i in range(6)])))
states={base};target=15
for depth in range(5):
    print(depth,len(states),flush=True)
    assert all(target not in s for s in states)
    if depth==4:break
    following=set()
    for state in states:
        for a,b in combinations(state,2):
            for v in (a&b,a|b):
                if v not in state:following.add(tuple(sorted((*state,v))))
    states=following
