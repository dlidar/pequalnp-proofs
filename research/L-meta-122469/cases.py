import json
from pathlib import Path
edges=[(0, 4), (1, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]
def test(r):return any(r>>i&1 and r>>j&1 for i,j in edges)
for n in [7,8]:
 positives=[(1<<i)|(1<<j) for i,j in edges if j<n]
 negatives=[r for r in range(1<<n) if not test(r) and all(test(r|1<<j) for j in range(n) if not r>>j&1)]
 rows=positives+negatives;cols=[sum((r>>j&1)<<i for i,r in enumerate(rows)) for j in range(n)]
 Path('case'+str(n)).write_text(' '.join(map(str,[len(positives),len(negatives),n,*cols])))
 print(n,len(rows))
