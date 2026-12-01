"""Check the signed-DNF integer lower certificates independently of a numerical optimizer."""
from pathlib import Path
import json
p=Path(__file__).resolve().parent
def one(tag):
 c=json.loads((p/('dnf-'+tag+'.json')).read_text()); rows=c['rows']
 original=json.loads((p/'rows.json').read_text())
 assert rows==([m^0xffffffff for m in original] if tag=='negative' else original)
 cols=[sum((m>>j&1)<<i for i,m in enumerate(rows)) for j in range(32)]
 edges=[(i,j) for i,row in enumerate(rows) for j in range(32) if row>>j&1]
 weights=dict(zip(edges,c['weight'],strict=True));scale=c['scale']
 assert isinstance(scale,int) and scale>0 and all(type(w)==int and w>=0 for w in weights.values())
 def cost(a):return min(a.bit_count(),1) if a.bit_count()==1 else 32-a.bit_count()
 def check(a,b):
    sel=[(i,j) for i in range(32) if a>>i&1 for j in range(32) if b>>j&1]
    assert sel and all(t in weights for t in sel)
    assert sum(weights[t] for t in sel)<=scale*(cost(a)+cost(b))
    return set(sel)
 # Intersect row neighborhoods. These are precisely the possible closed column sets;
 # adding every row that supports such a set yields all inclusion-maximal rectangles.
 intersections={0xffffffff}
 for row in rows:
    intersections |= {A&row for A in intersections}
 maximal={(sum(1<<i for i,row in enumerate(rows) if row&b==b),b) for b in intersections if b}
 dictionary={(a,b) for a,b in maximal if a}
 dictionary.update((1<<i,row) for i,row in enumerate(rows) if row)
 dictionary.update((col,1<<j) for j,col in enumerate(cols) if col)
 dictionary.update((1<<i,1<<j) for i,j in edges)
 assert len(dictionary)==c['dictionary']
 for a,b in dictionary:check(a,b)
 assert set.union(*(check(a,b) for a,b in c['rectangles']))==set(edges)
 cost_upper=sum(cost(a)+cost(b) for a,b in c['rectangles'])
 assert sum(weights.values())==cost_upper*scale
 assert cost_upper==c['lower']==c['upper']
 print(tag, len(dictionary),'checked rectangle inequalities, exact literal minimum',cost_upper)
if __name__=='__main__':
 one('positive');one('negative')
