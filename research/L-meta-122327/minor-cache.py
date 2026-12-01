import json,subprocess
from pathlib import Path
records=json.loads(Path('minors.json').read_text())
core=18446744060824321760
for g in records:
    a,b,sa,sb=(g[k] for k in ['a','b','sa','sb'])
    if g['restriction']: continue
    for x in set(range(6))-{a,b}:
        keep=[i for i in range(6) if i!=x]
        for v in (0,1):
            target=gate=0
            for r in range(32):
                bits=dict(zip(keep,[r>>j&1 for j in range(5)]))
                bits[x]=v
                row=sum(t<<j for j,t in bits.items())
                target|=(core>>row&1)<<r
                gate|=((bits[a]^sa)&(bits[b]^sb))<<r
            out=subprocess.check_output(['./cached-core',str(target),str(gate),'7'],text=True)
            if out.strip()=='excluded':
                g['cache']=dict(x=x,v=v,target=target,gate=gate,budget=7)
                break
        if 'cache' in g:break
Path('minor-cache.json').write_text(json.dumps(records,indent=2)+'\n')
print('excluded',sum(bool(g['restriction'] or g.get('cache')) for g in records),'of',len(records))
print('remaining',[(g['a'],g['b'],g['sa'],g['sb']) for g in records if not g['restriction'] and 'cache' not in g])
