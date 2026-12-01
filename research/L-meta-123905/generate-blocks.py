from pathlib import Path
import json
plan=json.loads(Path('plan.json').read_text())
roots=[(t,m,[{'nodes':n} for n in counts]) for t,m,counts in plan['roots']]
deep={(t,m,i):[{'nodes':n} for n in counts] for t,m,i,counts in plan['deep']}
N='PEqualNP.Outside.Table123905'
prefix=f'namespace {N}\n'
end=f'end {N}\n'
cap=6000
def groups(items):
 i=0
 while i<len(items):
  j=i+1;s=items[i]['nodes']
  while j<len(items) and s+items[j]['nodes']<=cap:
   s+=items[j]['nodes'];j+=1
  yield i,j
  i=j
def leaf(name,k,ex):
 return f'set_option maxRecDepth 32000 in\nset_option maxHeartbeats 100000000 in\ntheorem {name} : Ban {k} ({ex}) := leaf_checked (by decide +kernel)\n'
def banmerge(name,k,delay,subs,count):
 lines=[f'theorem {name} : Ban {k} {delay} := by', f'  change Ban {k} ({delay}.drop 0)']
 for a,n,lab in subs:lines.append(f'  apply ban_tail (a := {a}) (n := {n}) {lab}')
 lines.append(f'  exact ban_end (a := {count}) (by decide +kernel)')
 return '\n'.join(lines)+'\n'
work=[]
for ix,(t,m,ch) in enumerate(roots):
 stem=f'B{ix}';r=f'(rootAt {t} {m})';source='import Blocks\n'+prefix
 weight=sum(c['nodes'] for c in ch)
 if weight<=cap:
  source+=leaf(f'block{ix}',10,f'[{r}]')
 else:
  g='layer'+str(ix)
  source+=f'def {g} := nextLayer 9 [{r}]\n'
  subs=[]
  for a,b in groups(ch):
   ex=f'piece {g} {a} {b-a}';label=f'p{ix}_{a}'
   if b-a==1 and (t,m,a) in deep:
    ss=f'deep{ix}_{a}';source+=f'def {ss} := nextLayer 8 ({ex})\n'
    sub2=[]
    for i,j in groups(deep[(t,m,a)]):
     nm=f'q{ix}_{a}_{i}';source+=leaf(nm,8,f'piece {ss} {i} {j-i}');sub2.append((i,j-i,nm))
    source+=banmerge(label+'a',8,ss,sub2,len(deep[(t,m,a)]))
    source+=f'theorem {label} : Ban 9 ({ex}) := ban_advance (by decide +kernel) {label}a\n'
   else:source+=leaf(label,9,ex)
   subs.append((a,b-a,label))
  source+=banmerge(f'layerBan{ix}',9,g,subs,len(ch))
  source+=f'theorem block{ix} : Ban 10 [{r}] := ban_advance (by decide +kernel) layerBan{ix}\n'
 Path(stem+'.lean').write_text(source+end)
 work.append((weight,stem))
Path('block-order').write_text('\n'.join(x[1] for x in sorted(work))+'\n')
rlist='['+', '.join(f'rootAt {t} {m}' for t,m,_ in roots)+']'
src=''.join('import B'+str(i)+'\n' for i in range(len(roots)))+prefix
src+='theorem ban_cons1 {k : Nat} {x : State} {xs : List State} (l : Ban k [x]) (r : Ban k xs) : Ban k (x :: xs) := by\n  intro y hy; rcases List.mem_cons.mp hy with rfl | h\n  · exact l _ (by simp)\n  · exact r _ h\n'
src+='set_option maxRecDepth 32000 in\ntheorem checkedStarts : Ban 10 starts := by\n  have eq : starts = '+rlist+' := by decide +kernel\n  rw [eq]\n'
src+=''.join(f'  apply ban_cons1 block{i}\n' for i in range(len(roots)))+'  intro x hx; simp at hx\n'+end
Path('Joined.lean').write_text(src)
