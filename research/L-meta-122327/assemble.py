from splitcore import *
def merge(indices):
 if not indices:return '(close_empty _)'
 m=len(indices)//2;i=indices[m];return f'(close_root R{i}.ok '+merge(indices[:m])+' '+merge(indices[m+1:])+')'
s='\n'.join(f'import Part{i}' for i in range(len(roots)))+'\nnamespace Research.Core122327\nopen Binary\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n'
s+='def present8 : BinaryTree (List W) := '+tree(list(map(words,roots)))+'\n'
s+='theorem resolved8 : Closed 8 present8 := '+merge(list(range(len(roots))))+'\n'
starts=sorted(words(sub) for n in range(7) for sub in itertools.combinations(raw,n))
s+='def present9 : BinaryTree (List W) := '+tree(starts)+'\n'
s+='theorem resolved9 : Closed 9 present9 := strong_next 8 (by decide) _ _ resolved8 (by decide +kernel)\n'
s+='theorem core_verified : CoreLower := no_build 9 present9 ws2 (by decide) (by decide) resolved9 (by decide +kernel)\n'
gap=json.loads(Path('statement.json').read_bytes())['gap'];assert gap['id']=='L-meta-122327'
s+='theorem exact_negation : ¬ ('+gap['statement']+') := negation_of_core core_verified\nend Research.Core122327\n#print axioms Research.Core122327.exact_negation\n'
(P/'Final.lean').write_text(s)
