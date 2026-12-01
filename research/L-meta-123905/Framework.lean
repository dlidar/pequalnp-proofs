import Frontier
namespace PEqualNP.Outside.Table123905
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def starts : List State :=
  ((List.range 12).flatMap (fun t => rawInputs.sublists.map (fun w => (t,w)))).filter (pass 10)

def Ban (k : Nat) (xs : List State) : Prop := ∀ x ∈ xs, ¬ feasible k x

def leafCheck (k : Nat) (xs : List State) : Bool := xs.all fun x => !(fastSearch k x.1 x.2)

theorem leaf_checked {k : Nat} {xs : List State} (h : leafCheck k xs = true) : Ban k xs := by
  intro x hx hf
  obtain ⟨hn,hv,hl⟩ := hf
  have ok := List.all_eq_true.mp h x hx
  simpa [fastSearch_complete k x.1 x.2 hn hv hl] using ok

theorem ban_split {k n : Nat} {xs : List State}
    (l : Ban k (xs.take n)) (r : Ban k (xs.drop n)) : Ban k xs := by
  intro x hx
  have hx' : x ∈ xs.take n ++ xs.drop n := by simpa using hx
  exact (List.mem_append.mp hx').elim (l x) (r x)

theorem ban_advance {k : Nat} {xs : List State} (no : xs.any terminal = false)
    (child : Ban k (nextLayer k xs)) : Ban (k+1) xs := by
  intro x hx hf
  obtain ⟨hn,hv,hl⟩ := hf
  rcases advance hn hv hl with ⟨ht,hw⟩ | ⟨y,hy,fy⟩
  · have hit : xs.any terminal = true := List.any_eq_true.mpr ⟨x,hx,by simp [terminal,ht,hw]⟩
    simp_all
  · exact child y (mem_distinct.mpr (List.mem_flatMap.mpr ⟨x,hx,hy⟩)) fy

theorem lower_from_ban (cert : Ban 10 starts) (C : Circuit) (hg : FanInTwo C)
    (he : PEqualNP.Represents.Represents A C) : 11 ≤ C.size := by
  by_contra! small
  obtain ⟨t,S,hsub,hl⟩ := compress (get_build C hg he)
  let l := rawInputs.filter (fun a => decide (a ∈ S))
  have eq : l.toFinset = S := by
    ext a
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (hsub h),h⟩⟩
  have nd : l.Nodup := (by decide : rawInputs.Nodup).filter _
  have hv : ∀ a ∈ l, valid a := fun a ha => rawInputs_valid a (List.mem_filter.mp ha).1
  have lin : live 10 t l.toFinset := eq ▸ extend (by change C.size ≤ 10; omega) hl
  have hf : feasible 10 (t,l) := ⟨nd,hv,lin⟩
  apply cert (t,l) _ hf
  apply List.mem_filter.mpr
  have hc := live_card lin
  refine ⟨List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega), ?_⟩, feasible_pass hf⟩
  exact List.mem_map.mpr ⟨l,List.mem_sublists.mpr List.filter_sublist,rfl⟩

end PEqualNP.Outside.Table123905
#print axioms PEqualNP.Outside.Table123905.lower_from_ban
