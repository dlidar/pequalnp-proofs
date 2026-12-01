import InverterCases
namespace PEqualNP.Outside.Table123905
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem ten_gate_normal_form (C : Circuit) (hg : FanInTwo C)
    (he : PEqualNP.Represents.Represents A C) (small : C.size ≤ 10) :
    ∃ t ≤ 1, ∃ s ⊆ rawInputs.toFinset, live 10 t s := by
  obtain ⟨t,S,hsub,hl⟩ := compress (get_build C hg he)
  let l := rawInputs.filter (fun a => decide (a ∈ S))
  have eq : l.toFinset = S := by
    ext a
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (hsub h),h⟩⟩
  have nd : l.Nodup := (by decide : rawInputs.Nodup).filter _
  have hv : ∀ a ∈ l, valid a := fun a ha => rawInputs_valid a (List.mem_filter.mp ha).1
  have lin : live 10 t l.toFinset := eq ▸ extend small hl
  have hf : feasible 10 (t,l) := ⟨nd,hv,lin⟩
  refine ⟨t,few_inverters (x := (t,l)) ?_ hf,S,hsub,extend small hl⟩
  apply List.mem_filter.mpr
  have hc := live_card lin
  refine ⟨List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega), ?_⟩, feasible_pass hf⟩
  exact List.mem_map.mpr ⟨l,List.mem_sublists.mpr List.filter_sublist,rfl⟩

end PEqualNP.Outside.Table123905
#print axioms PEqualNP.Outside.Table123905.ten_gate_normal_form
