import Fast
namespace PEqualNP.Outside.Table123905
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
theorem front9 : ∀ t : Fin 11, rawInputs.sublists.all (fun ws => decide (10 < ws.length + t.val) || (cuts (decide (0 < t.val)) ws != top) || !(fastSearch 9 t.val ws)) = true := by
  decide +kernel
theorem lower9 (C : Circuit) (hg : FanInTwo C) (hs : C.size ≤ 9) (he : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨t,S,hsub,hl⟩ := compress (get_build C hg he)
  let l := rawInputs.filter (fun a => decide (a ∈ S))
  have eq : l.toFinset = S := by
    ext a
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (hsub h),h⟩⟩
  have nd : l.Nodup := (by decide : rawInputs.Nodup).filter _
  have hv : ∀ a ∈ l, valid a := fun a ha => rawInputs_valid a (List.mem_filter.mp ha).1
  have hl5 := extend hs hl
  have lin : live 9 t l.toFinset := eq ▸ hl5
  have hc := live_card lin
  rw [List.toFinset_card_of_nodup nd] at hc
  have hsep := cuts_full hv lin
  have hit := fastSearch_complete 9 t l nd hv lin
  have row := List.all_eq_true.mp (front9 ⟨t,by omega⟩) l (List.mem_sublists.mpr List.filter_sublist)
  simp [show ¬10 < l.length + t by omega,hsep,hit] at row
end PEqualNP.Outside.Table123905
#print axioms PEqualNP.Outside.Table123905.lower9
