import Fast
namespace PEqualNP.Outside.Table123905
abbrev State := Nat × List Sig

def unaryChildren (t : Nat) (ws : List Sig) : List State :=
  if t = 0 then [] else (singles ws).flatMap fun (a,r) =>
    if neg a == zero || neg a == one || ws.contains (neg a) then [] else
      ([r,a::r] : List (List Sig)).map fun ys => (t-1, neg a :: ys)

def binaryChildren (t : Nat) (ws : List Sig) : List State :=
  (pairs ws).flatMap fun (a,b,r) => [false,true].flatMap fun d =>
    if bin d a b == zero || bin d a b == one || ws.contains (bin d a b) then [] else
      (keepChoices a b r).map fun ys => (t, bin d a b :: ys)

def pass (k : Nat) (x : State) : Bool :=
  decide (x.2.length + x.1 ≤ k+1) && (cuts (decide (0 < x.1)) x.2 == top) && permit k x.1 x.2

def normalize (x : State) : State := (x.1, x.2.mergeSort fun a b => decide (a ≤ b))

def nextStates (k t : Nat) (ws : List Sig) : List State :=
  ((unaryChildren t ws ++ binaryChildren t ws).filter (pass k)).map normalize

def feasible (k : Nat) (x : State) : Prop :=
  x.2.Nodup ∧ (∀ w ∈ x.2, valid w) ∧ live k x.1 x.2.toFinset

theorem normalize_feasible {k : Nat} {x : State} (hf : feasible k x) : feasible k (normalize x) := by
  obtain ⟨hn,hv,hl⟩ := hf
  have hp := x.2.mergeSort_perm (le := fun a b => decide (a ≤ b))
  refine ⟨hp.nodup_iff.mpr hn, fun w hw => hv _ (hp.mem_iff.mp hw), ?_⟩
  change live k x.1 (x.2.mergeSort _).toFinset
  have he : (x.2.mergeSort (fun a b => decide (a ≤ b))).toFinset = x.2.toFinset := by
    ext w; simpa using (hp.mem_iff (a := w))
  rwa [he]

theorem feasible_pass {k : Nat} {x : State} (hf : feasible k x) : pass k x = true := by
  obtain ⟨hn,hv,hl⟩ := hf
  have hc := live_card hl
  rw [List.toFinset_card_of_nodup hn] at hc
  simp [pass,hc,cuts_full hv hl,permit_true hn hv hl]

theorem next_has {k t : Nat} {ws : List Sig} {x : State}
    (hm : x ∈ unaryChildren t ws ++ binaryChildren t ws) (hf : feasible k x) :
    ∃ y ∈ nextStates k t ws, feasible k y :=
  ⟨normalize x, List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hm,feasible_pass hf⟩,rfl⟩,normalize_feasible hf⟩

theorem advance {k t : Nat} {ws : List Sig} (hn : ws.Nodup) (hv : ∀ w ∈ ws, valid w)
    (h : live (k+1) t ws.toFinset) :
    (t = 0 ∧ ws = [target]) ∨ ∃ y ∈ nextStates k t ws, feasible k y := by
  rcases first_live h with ⟨rfl, hs⟩ |
    ⟨ht,a,ha,hpa,hout,r,hs,tail⟩ |
    ⟨a,ha,b,hb,hab,hpa,hpb,d,hz,hout,r,hs,tail⟩
  · exact Or.inl ⟨rfl,singleton_list hn hs⟩
  · obtain ⟨rest,hm,hp⟩ := pick_one (List.mem_toFinset.mp ha)
    obtain ⟨kept,hk,hnk,hfin⟩ := recover_kept1 hp hn hs
    have hzr : neg a ∉ kept := fun hh => hout (hs ▸ Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hh))
    have hva := hv a (List.mem_toFinset.mp ha)
    have hz := proper_neg hva hpa
    have notmem : neg a ∉ ws := fun x => hout (List.mem_toFinset.mpr x)
    apply Or.inr
    apply next_has (x := (t-1, neg a :: kept))
    · apply List.mem_append_left
      simp only [unaryChildren, if_neg (Nat.ne_of_gt ht), List.mem_flatMap]
      refine ⟨(a,rest), hm, ?_⟩
      simp only [hz.1,hz.2,notmem, beq_iff_eq, List.contains_iff_mem, Bool.or_eq_true, or_self,
        ite_false, List.mem_map]
      exact ⟨kept,hk,rfl⟩
    · refine ⟨List.nodup_cons.mpr ⟨hzr,hnk⟩, ?_, ?_⟩
      · intro v hm
        rcases List.mem_cons.mp hm with rfl | hh
        · exact valid_neg hva
        · exact hv v (List.mem_toFinset.mp (hs ▸ Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hh)))
      · simpa [hfin] using tail
  · obtain ⟨rest,hm,hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : Sig} (hm : (a,b,rest) ∈ pairs ws) (hp : ws.Perm (a::b::rest))
        (hs : ws.toFinset = insert a (insert b r)) (ha : a ∈ ws) (hb : b ∈ ws)
        (hz : proper (bin d a b)) (hout : bin d a b ∉ ws.toFinset)
        (tail : live k t (insert (bin d a b) r)) :
        ∃ y ∈ nextStates k t ws, feasible k y := by
      obtain ⟨kept,hk,hnk,hfin⟩ := recover_kept2 hp hn hs
      have hsub {v : Sig} (hmem : v ∈ kept) : v ∈ ws.toFinset := hs ▸
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hmem))
      have notmem : bin d a b ∉ ws := fun x => hout (List.mem_toFinset.mpr x)
      apply next_has (x := (t, bin d a b :: kept))
      · apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨(a,b,rest),hm,List.mem_flatMap.mpr ⟨d, by cases d <;> simp, ?_⟩⟩
        simp only [hz.1,hz.2,notmem, beq_iff_eq, List.contains_iff_mem, Bool.or_eq_true, or_self,
          ite_false, List.mem_map]
        exact ⟨kept,hk,rfl⟩
      · refine ⟨List.nodup_cons.mpr ⟨fun hh => hout (hsub hh),hnk⟩, ?_, ?_⟩
        · intro v hm
          rcases List.mem_cons.mp hm with rfl | hh
          · exact valid_bin (hv _ ha) (hv _ hb)
          · exact hv _ (List.mem_toFinset.mp (hsub hh))
        · simpa [hfin] using tail
    apply Or.inr
    rcases hm with hm | hm
    · exact go hm hp hs (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hz hout tail
    · exact go hm (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
        (List.mem_toFinset.mp hb) (List.mem_toFinset.mp ha)
        (bin_comm d a b ▸ hz) (bin_comm d a b ▸ hout) (bin_comm d a b ▸ tail)
end PEqualNP.Outside.Table123905
