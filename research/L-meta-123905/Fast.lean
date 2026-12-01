import Force
namespace PEqualNP.Outside.Table123905

def permit (k t : Nat) (ws : List Sig) : Bool :=
  t == 0 || (ws.length + t != k+1) || viableSigns ws

theorem permit_true {k t : Nat} {ws : List Sig} (hn : ws.Nodup) (hv : ∀ w ∈ ws, valid w)
    (h : live k t ws.toFinset) : permit k t ws = true := by
  by_cases tight : ws.length + t = k+1
  · simp [permit, signs_complete hn hv h tight]
  · simp [permit, tight]

def fastSearch : ℕ → ℕ → List Sig → Bool
  | 0, t, ws => (t == 0) && (ws == [target])
  | k+1, t, ws =>
      permit (k+1) t ws && (
      ((t == 0) && (ws == [target])) ||
      (if t == 0 then false
       else
         let extra := k + 2 - ws.length - t
         (singles ws).any (fun (a, rest) => dispatchUnary extra (t - 1) ws (fastSearch k (t - 1)) a rest)) ||
      (let extra := k + 2 - ws.length - t
       let allowNot := t != 0
       (pairs ws).any (fun (a, b, rest) => dispatchBin extra allowNot ws (fastSearch k t) a b rest)))
theorem fastSearch_complete (k t : ℕ) (ws : List Sig) (hn : ws.Nodup) (hv : ∀ w ∈ ws, valid w)
    (h : live k t ws.toFinset) : fastSearch k t ws = true := by
  induction k generalizing t ws with
  | zero =>
    obtain ⟨rfl, hs⟩ := h
    simp [fastSearch, singleton_list hn hs]
  | succ k ih =>
    have guardOk := permit_true hn hv h
    rcases first_live h with ⟨rfl, hs⟩ |
        ⟨ht, a, ha, hpa, hout, needed, hs, tail⟩ |
        ⟨a, ha, b, hb, hab, hpa, hpb, d, hpz, hout, needed, hs, tail⟩
    · simp [fastSearch, permit, singleton_list hn hs]
    · obtain ⟨r, hm, hp⟩ := pick_one (List.mem_toFinset.mp ha)
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept1 hp hn hs
      have hznew : neg a ∉ kept := by
        intro hu
        apply hout
        rw [hs]
        exact Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu)
      have hnd : (neg a :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live k (t - 1) (neg a :: kept).toFinset := by
        simpa [hfin] using tail
      have hv_kept : ∀ w ∈ neg a :: kept, valid w := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact valid_neg (hv a (List.mem_toFinset.mp ha))
        · apply hv w
          apply List.mem_toFinset.mp
          rw [hs]
          exact Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hw)
      have hcard := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hcard
      have hlen_ws : ws.length = r.length + 1 := by
        have := hp.length_eq; simp at this; exact this
      cases t with
      | zero => omega
      | succ t' =>
        simp only [Nat.add_sub_cancel] at hl hcard
        have hrec := ih t' (neg a :: kept) hnd hv_kept hl
        have hcut := cuts_full hv_kept hl
        have hdisp := dispatchUnary_complete (k := k) (tNext := t') (ws := ws) (r := r) (kept := kept)
          (a := a) (fastSearch k t') (proper_neg (hv a (List.mem_toFinset.mp ha)) hpa)
          (fun hmem => hout (List.mem_toFinset.mpr hmem)) hk (by omega) (by omega) hcut hrec
        simp only [fastSearch, guardOk, Bool.true_and, Bool.or_eq_true, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          beq_iff_eq, ite_false, Nat.add_sub_cancel]
        exact Or.inl (Or.inr (List.any_eq_true.mpr ⟨(a, r), hm, hdisp⟩))
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : Sig} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed))
          (ha' : a ∈ ws) (hb' : b ∈ ws)
          (hpz' : proper (bin d a b)) (hout' : bin d a b ∉ ws.toFinset)
          (htail : live k t (insert (bin d a b) needed)) :
          dispatchBin (k + 2 - ws.length - t) (t != 0) ws (fastSearch k t) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept2 perm hn hset
        have hznew : bin d a b ∉ kept := by
          intro hu
          apply hout'
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
        have hnd : (bin d a b :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live k t (bin d a b :: kept).toFinset := by
          simpa [hfin] using htail
        have hv_kept : ∀ w ∈ bin d a b :: kept, valid w := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact valid_bin (hv a ha') (hv b hb')
          · apply hv w
            apply List.mem_toFinset.mp
            rw [hset]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hw))
        have hcard := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hcard
        have hlen_ws : ws.length = r.length + 2 := by
          have := perm.length_eq; simp at this; exact this
        exact dispatchBin_complete (k := k) (t := t) (ws := ws) (r := r) (kept := kept)
          (a := a) (b := b) (d := d) (fastSearch k t) hpz'
          (fun hmem => hout' (List.mem_toFinset.mpr hmem)) hk (by omega) (by omega)
          (cuts_full hv_kept hl) (ih t (bin d a b :: kept) hnd hv_kept hl)
      simp only [fastSearch, guardOk, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hpz hout tail⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
          (List.mem_toFinset.mp hb) (List.mem_toFinset.mp ha)
          (bin_comm d a b ▸ hpz) (bin_comm d a b ▸ hout) (bin_comm d a b ▸ tail)⟩

end PEqualNP.Outside.Table123905
#print axioms PEqualNP.Outside.Table123905.fastSearch_complete
