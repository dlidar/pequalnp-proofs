import Mathlib

namespace SignedDNF20580
/-- A signed literal specifies whether the one selected coordinate equals its index. -/
def axis {n : ℕ} (ts : List (Fin n × Bool)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∀ t ∈ ts, decide (i = t.1) = t.2)

def price (n m : ℕ) := if m = n then 0 else if m = 1 then 1 else n-m

theorem axis_lower {n : ℕ} (ts : List (Fin n × Bool)) (hne : (axis ts).Nonempty) :
    price n (axis ts).card ≤ ts.length := by
  classical
  by_cases hfull : (axis ts).card = n
  · simp [price,hfull]
  by_cases hone : (axis ts).card = 1
  · simp only [price,hfull,hone,if_false,if_true]
    cases ts with
    | nil => simp [axis] at hfull
    | cons t ts => split <;> simp
  have noPositive : ∀ t ∈ ts, t.2 = false := by
    intro t ht
    cases he : t.2 with
    | false => rfl
    | true =>
      have hsub : axis ts ⊆ {t.1} := by
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2 t ht
        simpa [he] using hj'
      have bound := Finset.card_le_card hsub
      have pos := Finset.card_pos.mpr hne
      simp only [Finset.card_singleton] at bound
      omega
  have cover : (Finset.univ \ axis ts) ⊆ (ts.map Prod.fst).toFinset := by
    intro j hj
    by_contra h
    have hin : j ∈ axis ts := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro t ht
      rw [noPositive t ht]
      have hne' : j ≠ t.1 := by
        intro eq
        apply h
        simp only [List.mem_toFinset, List.mem_map]
        exact ⟨t,ht,eq.symm⟩
      simp [hne']
    exact (Finset.mem_sdiff.mp hj).2 hin
  have hcard := Finset.card_le_card cover
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)] at hcard
  simp only [Finset.card_univ,Fintype.card_fin] at hcard
  have hl := List.toFinset_card_le (ts.map Prod.fst)
  simp only [List.length_map] at hl
  simpa [price,hfull,hone] using hcard.trans hl

/-- Two independent axis terms cover a rectangle at the sum of their axis prices. -/
theorem term_lower {n : ℕ} (r c : List (Fin n × Bool)) (hr : (axis r).Nonempty) (hc : (axis c).Nonempty) :
    price n (axis r).card + price n (axis c).card ≤ r.length + c.length :=
  Nat.add_le_add (axis_lower r hr) (axis_lower c hc)

/-- Any nonnegative integer weight bounded by each term's literal cost bounds the whole cover. -/
theorem cover_lower {X : Type} [DecidableEq X] (E : Finset X) (R : List (Finset X))
    (w : X → ℕ) (price' : Finset X → ℕ)
    (cover : ∀ x ∈ E, ∃ s ∈ R, x ∈ s)
    (bound : ∀ s ∈ R, ∑ x ∈ s, w x ≤ price' s) :
    ∑ x ∈ E, w x ≤ (R.map price').sum := by
  classical
  have hu : E ⊆ R.toFinset.biUnion id := by
    intro x hx
    obtain ⟨s,hs,hm⟩ := cover x hx
    exact Finset.mem_biUnion.mpr ⟨s,List.mem_toFinset.mpr hs,hm⟩
  calc
    ∑ x ∈ E, w x ≤ ∑ x ∈ R.toFinset.biUnion id, w x := Finset.sum_le_sum_of_subset_of_nonneg hu (by simp)
    _ ≤ (R.map price').sum := by
      clear hu cover
      induction R with
      | nil => simp
      | cons a t ih =>
        have hb := bound a (by simp)
        have ht := ih (by intro s h; exact bound s (by simp [h]))
        simp only [List.toFinset_cons, Finset.biUnion_insert, id_eq, List.map_cons, List.sum_cons]
        have hUnion : (∑ x ∈ a ∪ t.toFinset.biUnion id, w x) + (∑ x ∈ a ∩ t.toFinset.biUnion id, w x) =
            (∑ x ∈ a, w x) + (∑ x ∈ t.toFinset.biUnion id, w x) := Finset.sum_union_inter
        omega
end SignedDNF20580
#print axioms SignedDNF20580.axis_lower
#print axioms SignedDNF20580.term_lower
#print axioms SignedDNF20580.cover_lower
