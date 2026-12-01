import Result

namespace Affine3911
def liftBit (A : Type) [Zero A] [One A] (v : Bool) : A := if v then 1 else 0

theorem liftBit_inj {A : Type} [CommRing A] [Nontrivial A] {a b : Bool}
    (h : liftBit A a = liftBit A b) : a = b := by
  cases a <;> cases b <;> simp_all [liftBit]

/-- An affine line through two Boolean points contains no other Boolean point, over any nontrivial commutative ring. -/
theorem two_support {I A : Type} [CommRing A] [Nontrivial A]
    (p q x : I → Bool) (a b : A) (hs : a + b = 1)
    (h : ∀ i, a * liftBit A (p i) + b * liftBit A (q i) = liftBit A (x i)) : x = p ∨ x = q := by
  classical
  by_cases he : p = q
  · subst q
    left
    funext i
    apply liftBit_inj (A := A)
    rw [← h i, ← add_mul, hs, one_mul]
  have hd : ∃ i, p i ≠ q i := by
    by_contra! hn
    exact he (funext hn)
  obtain ⟨i,hi⟩ := hd
  have hab : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
    have eq := h i
    cases hp : p i <;> cases hq : q i <;> cases hx : x i <;>
      simp_all [liftBit]
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left; funext i; apply liftBit_inj (A := A); simpa using (h i).symm
  · right; funext i; apply liftBit_inj (A := A); simpa using (h i).symm

theorem triple_0 : point 4 ∈ rel ∧ point 8 ∈ rel ∧ point 12 ∈ rel ∧ point 0 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 4 i) + bit 0 (point 8 i) - bit 0 (point 12 i) = bit 0 (point 0 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_1 : point 4 ∈ rel ∧ point 17 ∈ rel ∧ point 20 ∈ rel ∧ point 1 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 4 i) + bit 0 (point 17 i) - bit 0 (point 20 i) = bit 0 (point 1 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_2 : point 4 ∈ rel ∧ point 18 ∈ rel ∧ point 20 ∈ rel ∧ point 2 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 4 i) + bit 0 (point 18 i) - bit 0 (point 20 i) = bit 0 (point 2 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_3 : point 4 ∈ rel ∧ point 19 ∈ rel ∧ point 20 ∈ rel ∧ point 3 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 4 i) + bit 0 (point 19 i) - bit 0 (point 20 i) = bit 0 (point 3 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_6 : point 4 ∈ rel ∧ point 7 ∈ rel ∧ point 5 ∈ rel ∧ point 6 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 4 i) + bit 0 (point 7 i) - bit 0 (point 5 i) = bit 0 (point 6 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_9 : point 4 ∈ rel ∧ point 25 ∈ rel ∧ point 20 ∈ rel ∧ point 9 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 4 i) + bit 0 (point 25 i) - bit 0 (point 20 i) = bit 0 (point 9 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_10 : point 4 ∈ rel ∧ point 26 ∈ rel ∧ point 20 ∈ rel ∧ point 10 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 4 i) + bit 0 (point 26 i) - bit 0 (point 20 i) = bit 0 (point 10 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_11 : point 4 ∈ rel ∧ point 27 ∈ rel ∧ point 20 ∈ rel ∧ point 11 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 4 i) + bit 0 (point 27 i) - bit 0 (point 20 i) = bit 0 (point 11 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_14 : point 4 ∈ rel ∧ point 15 ∈ rel ∧ point 5 ∈ rel ∧ point 14 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 4 i) + bit 0 (point 15 i) - bit 0 (point 5 i) = bit 0 (point 14 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_49 : point 5 ∈ rel ∧ point 48 ∈ rel ∧ point 4 ∈ rel ∧ point 49 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 5 i) + bit 0 (point 48 i) - bit 0 (point 4 i) = bit 0 (point 49 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_52 : point 4 ∈ rel ∧ point 55 ∈ rel ∧ point 7 ∈ rel ∧ point 52 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 4 i) + bit 0 (point 55 i) - bit 0 (point 7 i) = bit 0 (point 52 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_53 : point 5 ∈ rel ∧ point 55 ∈ rel ∧ point 7 ∈ rel ∧ point 53 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 5 i) + bit 0 (point 55 i) - bit 0 (point 7 i) = bit 0 (point 53 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_54 : point 4 ∈ rel ∧ point 55 ∈ rel ∧ point 5 ∈ rel ∧ point 54 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 4 i) + bit 0 (point 55 i) - bit 0 (point 5 i) = bit 0 (point 54 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_57 : point 5 ∈ rel ∧ point 56 ∈ rel ∧ point 4 ∈ rel ∧ point 57 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 5 i) + bit 0 (point 56 i) - bit 0 (point 4 i) = bit 0 (point 57 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_60 : point 12 ∈ rel ∧ point 55 ∈ rel ∧ point 7 ∈ rel ∧ point 60 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 12 i) + bit 0 (point 55 i) - bit 0 (point 7 i) = bit 0 (point 60 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_61 : point 13 ∈ rel ∧ point 55 ∈ rel ∧ point 7 ∈ rel ∧ point 61 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 13 i) + bit 0 (point 55 i) - bit 0 (point 7 i) = bit 0 (point 61 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_62 : point 12 ∈ rel ∧ point 55 ∈ rel ∧ point 5 ∈ rel ∧ point 62 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 12 i) + bit 0 (point 55 i) - bit 0 (point 5 i) = bit 0 (point 62 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem triple_63 : point 12 ∈ rel ∧ point 55 ∈ rel ∧ point 4 ∈ rel ∧ point 63 ∉ rel ∧
    ∀ i : Fin 6, bit 0 (point 12 i) + bit 0 (point 55 i) - bit 0 (point 4 i) = bit 0 (point 63 i) := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
end Affine3911
#print axioms Affine3911.two_support
#print axioms Affine3911.triple_0
#print axioms Affine3911.triple_1
#print axioms Affine3911.triple_2
#print axioms Affine3911.triple_3
#print axioms Affine3911.triple_6
#print axioms Affine3911.triple_9
#print axioms Affine3911.triple_10
#print axioms Affine3911.triple_11
#print axioms Affine3911.triple_14
#print axioms Affine3911.triple_49
#print axioms Affine3911.triple_52
#print axioms Affine3911.triple_53
#print axioms Affine3911.triple_54
#print axioms Affine3911.triple_57
#print axioms Affine3911.triple_60
#print axioms Affine3911.triple_61
#print axioms Affine3911.triple_62
#print axioms Affine3911.triple_63
