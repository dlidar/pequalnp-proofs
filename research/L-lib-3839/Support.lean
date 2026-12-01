import Result

namespace Affine3839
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

theorem zero_three_support :
    (1 : ZMod 4) + 1 + (-1) = 1 ∧
    ∀ i : Fin 6, bit 4 (point 1 i) + bit 4 (point 2 i) - bit 4 (point 3 i) = bit 4 (point 0 i) := by
  decide +kernel

end Affine3839
#print axioms Affine3839.two_support
#print axioms Affine3839.zero_three_support
