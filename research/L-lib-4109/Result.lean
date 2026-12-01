import Mathlib
import PEqualNP.Defs

namespace Affine4109
abbrev V := Fin 7 → Bool
def point (m : ℕ) (i : Fin 7) : Bool := m.testBit i.val
def rel : Finset V := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 24, 25, 28, 29, 34, 35, 36, 37, 38, 42, 43, 44, 83, 84, 85, 89, 90, 91, 92, 93, 98, 99, 102, 103, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
def bit (k : ℕ) (b : Bool) : ZMod k := if b then 1 else 0
def InHull (k : ℕ) (S : Finset V) (x : V) :=
  ∃ c : V → ZMod k, (∑ p ∈ S, c p) = 1 ∧ ∀ i, (∑ p ∈ S, c p * bit k (p i)) = bit k (x i)
noncomputable def hull (k : ℕ) (S : Finset V) : Finset V :=
  @Finset.filter V (fun x => InHull k S x) (fun x => Classical.propDecidable _) Finset.univ

def atom {A : Type} [Zero A] (a : V) (v : A) (p : V) : A := if a = p then v else 0

theorem sum_atom {A : Type} [CommRing A] (S : Finset V) (a : V) (v : A) (ha : a ∈ S) :
    (∑ p ∈ S, atom a v p) = v := by
  classical
  simp [atom, ha]

theorem sum_weight {A : Type} [CommRing A] (S : Finset V) (a : V) (v : A) (g : V → A) (ha : a ∈ S) :
    (∑ p ∈ S, atom a v p * g p) = v * g a := by
  classical
  simp [atom, ite_mul, ha]

theorem member7 : ¬ point 7 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member4 : point 4 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member10 : point 10 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member11 : point 11 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member24 : point 24 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member36 : point 36 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member99 : point 99 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member115 : point 115 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member122 : point 122 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
/-- These members give affine coordinates over any commutative ring. -/
theorem affine_coordinates {A : Type} [CommRing A] (y : Fin 7 → A) :
    ∃ c : V → A, (∑ p ∈ rel, c p) = 1 ∧
      ∀ i : Fin 7, (∑ p ∈ rel, c p * (if p i then 1 else 0)) = y i := by
  classical
  refine ⟨fun p => atom (point 4) (y 2-y 5+y 6) p + atom (point 10) (1-y 0+y 1-y 2-y 3-y 6) p + atom (point 11) (-1+y 0+y 2+y 3) p + atom (point 24) (1-y 1-y 2) p + atom (point 36) (y 5-y 6) p + atom (point 99) (1-y 1-y 2-y 4+y 6) p + atom (point 115) (y 1-y 3+y 4-y 6) p + atom (point 122) (-1+y 2+y 3+y 6) p, ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, sum_atom, member4, member10, member11, member24, member36, member99, member115, member122]
    ring
  · intro i
    simp only [add_mul, Finset.sum_add_distrib, sum_weight, member4, member10, member11, member24, member36, member99, member115, member122]
    fin_cases i <;> norm_num [point, Nat.testBit] <;> ring
theorem hull_full (k : ℕ) : hull k rel = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨c,hs,hc⟩ := affine_coordinates (fun i => bit k (x i))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hs,hc⟩

theorem exact_negation : ¬ (
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 24, 25, 28, 29, 34, 35, 36, 37, 38, 42, 43, 44, 83, 84, 85, 89, 90, 91, 92, 93, 98, 99, 102, 103, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 4 rel = rel) := by
  change ¬ hull 4 rel = rel
  intro h
  apply member7
  rw [← h, hull_full]
  exact Finset.mem_univ _
end Affine4109
#print axioms Affine4109.sum_atom
#print axioms Affine4109.sum_weight
#print axioms Affine4109.member7
#print axioms Affine4109.member4
#print axioms Affine4109.member10
#print axioms Affine4109.member11
#print axioms Affine4109.member24
#print axioms Affine4109.member36
#print axioms Affine4109.member99
#print axioms Affine4109.member115
#print axioms Affine4109.member122
#print axioms Affine4109.affine_coordinates
#print axioms Affine4109.hull_full
#print axioms Affine4109.exact_negation
