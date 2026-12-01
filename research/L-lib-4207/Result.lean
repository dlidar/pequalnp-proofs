import Mathlib
import PEqualNP.Defs

namespace Affine4207
abbrev V := Fin 7 → Bool
def point (m : ℕ) (i : Fin 7) : Bool := m.testBit i.val
def rel : Finset V := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 18, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 45, 49, 50, 51, 52, 54, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 82, 84, 86, 89, 91, 93, 98, 100, 102, 105, 107, 109, 113, 114, 115, 116, 118, 121, 123, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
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

theorem member0 : ¬ point 0 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member36 : point 36 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member43 : point 43 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member60 : point 60 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member66 : point 66 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member68 : point 68 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member76 : point 76 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member89 : point 89 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member107 : point 107 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
/-- These members give affine coordinates over any commutative ring. -/
theorem affine_coordinates {A : Type} [CommRing A] (y : Fin 7 → A) :
    ∃ c : V → A, (∑ p ∈ rel, c p) = 1 ∧
      ∀ i : Fin 7, (∑ p ∈ rel, c p * (if p i then 1 else 0)) = y i := by
  classical
  refine ⟨fun p => atom (point 36) (2-y 0-2*y 1-2*y 2-y 4+y 5) p + atom (point 43) (y 0+y 1+y 2-y 5-y 6) p + atom (point 60) (-1+y 1+y 2+y 4) p + atom (point 66) (1-y 0-y 2) p + atom (point 68) (-2+2*y 0+2*y 1+3*y 2-y 3+y 4-y 5) p + atom (point 76) (1-y 0-y 1-y 2+y 3-y 4) p + atom (point 89) (1-y 1-y 2) p + atom (point 107) (-1+y 5+y 6) p, ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, sum_atom, member36, member43, member60, member66, member68, member76, member89, member107]
    ring
  · intro i
    simp only [add_mul, Finset.sum_add_distrib, sum_weight, member36, member43, member60, member66, member68, member76, member89, member107]
    fin_cases i <;> norm_num [point, Nat.testBit] <;> ring
theorem hull_full (k : ℕ) : hull k rel = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨c,hs,hc⟩ := affine_coordinates (fun i => bit k (x i))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hs,hc⟩

theorem exact_negation : ¬ (
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 18, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 45, 49, 50, 51, 52, 54, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 82, 84, 86, 89, 91, 93, 98, 100, 102, 105, 107, 109, 113, 114, 115, 116, 118, 121, 123, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 2 rel = rel) := by
  change ¬ hull 2 rel = rel
  intro h
  apply member0
  rw [← h, hull_full]
  exact Finset.mem_univ _
end Affine4207
#print axioms Affine4207.sum_atom
#print axioms Affine4207.sum_weight
#print axioms Affine4207.member0
#print axioms Affine4207.member36
#print axioms Affine4207.member43
#print axioms Affine4207.member60
#print axioms Affine4207.member66
#print axioms Affine4207.member68
#print axioms Affine4207.member76
#print axioms Affine4207.member89
#print axioms Affine4207.member107
#print axioms Affine4207.affine_coordinates
#print axioms Affine4207.hull_full
#print axioms Affine4207.exact_negation
