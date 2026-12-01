import Mathlib
import PEqualNP.Defs

namespace Affine3911
abbrev V := Fin 6 → Bool
def point (m : ℕ) (i : Fin 6) : Bool := m.testBit i.val
def rel : Finset V := Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 6, 9, 10, 11, 14, 49, 52, 53, 54, 57, 60, 61, 62, 63} : Finset Nat) ↔ (0 : Nat) = 1))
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
theorem member7 : point 7 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member13 : point 13 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member19 : point 19 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member29 : point 29 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member34 : point 34 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member46 : point 46 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
theorem member47 : point 47 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  decide +kernel
/-- Seven members give affine coordinates over any commutative ring. -/
theorem affine_coordinates {A : Type} [CommRing A] (y : Fin 6 → A) :
    ∃ c : V → A, (∑ p ∈ rel, c p) = 1 ∧
      ∀ i : Fin 6, (∑ p ∈ rel, c p * (if p i then 1 else 0)) = y i := by
  classical
  refine ⟨fun p => atom (point 7) (y 2-y 3) p + atom (point 13) (1-y 2+y 3-y 4-y 5) p + atom (point 19) (y 1-y 2+y 3-y 5) p + atom (point 29) (-y 1+y 2-y 3+y 4+y 5) p + atom (point 34) (1-y 1-y 3+y 5) p + atom (point 46) (-y 0+y 1+y 3-y 5) p + atom (point 47) (-1+y 0+y 5) p, ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, sum_atom, member7, member13, member19, member29, member34, member46, member47]
    ring
  · intro i
    simp only [add_mul, Finset.sum_add_distrib, sum_weight, member7, member13, member19, member29, member34, member46, member47]
    fin_cases i <;> norm_num [point, Nat.testBit] <;> ring
theorem hull_full (k : ℕ) : hull k rel = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨c,hs,hc⟩ := affine_coordinates (fun i => bit k (x i))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hs,hc⟩

theorem exact_negation : ¬ (
    let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 6, 9, 10, 11, 14, 49, 52, 53, 54, 57, 60, 61, 62, 63} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 4 rel = rel) := by
  change ¬ hull 4 rel = rel
  intro h
  apply member0
  rw [← h, hull_full]
  exact Finset.mem_univ _
end Affine3911
#print axioms Affine3911.sum_atom
#print axioms Affine3911.sum_weight
#print axioms Affine3911.member0
#print axioms Affine3911.member7
#print axioms Affine3911.member13
#print axioms Affine3911.member19
#print axioms Affine3911.member29
#print axioms Affine3911.member34
#print axioms Affine3911.member46
#print axioms Affine3911.member47
#print axioms Affine3911.affine_coordinates
#print axioms Affine3911.hull_full
#print axioms Affine3911.exact_negation
