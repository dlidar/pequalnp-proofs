import Mathlib
import PEqualNP.Defs

namespace Research.Affine4871
open Finset
abbrev Point := Fin 7 → Bool
def pt (mask : ℕ) : Point := fun i => mask.testBit i.val
def bit (k : ℕ) (b : Bool) : ZMod k := if b then 1 else 0
def InHull (k : ℕ) (R : Finset Point) (x : Point) : Prop :=
  ∃ c : Point → ZMod k, (∑ z ∈ R, c z) = 1 ∧
    ∀ i, (∑ z ∈ R, c z * bit k (z i)) = bit k (x i)
noncomputable def hull (k : ℕ) (R : Finset Point) : Finset Point := by
  classical exact Finset.univ.filter (InHull k R)
def relation : Finset Point := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 24, 25, 33, 36, 41, 44, 57, 70, 83, 86, 91, 94, 102, 103, 113, 115, 117, 118, 119, 121, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
noncomputable def delta (k : ℕ) (z : Point) (a : ZMod k) (w : Point) : ZMod k := by
  classical exact if w = z then a else 0
theorem sum_delta (k : ℕ) (R : Finset Point) (z : Point) (hz : z ∈ R) (a : ZMod k) :
    (∑ w ∈ R, delta k z a w) = a := by
  classical
  simp [delta, hz]
theorem sum_weight (k : ℕ) (R : Finset Point) (z : Point) (hz : z ∈ R) (a : ZMod k) (i : Fin 7) :
    (∑ w ∈ R, delta k z a w * bit k (w i)) = a * bit k (z i) := by
  classical
  simp [delta, ite_mul, hz]
theorem member0 : pt 0 ∈ relation := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
theorem member1 : pt 1 ∈ relation := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
theorem member2 : pt 2 ∈ relation := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
theorem member4 : pt 4 ∈ relation := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
theorem member8 : pt 8 ∈ relation := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
theorem member24 : pt 24 ∈ relation := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
theorem member33 : pt 33 ∈ relation := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
theorem member70 : pt 70 ∈ relation := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
theorem missing5 : pt 5 ∉ relation := by
  intro h
  exact (by decide +kernel : ¬ _) (Finset.mem_filter.mp h).2

theorem basis_spans (k : ℕ) (R : Finset Point) (h0 : pt 0 ∈ R) (h1 : pt 1 ∈ R) (h2 : pt 2 ∈ R) (h4 : pt 4 ∈ R) (h8 : pt 8 ∈ R) (h24 : pt 24 ∈ R) (h33 : pt 33 ∈ R) (h70 : pt 70 ∈ R) (x : Point) :
    InHull k R x := by
  classical
  let v (i : Fin 7) := bit k (x i)
  let a1 : ZMod k := v 0 - v 5
  let a2 : ZMod k := v 1 - v 6
  let a4 : ZMod k := v 2 - v 6
  let a8 : ZMod k := v 3 - v 4
  let a24 : ZMod k := v 4
  let a33 : ZMod k := v 5
  let a70 : ZMod k := v 6
  let a0 : ZMod k := 1 - (a1 + a2 + a4 + a8 + a24 + a33 + a70)
  refine ⟨fun w => delta k (pt 0) a0 w + delta k (pt 1) a1 w + delta k (pt 2) a2 w + delta k (pt 4) a4 w + delta k (pt 8) a8 w + delta k (pt 24) a24 w + delta k (pt 33) a33 w + delta k (pt 70) a70 w, ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, sum_delta k R _ h0, sum_delta k R _ h1, sum_delta k R _ h2, sum_delta k R _ h4, sum_delta k R _ h8, sum_delta k R _ h24, sum_delta k R _ h33, sum_delta k R _ h70]
    dsimp only [a0]
    ring
  · intro i
    simp only [add_mul, Finset.sum_add_distrib, sum_weight k R _ h0, sum_weight k R _ h1, sum_weight k R _ h2, sum_weight k R _ h4, sum_weight k R _ h8, sum_weight k R _ h24, sum_weight k R _ h33, sum_weight k R _ h70]
    change _ = v i
    fin_cases i
    · change a0 * 0 + a1 * 1 + a2 * 0 + a4 * 0 + a8 * 0 + a24 * 0 + a33 * 1 + a70 * 0 = v 0
      dsimp only [a0, a1, a2, a4, a8, a24, a33, a70]
      ring
    · change a0 * 0 + a1 * 0 + a2 * 1 + a4 * 0 + a8 * 0 + a24 * 0 + a33 * 0 + a70 * 1 = v 1
      dsimp only [a0, a1, a2, a4, a8, a24, a33, a70]
      ring
    · change a0 * 0 + a1 * 0 + a2 * 0 + a4 * 1 + a8 * 0 + a24 * 0 + a33 * 0 + a70 * 1 = v 2
      dsimp only [a0, a1, a2, a4, a8, a24, a33, a70]
      ring
    · change a0 * 0 + a1 * 0 + a2 * 0 + a4 * 0 + a8 * 1 + a24 * 1 + a33 * 0 + a70 * 0 = v 3
      dsimp only [a0, a1, a2, a4, a8, a24, a33, a70]
      ring
    · change a0 * 0 + a1 * 0 + a2 * 0 + a4 * 0 + a8 * 0 + a24 * 1 + a33 * 0 + a70 * 0 = v 4
      dsimp only [a0, a1, a2, a4, a8, a24, a33, a70]
      ring
    · change a0 * 0 + a1 * 0 + a2 * 0 + a4 * 0 + a8 * 0 + a24 * 0 + a33 * 1 + a70 * 0 = v 5
      dsimp only [a0, a1, a2, a4, a8, a24, a33, a70]
      ring
    · change a0 * 0 + a1 * 0 + a2 * 0 + a4 * 0 + a8 * 0 + a24 * 0 + a33 * 0 + a70 * 1 = v 6
      dsimp only [a0, a1, a2, a4, a8, a24, a33, a70]
      ring
theorem relation_fills_cube (k : ℕ) : hull k relation = Finset.univ := by
  classical
  ext x
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact basis_spans k relation member0 member1 member2 member4 member8 member24 member33 member70 x
theorem strict_all_moduli (k : ℕ) : relation ≠ hull k relation := by
  intro h
  apply missing5
  rw [h, relation_fills_cube]
  exact Finset.mem_univ _
theorem exact_negation : ¬ (
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 24, 25, 33, 36, 41, 44, 57, 70, 83, 86, 91, 94, 102, 103, 113, 115, 117, 118, 119, 121, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := strict_all_moduli 2
end Research.Affine4871
#print axioms Research.Affine4871.basis_spans
#print axioms Research.Affine4871.relation_fills_cube
#print axioms Research.Affine4871.strict_all_moduli
#print axioms Research.Affine4871.exact_negation
