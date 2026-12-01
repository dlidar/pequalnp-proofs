import Mathlib

namespace PEqualNP.Outside.L_lib_3916
abbrev V := Fin 6 → Bool
def point (m : ℕ) (i : Fin 6) : Bool := m.testBit i.val
def rel : Finset V := Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60} : Finset Nat) ↔ (0 : Nat) = 1))
def bit (k : ℕ) (b : Bool) : ZMod k := if b then 1 else 0
def InHull (k : ℕ) (S : Finset V) (x : V) :=
  ∃ c : V → ZMod k, (∑ p ∈ S, c p) = 1 ∧ ∀ i, (∑ p ∈ S, c p * bit k (p i)) = bit k (x i)
noncomputable def hull (k : ℕ) (S : Finset V) : Finset V :=
  @Finset.filter V (fun x => InHull k S x) (fun x => Classical.propDecidable (InHull k S x)) Finset.univ

def atom {A : Type} [Zero A] (a : V) (v : A) (p : V) : A := if a = p then v else 0

theorem sum_atom {A : Type} [CommRing A] (S : Finset V) (a : V) (v : A) (ha : a ∈ S) :
    (∑ p ∈ S, atom a v p) = v := by
  classical
  simp [atom, ha]

theorem sum_weight {A : Type} [CommRing A] (S : Finset V) (a : V) (v : A) (g : V → A) (ha : a ∈ S) :
    (∑ p ∈ S, atom a v p * g p) = v * g a := by
  classical
  simp [atom, ite_mul, ha]

theorem mem0 : point 0 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem mem1 : point 1 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem mem2 : point 2 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel
theorem mem3 : ¬ point 3 ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel

theorem missing_in_hull (k : ℕ) : point 3 ∈ hull k rel := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, fun p => atom (point 1) (1 : ZMod k) p + atom (point 2) 1 p - atom (point 0) 1 p, ?_, ?_⟩
  · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_atom, mem1, mem2, mem0]
    ring
  · intro i
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_weight, mem1, mem2, mem0, one_mul]
    fin_cases i <;> norm_num [point, bit, Nat.testBit]

end PEqualNP.Outside.L_lib_3916

theorem PEqualNP.Outside.L_lib_3916 :
    ¬ (let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel) := by
  change ¬ PEqualNP.Outside.L_lib_3916.hull 3 PEqualNP.Outside.L_lib_3916.rel = PEqualNP.Outside.L_lib_3916.rel
  intro h
  exact PEqualNP.Outside.L_lib_3916.mem3 (h ▸ PEqualNP.Outside.L_lib_3916.missing_in_hull 3)
