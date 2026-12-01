import Mathlib
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace Table16133349
def circuit : Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [10, 17]⟩, ⟨.or, [9, 18]⟩, ⟨.not, [19]⟩], 20⟩
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133349 (5 * i.val + j.val)) C := by
  refine ⟨circuit, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp [circuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h : ∀ j : Fin 11, (NestedCover.gateAt circuit j.val).inputs.all (fun x => decide (x < 10+j.val)) = true := by decide +kernel
    intro j hj i hi
    exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j,hj⟩) i hi)
  · change ∀ i j : Fin 5, _
    decide +kernel
end Table16133349
#print axioms Table16133349.upper
