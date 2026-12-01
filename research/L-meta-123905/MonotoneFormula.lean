import Mathlib
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace MonotoneFormula
def circuit : Circuit := ⟨[⟨.and, [1, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 18]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [12, 21]⟩, ⟨.or, [10, 22]⟩], 23⟩
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133349 (5 * i.val + j.val)) C := by
  refine ⟨circuit, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp [circuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h : ∀ j : Fin 14, (NestedCover.gateAt circuit j.val).inputs.all (fun x => decide (x < 10+j.val)) = true := by decide +kernel
    intro j hj i hi
    exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j,hj⟩) i hi)
  · change ∀ i j : Fin 5, _
    decide +kernel
end MonotoneFormula
#print axioms MonotoneFormula.upper
