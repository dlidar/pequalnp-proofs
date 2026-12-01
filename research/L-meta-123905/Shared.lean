import Mathlib
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace Shared16133349
def circuit : Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [14, 17]⟩, ⟨.not, [18]⟩, ⟨.and, [16, 19]⟩], 20⟩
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
theorem gate_profile : circuit.gates.length = 11 ∧ (circuit.gates.filter (fun g => match g.op with | .not => true | _ => false)).length = 1 := by decide
end Shared16133349
#print axioms Shared16133349.upper
#print axioms Shared16133349.gate_profile
