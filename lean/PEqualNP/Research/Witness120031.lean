import PEqualNP.Defs
import PEqualNP.Defs.Represents

namespace Research120031
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.not, [4]⟩,
  ⟨.and, [10, 6]⟩,
  ⟨.not, [9]⟩,
  ⟨.and, [3, 12]⟩,
  ⟨.or, [5, 9]⟩,
  ⟨.and, [4, 14]⟩,
  ⟨.or, [11, 13]⟩,
  ⟨.or, [15, 16]⟩], 17⟩

theorem counterexample : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18319426 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 8 at hj
    interval_cases j <;> simp [NestedCover.gateAt, witness]

end Research120031
#print axioms Research120031.counterexample
