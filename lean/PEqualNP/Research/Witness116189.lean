import PEqualNP.Defs
import PEqualNP.Defs.Represents

namespace Research116189
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.or, [2, 3]⟩,
  ⟨.or, [1, 10]⟩,
  ⟨.and, [5, 11]⟩,
  ⟨.and, [6, 10]⟩,
  ⟨.or, [0, 1]⟩,
  ⟨.or, [14, 2]⟩,
  ⟨.and, [7, 15]⟩,
  ⟨.and, [8, 3]⟩,
  ⟨.and, [9, 4]⟩,
  ⟨.or, [12, 13]⟩,
  ⟨.or, [19, 16]⟩,
  ⟨.or, [20, 17]⟩,
  ⟨.or, [21, 18]⟩], 22⟩

theorem counterexample : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144996 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 13 at hj
    interval_cases j <;> simp [NestedCover.gateAt, witness]

end Research116189
#print axioms Research116189.counterexample
