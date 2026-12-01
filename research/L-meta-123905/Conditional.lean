import Framework
import Witness
namespace Table123905Test
theorem conditional (h : PEqualNP.Outside.Table123905.Ban 10 PEqualNP.Outside.Table123905.starts) :
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133349 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133349 (5 * i.val + j.val)) C →
  11 ≤ C.size) := by
  refine ⟨Table16133349.upper, ?_⟩
  intro C hg _ hr
  exact PEqualNP.Outside.Table123905.lower_from_ban h C hg hr
end Table123905Test
#print axioms Table123905Test.conditional
