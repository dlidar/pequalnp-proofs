import PEqualNP.Defs
namespace Witness96905
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def f (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4276808928 * 2 ^ 32 + 4008241280) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def witness : Circuit := ⟨[
  ⟨.and, [2, 3]⟩,
  ⟨.or, [2, 3]⟩,
  ⟨.and, [0, 1]⟩,
  ⟨.and, [4, 7]⟩,
  ⟨.or, [8, 9]⟩,
  ⟨.or, [6, 10]⟩,
  ⟨.or, [5, 11]⟩,
  ⟨.and, [5, 6]⟩,
  ⟨.or, [0, 13]⟩,
  ⟨.and, [4, 14]⟩,
  ⟨.and, [0, 2]⟩,
  ⟨.or, [1, 16]⟩,
  ⟨.and, [7, 17]⟩,
  ⟨.or, [15, 18]⟩,
  ⟨.and, [12, 19]⟩], 20⟩
theorem upper : Monotone2 witness ∧ witness.size = 15 ∧
    ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = f x := by
  refine ⟨?_, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
theorem bounded : HasCircuitSize 6 f 15 := by
  refine ⟨witness, ?_, upper.2.1.le, upper.2.2⟩
  intro g hg
  obtain ⟨h, h'⟩ := upper.1 g hg
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h ⊢
  exact ⟨h.imp_right Or.inl, h'⟩
end Witness96905
#print axioms Witness96905.upper
#print axioms Witness96905.bounded
