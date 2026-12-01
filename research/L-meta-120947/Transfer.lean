import Quotient
import L_meta_120946

namespace Research.Quotient120947
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_120946
set_option maxRecDepth 3000 in
theorem merged_target : ∀ x : Fin 8 → Bool, target (merge x) = f x := by decide +kernel

theorem with_inverter {C : Circuit} (fan : FanInTwo C) (inv : ∃ g ∈ C.gates, g.op = .not)
    (correct : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = f x) : 14 ≤ C.size := by
  by_contra h
  by_cases small : C.size < 13
  · exact iroot C.size small (bridge C fan correct)
  · have size : C.gates.length = 13 := by have hs : C.size = C.gates.length := rfl; omega
    rcases bridge_not C.gates C.output fan inv correct with hsol | ⟨t, ht, S, hS, hl⟩
    · exact iroot _ (by omega) hsol
    · rw [size] at hl
      exact iroot_pos ht hS hl

theorem quotient_lower {D : Circuit} (fan : FanInTwo D)
    (correct : ∀ x : Fin 7 → Bool, D.eval (List.ofFn x) = target x) : 12 ≤ D.size := by
  have eval : ∀ y : Fin 8 → Bool, (lifted D).eval (List.ofFn y) = f y :=
    fun y => (lift_eval D y).trans ((correct _).trans (merged_target y))
  by_contra h
  exact iroot _ (by rw [lift_size]; omega) (bridge _ (lift_fanin fan) eval)

theorem quotient_with_inverter {D : Circuit} (fan : FanInTwo D) (inv : ∃ g ∈ D.gates, g.op = .not)
    (correct : ∀ x : Fin 7 → Bool, D.eval (List.ofFn x) = target x) : 13 ≤ D.size := by
  obtain ⟨g,hg,op⟩ := inv
  have hit : remap g ∈ (lifted D).gates := List.mem_cons_of_mem _ (List.mem_map_of_mem hg)
  have ge := with_inverter (lift_fanin fan) ⟨remap g,hit,op⟩
    (fun y => (lift_eval D y).trans ((correct _).trans (merged_target y)))
  rw [lift_size] at ge
  omega
end Research.Quotient120947
#print axioms Research.Quotient120947.quotient_with_inverter
#print axioms Research.Quotient120947.quotient_lower
