import Mathlib
import PEqualNP.Defs
namespace Research.SixUpper122327
open PEqualNP.CircuitLowerBounds
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def circuit : Circuit := ⟨[
  ⟨.and, [2, 3]⟩,
  ⟨.or, [6, 4]⟩,
  ⟨.or, [2, 3]⟩,
  ⟨.or, [8, 7]⟩,
  ⟨.or, [8, 5]⟩,
  ⟨.or, [7, 1]⟩,
  ⟨.and, [11, 10]⟩,
  ⟨.or, [5, 0]⟩,
  ⟨.and, [9, 13]⟩,
  ⟨.or, [12, 14]⟩], 15⟩

def edgeTest (x : Fin 6 → Bool) : Bool :=
  (x 0 && x 2) || (x 1 && x 2) || (x 0 && x 3) || (x 1 && x 3) || (x 2 && x 3) || (x 0 && x 4) || (x 2 && x 4) || (x 3 && x 4) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 4 && x 5)

def formula (x : Fin 6 → Bool) : Bool :=
  let w6 := GateOp.eval .and [x 2, x 3]
  let w7 := GateOp.eval .or [w6, x 4]
  let w8 := GateOp.eval .or [x 2, x 3]
  let w9 := GateOp.eval .or [w8, w7]
  let w10 := GateOp.eval .or [w8, x 5]
  let w11 := GateOp.eval .or [w7, x 1]
  let w12 := GateOp.eval .and [w11, w10]
  let w13 := GateOp.eval .or [x 5, x 0]
  let w14 := GateOp.eval .and [w9, w13]
  let w15 := GateOp.eval .or [w12, w14]
  w15

theorem eval_eq (x : Fin 6 → Bool) : circuit.eval (List.ofFn x) = formula x := rfl
theorem correct (x : Fin 6 → Bool) : circuit.eval (List.ofFn x) = edgeTest x := by
  rw [eval_eq]
  simp only [formula, edgeTest, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.and_true, Bool.or_false]
  generalize x 0 = b0
  generalize x 1 = b1
  generalize x 2 = b2
  generalize x 3 = b3
  generalize x 4 = b4
  generalize x 5 = b5
  revert b0 b1 b2 b3 b4 b5
  decide +kernel
theorem ten : circuit.gates.length = 10 := rfl
theorem binary : ∀ g ∈ circuit.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2 := by
  intro g h
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end Research.SixUpper122327
#print axioms Research.SixUpper122327.eval_eq
#print axioms Research.SixUpper122327.correct
#print axioms Research.SixUpper122327.ten
#print axioms Research.SixUpper122327.binary
