import Mathlib
import PEqualNP.Defs

namespace Research.Dec121893
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000
set_option maxHeartbeats 0
def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def pin (f : (Fin 8 → Bool) → Bool) (i : Fin 8) (x : Fin 8 → Bool) := f (Function.update x i false)
def mask (a : ℕ) (i : Fin 8) := a.testBit i.val
def circuit : Circuit := ⟨[
  ⟨.or, [0,1]⟩,
  ⟨.or, [8,4]⟩,
  ⟨.or, [8,2]⟩,
  ⟨.or, [8,5]⟩,
  ⟨.or, [4,5]⟩,
  ⟨.or, [9,3]⟩,
  ⟨.and, [10,12]⟩,
  ⟨.or, [14,3]⟩,
  ⟨.or, [10,12]⟩,
  ⟨.and, [11,15]⟩,
  ⟨.or, [17,7]⟩,
  ⟨.and, [16,18]⟩,
  ⟨.and, [13,6]⟩,
  ⟨.or, [20,19]⟩],21⟩
end Research.Dec121893
namespace Research.Dec121893
open PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
theorem edge_cases (x : Fin 8 → Bool) : target x = true ↔
    (x 0 = true ∧ x 3 = true) ∨ (x 1 = true ∧ x 3 = true) ∨ (x 0 = true ∧ x 4 = true) ∨ (x 1 = true ∧ x 4 = true) ∨ (x 0 = true ∧ x 5 = true) ∨ (x 1 = true ∧ x 5 = true) ∨ (x 2 = true ∧ x 5 = true) ∨ (x 3 = true ∧ x 5 = true) ∨ (x 0 = true ∧ x 6 = true) ∨ (x 1 = true ∧ x 6 = true) ∨ (x 3 = true ∧ x 6 = true) ∨ (x 4 = true ∧ x 6 = true) ∨ (x 0 = true ∧ x 7 = true) ∨ (x 1 = true ∧ x 7 = true) ∨ (x 2 = true ∧ x 7 = true) ∨ (x 4 = true ∧ x 7 = true) ∨ (x 5 = true ∧ x 7 = true) := by
  unfold target
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,ha,hb⟩
    change i < 17 at hi
    interval_cases i
    · apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      exact ⟨ha,hb⟩
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact ⟨0,by decide,ha,hb⟩
    · exact ⟨1,by decide,ha,hb⟩
    · exact ⟨2,by decide,ha,hb⟩
    · exact ⟨3,by decide,ha,hb⟩
    · exact ⟨4,by decide,ha,hb⟩
    · exact ⟨5,by decide,ha,hb⟩
    · exact ⟨6,by decide,ha,hb⟩
    · exact ⟨7,by decide,ha,hb⟩
    · exact ⟨8,by decide,ha,hb⟩
    · exact ⟨9,by decide,ha,hb⟩
    · exact ⟨10,by decide,ha,hb⟩
    · exact ⟨11,by decide,ha,hb⟩
    · exact ⟨12,by decide,ha,hb⟩
    · exact ⟨13,by decide,ha,hb⟩
    · exact ⟨14,by decide,ha,hb⟩
    · exact ⟨15,by decide,ha,hb⟩
    · exact ⟨16,by decide,ha,hb⟩
end Research.Dec121893
namespace Research.Dec121893
set_option maxRecDepth 16000
def fast (x : Fin 8 → Bool) := (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 5 && x 7)
theorem eval_fast (x : Fin 8 → Bool) : target x = fast x := by
  apply Bool.eq_iff_iff.mpr
  change target x = true ↔ fast x = true
  rw [edge_cases]
  simp only [fast, Bool.or_eq_true, Bool.and_eq_true, or_assoc]
end Research.Dec121893
#print axioms Research.Dec121893.eval_fast
namespace Research.Dec121893
open PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
def formula (x : Fin 8 → Bool) : Bool :=
  let w8 := GateOp.eval .or [(x 0),(x 1)]
  let w9 := GateOp.eval .or [w8,(x 4)]
  let w10 := GateOp.eval .or [w8,(x 2)]
  let w11 := GateOp.eval .or [w8,(x 5)]
  let w12 := GateOp.eval .or [(x 4),(x 5)]
  let w13 := GateOp.eval .or [w9,(x 3)]
  let w14 := GateOp.eval .and [w10,w12]
  let w15 := GateOp.eval .or [w14,(x 3)]
  let w16 := GateOp.eval .or [w10,w12]
  let w17 := GateOp.eval .and [w11,w15]
  let w18 := GateOp.eval .or [w17,(x 7)]
  let w19 := GateOp.eval .and [w16,w18]
  let w20 := GateOp.eval .and [w13,(x 6)]
  let w21 := GateOp.eval .or [w20,w19]
  w21

theorem circuit_formula (x : Fin 8 → Bool) : circuit.eval (List.ofFn x) = formula x := by
  let step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
  have start : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := rfl
  let v8 := GateOp.eval .or [x 0, x 1]
  have e8 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] ⟨.or, [0,1]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8] := rfl
  let v9 := GateOp.eval .or [v8, x 4]
  have e9 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8] ⟨.or, [8,4]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9] := rfl
  let v10 := GateOp.eval .or [v8, x 2]
  have e10 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9] ⟨.or, [8,2]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10] := rfl
  let v11 := GateOp.eval .or [v8, x 5]
  have e11 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10] ⟨.or, [8,5]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11] := rfl
  let v12 := GateOp.eval .or [x 4, x 5]
  have e12 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11] ⟨.or, [4,5]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12] := rfl
  let v13 := GateOp.eval .or [v9, x 3]
  have e13 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12] ⟨.or, [9,3]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13] := rfl
  let v14 := GateOp.eval .and [v10, v12]
  have e14 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13] ⟨.and, [10,12]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14] := rfl
  let v15 := GateOp.eval .or [v14, x 3]
  have e15 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14] ⟨.or, [14,3]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15] := rfl
  let v16 := GateOp.eval .or [v10, v12]
  have e16 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15] ⟨.or, [10,12]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15, v16] := rfl
  let v17 := GateOp.eval .and [v11, v15]
  have e17 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15, v16] ⟨.and, [11,15]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] := rfl
  let v18 := GateOp.eval .or [v17, x 7]
  have e18 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] ⟨.or, [17,7]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] := rfl
  let v19 := GateOp.eval .and [v16, v18]
  have e19 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] ⟨.and, [16,18]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19] := rfl
  let v20 := GateOp.eval .and [v13, x 6]
  have e20 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19] ⟨.and, [13,6]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20] := rfl
  let v21 := GateOp.eval .or [v20, v19]
  have e21 : step [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20] ⟨.or, [20,19]⟩ = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21] := rfl
  change (List.foldl step (List.ofFn x) [⟨.or, [0,1]⟩, ⟨.or, [8,4]⟩, ⟨.or, [8,2]⟩, ⟨.or, [8,5]⟩, ⟨.or, [4,5]⟩, ⟨.or, [9,3]⟩, ⟨.and, [10,12]⟩, ⟨.or, [14,3]⟩, ⟨.or, [10,12]⟩, ⟨.and, [11,15]⟩, ⟨.or, [17,7]⟩, ⟨.and, [16,18]⟩, ⟨.and, [13,6]⟩, ⟨.or, [20,19]⟩]).getD 21 false = _
  rewrite [start]
  rewrite [List.foldl_cons,e8]
  rewrite [List.foldl_cons,e9]
  rewrite [List.foldl_cons,e10]
  rewrite [List.foldl_cons,e11]
  rewrite [List.foldl_cons,e12]
  rewrite [List.foldl_cons,e13]
  rewrite [List.foldl_cons,e14]
  rewrite [List.foldl_cons,e15]
  rewrite [List.foldl_cons,e16]
  rewrite [List.foldl_cons,e17]
  rewrite [List.foldl_cons,e18]
  rewrite [List.foldl_cons,e19]
  rewrite [List.foldl_cons,e20]
  rewrite [List.foldl_cons,e21]
  rfl
end Research.Dec121893
#print axioms Research.Dec121893.circuit_formula
namespace Research.Dec121893
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
theorem witness (x : Fin 8 → Bool) : circuit.eval (List.ofFn x) = target x := by
  rw [circuit_formula, eval_fast]
  simp only [formula, fast, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    id_eq, Bool.and_true, Bool.or_false]
  generalize x 0 = b0
  generalize x 1 = b1
  generalize x 2 = b2
  generalize x 3 = b3
  generalize x 4 = b4
  generalize x 5 = b5
  generalize x 6 = b6
  generalize x 7 = b7
  revert b0 b1 b2 b3 b4 b5 b6 b7
  decide +kernel

theorem monotone : ∀ g ∈ circuit.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem size : circuit.gates.length = 14 := rfl
end Research.Dec121893
#print axioms Research.Dec121893.witness
#print axioms Research.Dec121893.monotone
#print axioms Research.Dec121893.size
