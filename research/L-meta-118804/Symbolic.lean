import Edges
namespace Research118804
set_option maxRecDepth 16000
def fast (x : Fin 8 → Bool) := (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 4 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
theorem eval_fast (x : Fin 8 → Bool) : target x = fast x := by
  apply Bool.eq_iff_iff.mpr
  change target x = true ↔ fast x = true
  rw [edge_cases]
  simp only [fast, Bool.or_eq_true, Bool.and_eq_true, or_assoc]
end Research118804
#print axioms Research118804.eval_fast
