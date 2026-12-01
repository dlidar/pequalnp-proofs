import Essential
import Lift
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace Research.Twins121893
def graph (x : Fin 8 → Bool) := (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 5 && x 7)
def smaller (x : Fin 7 → Bool) := (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6)
theorem merge_equation (x : Fin 8 → Bool) : graph x = smaller (merge x) := by
  change ((x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 5 && x 7)) = (((x 0 || x 1) && (x 3)) || ((x 0 || x 1) && (x 4)) || ((x 0 || x 1) && (x 5)) || ((x 2) && (x 5)) || ((x 3) && (x 5)) || ((x 0 || x 1) && (x 6)) || ((x 3) && (x 6)) || ((x 4) && (x 6)) || ((x 0 || x 1) && (x 7)) || ((x 2) && (x 7)) || ((x 4) && (x 7)) || ((x 5) && (x 7)))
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
def Budget {n : ℕ} (f : (Fin n → Bool) → Bool) (k limit : ℕ) : Prop :=
  ∃ C : Circuit, FanInTwo C ∧ C.size ≤ k ∧ C.gates.countP invGate ≤ limit ∧
    ∀ x, C.eval (List.ofFn x) = f x
theorem shift_budget (k limit : ℕ) : Budget graph (k+1) limit ↔ Budget smaller k limit := by
  constructor
  · rintro ⟨C,hf,hs,hn,he⟩
    have hA : C.eval A = false := he (fun i => decide (i.val = 3))
    have hB : C.eval B = true := he (fun i => decide (i.val = 1 ∨ i.val = 3))
    have hS : C.eval S = false := he (fun i => decide (i.val = 1))
    obtain ⟨R,hr,rs,rn,re⟩ := erase_essential C hf hA hB hS
    refine ⟨R,hr,by omega,by omega,?_⟩
    intro x
    let y : Fin 8 → Bool := ![x 0,false,x 1,x 2,x 3,x 4,x 5,x 6]
    have eq : merge y = x := by funext i; fin_cases i <;> simp [merge,y]
    rw [re,show pin x = List.ofFn y from rfl,he,merge_equation,eq]
  · rintro ⟨C,hf,hs,hn,he⟩
    refine ⟨lifted C,lift_fanin hf,by rw [lift_size]; omega,by rwa [lift_inverters],?_⟩
    intro x
    rw [lift_eval,he,merge_equation]
end Research.Twins121893
#print axioms Research.Twins121893.shift_budget
