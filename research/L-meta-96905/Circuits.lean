import Profiles
namespace Inverter96905
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Witness96905
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def compiled (b : Fin 5 → Bool) : Circuit :=
  let i := ∑ j : Fin 5, if b j then 2 ^ j.val else 0
  (#[⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 8]⟩], 9⟩,
    ⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩,
    ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩,
    ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩,
    ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 6]⟩], 7⟩,
    ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩,
    ⟨[⟨.or, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 7]⟩], 8⟩,
    ⟨[⟨.or, [0, 2]⟩, ⟨.and, [4, 6]⟩], 7⟩,
    ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 6]⟩], 7⟩,
    ⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [6, 7]⟩], 8⟩,
    ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩,
    ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 6]⟩], 7⟩,
    ⟨[], 2⟩,
    ⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 6]⟩], 7⟩,
    ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 6]⟩], 7⟩,
    ⟨[⟨.and, [2, 3]⟩], 6⟩,
    ⟨[⟨.or, [2, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩,
    ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩,
    ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩,
    ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 7]⟩], 8⟩,
    ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩,
    ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩], 8⟩,
    ⟨[⟨.or, [2, 4]⟩, ⟨.and, [0, 6]⟩], 7⟩,
    ⟨[⟨.and, [0, 4]⟩], 6⟩,
    ⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩,
    ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 6]⟩], 7⟩,
    ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 7]⟩], 8⟩,
    ⟨[⟨.and, [1, 3]⟩], 6⟩,
    ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 6]⟩], 7⟩,
    ⟨[⟨.and, [1, 2]⟩], 6⟩,
    ⟨[⟨.and, [0, 2]⟩], 6⟩,
    ⟨[⟨.or, []⟩], 6⟩] : Array Circuit)[i]?.getD ⟨[],0⟩
def legal (g : Gate) : Bool :=
  ((match g.op with | .and | .or => true | _ => false) && decide (g.inputs.length ≤ 2))
theorem legal_iff (g : Gate) : legal g = true ↔
    g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  rcases g with ⟨op,xs⟩
  cases op <;> simp [legal]
theorem compiled_mono (b) : Monotone2 (compiled b) := by
  intro g hg
  apply (legal_iff g).mp
  have h := (show ∀ b, (compiled b).gates.all legal = true by decide +kernel) b
  exact List.all_eq_true.mp h g hg
theorem compiled_size : ∀ b, (compiled b).size ≤ 5 := by decide +kernel
theorem compiled_eval : ∀ b (x : Input), (compiled b).eval (List.ofFn x) = (choose b).val x := by decide +kernel
theorem circuit_repair (g : Input → Bool) (mg : Monotone g) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 5 ∧ Universal (fun x => f x = true)
      (fun x => g x = false) (fun x => C.eval (List.ofFn x) = true) := by
  let b : Fin 5 → Bool := fun k => g (a k)
  refine ⟨compiled b, compiled_mono b, compiled_size b, ?_⟩
  simpa only [compiled_eval] using chosen_repair g mg
end Inverter96905
#print axioms Inverter96905.legal_iff
#print axioms Inverter96905.compiled_mono
#print axioms Inverter96905.compiled_size
#print axioms Inverter96905.compiled_eval
#print axioms Inverter96905.circuit_repair
