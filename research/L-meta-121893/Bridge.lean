import Shift
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace Research.Twins121893
theorem inv_iff (g : Gate) : invGate g = true ↔ g.op = GateOp.not := by
  cases g with | mk op xs => cases op <;> simp [invGate,isInv]
theorem single_iff (gs : List Gate) :
    gs.countP invGate ≤ 1 ↔ ∀ i j : Fin gs.length,
      (gs.get i).op = .not → (gs.get j).op = .not → i = j := by
  let S := Finset.univ.filter (fun i : Fin gs.length => invGate (gs.get i))
  have card : gs.countP invGate = S.card := by
    simpa [S] using List.countP_ofFn (fun i : Fin gs.length => gs.get i) invGate
  rw [card, Finset.card_le_one]
  simp [S,inv_iff]
  tauto
theorem mono_iff (C : Circuit) :
    Monotone2 C ↔ FanInTwo C ∧ C.gates.countP invGate ≤ 0 := by
  constructor
  · intro h
    constructor
    · intro g hg
      obtain ⟨op,len⟩ := h g hg
      exact ⟨op.elim Or.inl (fun x => Or.inr (Or.inl x)),len⟩
    · by_contra! pos
      obtain ⟨g,hg,hi⟩ := List.countP_pos_iff.mp pos
      have inv := (inv_iff g).mp hi
      rcases (h g hg).1 with and|orr <;> simp_all
  · rintro ⟨h,z⟩ g hg
    obtain ⟨op,len⟩ := h g hg
    refine ⟨?_,len⟩
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    rcases op with a|b|c
    · exact .inl a
    · exact .inr b
    · have p : 0 < C.gates.countP invGate := List.countP_pos_iff.mpr
        ⟨g,hg,(inv_iff g).mpr c⟩
      omega

def Saving {n : ℕ} (f : (Fin n → Bool) → Bool) := ∃ k, Budget f k 1 ∧ ¬ Budget f k 0
theorem no_zero (b : ℕ) : ¬ Budget graph 0 b := by
  rintro ⟨C,hf,hs,hn,he⟩
  have A' : C.eval A = false := he (fun i => decide (i.val = 3))
  have B' : C.eval B = true := he (fun i => decide (i.val = 1 ∨ i.val = 3))
  have S' : C.eval S = false := he (fun i => decide (i.val = 1))
  obtain ⟨R,_,bd,_⟩ := erase_essential C hf A' B' S'
  omega
theorem saving_iff : Saving graph ↔ Saving smaller := by
  constructor
  · rintro ⟨k,h,lo⟩
    cases k with
    | zero => exact False.elim (no_zero _ h)
    | succ k => exact ⟨k,(shift_budget k 1).mp h,fun v => lo ((shift_budget k 0).mpr v)⟩
  · rintro ⟨k,h,lo⟩
    exact ⟨k+1,(shift_budget k 1).mpr h,fun v => lo ((shift_budget k 0).mp v)⟩
end Research.Twins121893
#print axioms Research.Twins121893.saving_iff
