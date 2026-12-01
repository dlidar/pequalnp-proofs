import Mathlib
namespace Research118804
/-- Enumerate a Boolean truth table as individual masks, independent of the function-space Fintype instance. -/
theorem masks_cover {n : ℕ} (x : Fin n → Bool) :
    ∃ k : Fin (2^n), ∀ i, x i = k.val.testBit i.val := by
  induction n with
  | zero =>
    exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (fun i => x i.succ)
    let v := k.val * 2 + (x 0).toNat
    have hv : v < 2^(n+1) := by
      dsimp [v]
      rw [pow_succ]
      have := k.isLt
      cases x 0 <;> simp <;> omega
    refine ⟨⟨v,hv⟩, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change x 0 = v.testBit 0
      simp [v,Nat.testBit_zero,Bool.toNat]
      cases x 0 <;> simp
    · change x j.succ = v.testBit (j.val+1)
      rw [Nat.testBit_succ]
      have hh : v / 2 = k.val := by
        dsimp [v]
        cases x 0 <;> simp <;> omega
      rw [hh]
      exact hk j
end Research118804
