import Target
namespace Research118804
open PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
theorem edge_cases (x : Fin 8 → Bool) : target x = true ↔
    (x 0 = true ∧ x 4 = true) ∨ (x 1 = true ∧ x 4 = true) ∨ (x 0 = true ∧ x 5 = true) ∨ (x 1 = true ∧ x 5 = true) ∨ (x 0 = true ∧ x 6 = true) ∨ (x 1 = true ∧ x 6 = true) ∨ (x 2 = true ∧ x 6 = true) ∨ (x 4 = true ∧ x 6 = true) ∨ (x 5 = true ∧ x 6 = true) ∨ (x 0 = true ∧ x 7 = true) ∨ (x 1 = true ∧ x 7 = true) ∨ (x 3 = true ∧ x 7 = true) ∨ (x 4 = true ∧ x 7 = true) ∨ (x 5 = true ∧ x 7 = true) ∨ (x 6 = true ∧ x 7 = true) := by
  unfold target
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,ha,hb⟩
    change i < 15 at hi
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
      exact ⟨ha,hb⟩
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩)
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
end Research118804
#print axioms Research118804.edge_cases
