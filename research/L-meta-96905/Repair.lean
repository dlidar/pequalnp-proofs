import PEqualNP.Defs

namespace Inverter96905

variable {α : Type*} [Preorder α]

/-- All monotone uses of an additional signal consistent with the required output. -/
def Universal (F s r : α → Prop) : Prop :=
  ∀ D : α → Prop → Prop,
    (∀ {x y u v}, x ≤ y → (u → v) → D x u → D y v) →
    (∀ x, D x (s x) ↔ F x) → ∀ x, D x (r x) ↔ F x

/-- Interpolation on the ordered sample set, allowing arbitrary shared monotone decoders. -/
theorem universal_iff {F s r : α → Prop} (mono : Monotone F) :
    Universal F s r ↔
      (∀ x, F x → ∃ a, a ≤ x ∧ F a ∧ (s a → r x)) ∧
      (∀ x, ¬ F x → ∃ b, x ≤ b ∧ ¬ F b ∧ (r x → s b)) := by
  classical
  let lo : α → Prop → Prop := fun x u => ∃ a, a ≤ x ∧ F a ∧ (s a → u)
  let hi : α → Prop → Prop := fun x u => ∀ b, x ≤ b → (u → s b) → F b
  constructor
  · intro h
    have l := h lo (by rintro x y u v xy uv ⟨a, ax, fa, au⟩; exact ⟨a, le_trans ax xy, fa, uv ∘ au⟩)
      (by intro x; constructor
          · rintro ⟨a, ax, fa, _⟩; exact mono ax fa
          · exact fun fx => ⟨x, le_rfl, fx, id⟩)
    have k := h hi (by intro x y u v xy uv hx b yb vb; exact hx b (le_trans xy yb) (vb ∘ uv))
      (by intro x; constructor
          · exact fun hx => hx x le_rfl id
          · exact fun fx b xb _ => mono xb fx)
    refine ⟨fun x => (l x).mpr, ?_⟩
    intro x nx
    by_contra! hh
    apply nx
    apply (k x).mp
    intro b xb rb
    by_contra nb
    exact (hh b xb nb).2 (rb (hh b xb nb).1)
  · rintro ⟨l,k⟩ D m he x
    constructor
    · intro dr
      by_contra nx
      obtain ⟨b,xb,nb,rb⟩ := k x nx
      exact nb ((he b).mp (m xb rb dr))
    · intro fx
      obtain ⟨a,ax,fa,ar⟩ := l x fx
      exact m ax ar ((he a).mpr fa)

/-- A monotone replacement can be priced using just the minimal positives and maximal negatives. -/
theorem boundary_iff {F s r P N : α → Prop} (mono : Monotone F) (mr : Monotone r)
    (pc : ∀ x, F x → ∃ a, P a ∧ a ≤ x)
    (nc : ∀ x, ¬ F x → ∃ b, N b ∧ x ≤ b)
    (pm : ∀ a, P a → F a ∧ ∀ b, b ≤ a → F b → b = a)
    (nm : ∀ b, N b → ¬ F b ∧ ∀ a, b ≤ a → ¬ F a → a = b) :
    Universal F s r ↔
      (∀ a, P a → s a → r a) ∧ (∀ b, N b → r b → s b) := by
  rw [universal_iff mono]
  constructor
  · rintro ⟨l,k⟩
    constructor
    · intro a pa
      obtain ⟨b, ba, fb, imp⟩ := l a (pm a pa).1
      simpa only [(pm a pa).2 b ba fb] using imp
    · intro b nb
      obtain ⟨a, ba, fa, imp⟩ := k b (nm b nb).1
      simpa only [(nm b nb).2 a ba fa] using imp
  · rintro ⟨l,k⟩
    constructor
    · intro x fx
      obtain ⟨a,pa,ax⟩ := pc x fx
      exact ⟨a,ax,(pm a pa).1,fun sa => mr ax (l a pa sa)⟩
    · intro x nx
      obtain ⟨b,nb,xb⟩ := nc x nx
      exact ⟨b,xb,(nm b nb).1,fun rx => k b nb (mr xb rx)⟩

end Inverter96905

#print axioms Inverter96905.universal_iff
#print axioms Inverter96905.boundary_iff
