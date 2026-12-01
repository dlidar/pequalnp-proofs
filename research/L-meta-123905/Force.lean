import Orientation
namespace PEqualNP.Outside.Table123905

def signMask (s : Bool) (w : Sig) : Nat :=
  if s then w.1 &&& (top ^^^ w.2) else w.2 &&& (top ^^^ w.1)

theorem signMask_spec (s : Bool) (w : Sig) (i : Fin 154) :
    (signMask s w).testBit i = true ↔ direction s i w := by
  cases s <;> simp only [signMask, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and,
    Nat.testBit_xor, testBit_top, i.isLt, decide_true, direction] <;>
    cases h₁ : w.1.testBit i <;> cases h₂ : w.2.testBit i <;> decide

theorem singles_perm {ws r : List Sig} {a : Sig} (h : (a,r) ∈ singles ws) : ws.Perm (a::r) := by
  induction ws generalizing r with
  | nil => simp [singles] at h
  | cons x xs ih =>
    simp only [singles, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨⟨u,l⟩,hp,hm⟩
    · exact .refl _
    · obtain ⟨rfl,rfl⟩ := hm
      exact ((ih hp).cons _).trans (.swap _ _ _)

def viableSigns (ws : List Sig) : Bool :=
  (singles ws).all fun (a,r) =>
    let z := cuts true r
    (signMask true a ||| z == top) || (signMask false a ||| z == top)

theorem signs_complete {k t : Nat} {ws : List Sig} (hn : ws.Nodup) (hv : ∀ w ∈ ws, valid w)
    (h : live k t ws.toFinset) (tight : ws.length + t = k+1) : viableSigns ws = true := by
  obtain ⟨s, hs⟩ := tight_orient h (by simpa [List.toFinset_card_of_nodup hn] using tight)
  apply List.all_eq_true.mpr
  rintro ⟨a,r⟩ hm
  have hp := singles_perm hm
  have hvr : ∀ w ∈ r, valid w := fun w hw => hv w (hp.mem_iff.mpr (List.mem_cons_of_mem _ hw))
  have hva := hv a (hp.mem_iff.mpr List.mem_cons_self)
  have hh : signMask (s a) a ||| cuts true r = top := by
    have hbound : bounded (signMask (s a) a) := by
      cases e : s a <;> first | exact bounded_and hva.1 | exact bounded_and hva.2
    apply nat_eq_of_testBit (bounded_or hbound (bounded_cuts hvr)) bounded_top
    · intro j hj
      obtain ⟨w,hw,hw'⟩ := hs ⟨j,hj⟩
      rw [Nat.testBit_or, testBit_top, decide_eq_true hj]
      apply (Bool.or_eq_true _ _).mpr
      rcases List.mem_cons.mp (hp.mem_iff.mp (List.mem_toFinset.mp hw)) with rfl | hw
      · exact Or.inl ((signMask_spec _ _ ⟨j,hj⟩).mpr hw')
      · apply Or.inr ((cuts_spec true r ⟨j,hj⟩).mpr ⟨w, hw, ?_⟩)
        simp only [differs, ite_true]
        rcases hw' with ⟨p,n⟩
        change w.1.testBit j ≠ w.2.testBit j
        rw [p,n]
        cases s w <;> decide
  change (signMask true a ||| cuts true r == top || (signMask false a ||| cuts true r == top)) = true
  cases e : s a <;> simp_all

end PEqualNP.Outside.Table123905
#print axioms PEqualNP.Outside.Table123905.signs_complete
