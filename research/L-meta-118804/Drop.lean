import Elimination

namespace Research118804
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_1433.Elimination
open PEqualNP.Outside.L_meta_1433.Elimination.Readers

theorem drop_essential {n s : ℕ} (f : (Fin (n+1) → Bool) → Bool)
    (i : Fin (n+1)) (b : Bool) (hd : Dep f i)
    (hn : ∃ x y, f (Function.update x i b) ≠ f (Function.update y i b))
    (hc : HasCircuitSize (n+1) f s) : Drop f i b 1 s := by
  obtain ⟨gs,o,hcl,hlen,hev⟩ := clean_of _ _ _ (dep_nc hd) hc
  change ∀ x, vl gs x o = f x at hev
  have ho : o ≠ i.val := by
    intro eq
    obtain ⟨x,y,hxy⟩ := hn
    apply hxy
    rw [← hev, ← hev, eq, vl_input _ _ _ i.isLt, vl_input _ _ _ i.isLt]
    simp
  have hr : ∃ q, Reads gs q i := by
    by_contra! h
    obtain ⟨x,hx⟩ := hd
    apply hx
    rw [← hev, ← hev]
    apply agree_B gs hcl _ _ (fun a => a = i.val) (o+1) _ _ o (by omega) ho
    · intro j hj hji
      rw [vl_input _ _ _ hj, vl_input _ _ _ hj]
      exact Function.update_of_ne (fun eq => hji (congrArg Fin.val eq)) _ _
    · rintro q g hg _ _ ⟨a,ha,hai⟩ _
      exact False.elim (h q ⟨g,hg,hai ▸ ha⟩)
  obtain ⟨q,hq⟩ := hr
  have hs := save n f gs o hcl hev i b hn {q} (by
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst p
    exact rc_input b hq)
  exact hs.mono (by simp) hlen

end Research118804
#print axioms Research118804.drop_essential
