import Drop
import Four
import Symbolic
namespace Research118804
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_1433
open PEqualNP.Outside.L_meta_1433.Elimination
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private def a1 := pin fast 1
private def a2 := pin a1 5
private def a3 := pin a2 2
private def a4 := pin a3 3
private def π : Fin 8 → Fin 4 := ![0,0,0,0,1,0,2,3]
theorem step1 (s : ℕ) (hc : HasCircuitSize 8 fast s) : ∃ t, t + 1 ≤ s ∧ HasCircuitSize 8 a1 t :=
  drop_essential (n := 7) (s := s) fast 1 false
    ⟨mask 16, by decide +kernel⟩ ⟨mask 0, mask 255, by decide +kernel⟩ hc
theorem step2 (s : ℕ) (hc : HasCircuitSize 8 a1 s) : ∃ t, t + 1 ≤ s ∧ HasCircuitSize 8 a2 t :=
  drop_essential (n := 7) (s := s) a1 5 false
    ⟨mask 1, by decide +kernel⟩ ⟨mask 0, mask 255, by decide +kernel⟩ hc
theorem step3 (s : ℕ) (hc : HasCircuitSize 8 a2 s) : ∃ t, t + 1 ≤ s ∧ HasCircuitSize 8 a3 t :=
  drop_essential (n := 7) (s := s) a2 2 false
    ⟨mask 64, by decide +kernel⟩ ⟨mask 0, mask 255, by decide +kernel⟩ hc
theorem step4 (s : ℕ) (hc : HasCircuitSize 8 a3 s) : ∃ t, t + 1 ≤ s ∧ HasCircuitSize 8 a4 t :=
  drop_essential (n := 7) (s := s) a3 3 false
    ⟨mask 128, by decide +kernel⟩ ⟨mask 0, mask 255, by decide +kernel⟩ hc
theorem restricted_clique : (fun x => a4 (x ∘ π)) = Live.targetFour 0xfee8 := by
  funext x
  obtain ⟨m,hm⟩ := masks_cover x
  rw [funext hm]
  fin_cases m <;> rfl

theorem fast_lower (s : ℕ) (h : HasCircuitSize 8 fast s) : 11 ≤ s := by
  obtain ⟨s1,l1,h1⟩ := step1 s h
  obtain ⟨s2,l2,h2⟩ := step2 s1 h1
  obtain ⟨s3,l3,h3⟩ := step3 s2 h2
  obtain ⟨s4,l4,h4⟩ := step4 s3 h3
  have hsmall := PermInputs.relabel_size π a4 s4 h4
  rw [restricted_clique] at hsmall
  have hk := Live.fourLower2 s4 hsmall
  omega
theorem lower (s : ℕ) (h : HasCircuitSize 8 target s) : 11 ≤ s := by
  rw [show target = fast from funext eval_fast] at h
  exact fast_lower s h
end Research118804
#print axioms Research118804.lower
