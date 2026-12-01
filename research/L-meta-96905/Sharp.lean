import Prices0
import Prices1
import Prices2
import Prices3
import Prices4
import Prices5
import Prices6
import Prices7
import Prices8
import Prices9
import Prices10
import Prices11
import Prices12
import Prices13
import Prices14
import Prices15
namespace Inverter96905
open Witness96905
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
theorem meet_price : ∀ a b, price (a &&& b) ≤ price a + price b + 1 := by
  have parts : ∀ (k : Fin 16) (i : Fin 8) (b : BitVec 7), let a := BitVec.ofNat 7 (8*k.val+i.val); price (a &&& b) ≤ price a + price b + 1 := by
    intro k
    fin_cases k
    · exact meet0
    · exact meet1
    · exact meet2
    · exact meet3
    · exact meet4
    · exact meet5
    · exact meet6
    · exact meet7
    · exact meet8
    · exact meet9
    · exact meet10
    · exact meet11
    · exact meet12
    · exact meet13
    · exact meet14
    · exact meet15
  intro a b
  let k : Fin 16 := ⟨a.toNat / 8, by have := a.isLt; omega⟩
  let i : Fin 8 := ⟨a.toNat % 8, Nat.mod_lt _ (by decide)⟩
  have eq : BitVec.ofNat 7 (8*k.val+i.val) = a := by
    apply BitVec.eq_of_toNat_eq
    have hn : 8*k.val+i.val = a.toNat := by dsimp [k,i]; omega
    simp only [BitVec.toNat_ofNat,hn,Nat.mod_eq_of_lt a.isLt]
  exact eq ▸ parts k i b
theorem join_price : ∀ a b, price (a ||| b) ≤ price a + price b + 1 := by
  have parts : ∀ (k : Fin 16) (i : Fin 8) (b : BitVec 7), let a := BitVec.ofNat 7 (8*k.val+i.val); price (a ||| b) ≤ price a + price b + 1 := by
    intro k
    fin_cases k
    · exact join0
    · exact join1
    · exact join2
    · exact join3
    · exact join4
    · exact join5
    · exact join6
    · exact join7
    · exact join8
    · exact join9
    · exact join10
    · exact join11
    · exact join12
    · exact join13
    · exact join14
    · exact join15
  intro a b
  let k : Fin 16 := ⟨a.toNat / 8, by have := a.isLt; omega⟩
  let i : Fin 8 := ⟨a.toNat % 8, Nat.mod_lt _ (by decide)⟩
  have eq : BitVec.ofNat 7 (8*k.val+i.val) = a := by
    apply BitVec.eq_of_toNat_eq
    have hn : 8*k.val+i.val = a.toNat := by dsimp [k,i]; omega
    simp only [BitVec.toNat_ofNat,hn,Nat.mod_eq_of_lt a.isLt]
  exact eq ▸ parts k i b
theorem trace_price (e : Expr) : price (tr e) ≤ e.gates := by
  induction e with
  | var i => exact (show ∀ i, price (label i) ≤ 0 by decide) i
  | bot => decide
  | top => decide
  | conj a b ha hb => exact (meet_price _ _).trans (by simp only [Expr.gates]; omega)
  | disj a b ha hb => exact (join_price _ _).trans (by simp only [Expr.gates]; omega)

theorem f_mono : Monotone (fun x : Input => f x = true) := by
  intro x y xy fx
  obtain ⟨i,ix⟩ := p_cover x fx
  exact (show ∀ i (y : Input), p i ≤ y → f y = true by decide +kernel) i y (ix.trans xy)

theorem raw_five_sharp (e : Expr) (h : Universal (fun x : Input => f x = true)
    (fun x => x 5 = false) (fun x => e.val x = true)) : 5 ≤ e.gates := by
  obtain ⟨lo,hi⟩ := (universal_iff f_mono).mp h
  have req : ∀ j : Fin 7, e.val (testRow j) = (15 : BitVec 7).getLsbD j.val := by
    intro j
    by_cases hj : j.val < 4
    · have facts := (show ∀ j : Fin 7, j.val < 4 → f (testRow j) = true ∧ testRow j 5 = false ∧
          (∀ x, x ≤ testRow j → f x = true → x = testRow j) ∧
          (15 : BitVec 7).getLsbD j.val = true by decide +kernel) j hj
      obtain ⟨x, hx, fx, imp⟩ := lo _ facts.1
      have eq := facts.2.2.1 x hx fx
      subst x
      rw [facts.2.2.2]
      exact imp facts.2.1
    · have facts := (show ∀ j : Fin 7, ¬j.val < 4 → f (testRow j) = false ∧ testRow j 5 = true ∧
          (∀ x, testRow j ≤ x → f x = false → x = testRow j) ∧
          (15 : BitVec 7).getLsbD j.val = false by decide +kernel) j hj
      obtain ⟨x, hx, fx, imp⟩ := hi _ (show ¬ f (testRow j) = true by rw [facts.1]; decide)
      have eq := facts.2.2.1 x hx (Bool.eq_false_iff.mpr fx)
      subst x
      rw [facts.2.2.2]
      apply Bool.eq_false_iff.mpr
      intro hr
      have bad := imp hr
      change testRow j 5 = false at bad
      rw [facts.2.1] at bad
      contradiction
  have eq : tr e = 15 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    exact (tr_spec e ⟨j,hj⟩).trans (req ⟨j,hj⟩)
  have hp := trace_price e
  rw [eq] at hp
  exact hp

end Inverter96905

#print axioms Inverter96905.meet_price
#print axioms Inverter96905.join_price
#print axioms Inverter96905.trace_price
#print axioms Inverter96905.f_mono
#print axioms Inverter96905.raw_five_sharp
