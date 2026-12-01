import Repair
import Witness

namespace Inverter96905
open Witness96905
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev Input := Fin 6 → Bool
def row (m : Nat) : Input := fun i => m.testBit i
abbrev mask (xs : List Nat) {k : Nat} (i : Fin k) : Input := row (xs[i.val]?.getD 0)
def p := @mask [7,11,13,14,19,21,22,25,26,37,38,42,49,60] 14
def n := @mask [5,6,10,17,28,35,41,44,50,52,56] 11
def a := @mask [5,6,10,17,60] 5

inductive Expr where
  | var (i : Fin 6)
  | bot | top
  | conj (a b : Expr) | disj (a b : Expr)
  deriving Repr

def Expr.gates : Expr → Nat
  | .var _ | .bot | .top => 0
  | .conj a b | .disj a b => a.gates + b.gates + 1

def Expr.val : Expr → Input → Bool
  | .var i, x => x i
  | .bot, _ => false
  | .top, _ => true
  | .conj a b,x => a.val x && b.val x
  | .disj a b,x => a.val x || b.val x

theorem expr_mono (e : Expr) : Monotone e.val := by
  induction e with
  | var i => exact fun _ _ h => h i
  | bot | top => exact monotone_const
  | conj a b ha hb => exact fun _ _ h => inf_le_inf (ha h) (hb h)
  | disj a b ha hb => exact fun _ _ h => sup_le_sup (ha h) (hb h)

def choose (flags : Fin 5 → Bool) : Expr :=
  let code := ∑ i : Fin 5, if flags i then 2 ^ i.val else 0
  (#[(.disj (.var 2) (.disj (.conj (.var 0) (.var 4)) (.conj (.var 1) (.var 3)))),
    (.disj (.conj (.var 0) (.var 4)) (.conj (.disj (.var 1) (.var 4)) (.disj (.var 2) (.var 3)))),
    (.conj (.disj (.var 0) (.var 3)) (.disj (.var 2) (.disj (.var 4) (.conj (.var 1) (.var 3))))),
    (.conj (.disj (.var 0) (.var 3)) (.disj (.var 4) (.conj (.var 1) (.var 3)))),
    (.disj (.var 2) (.conj (.var 0) (.var 4))),
    (.conj (.disj (.var 0) (.var 2)) (.disj (.var 4) (.conj (.var 1) (.var 2)))),
    (.conj (.disj (.var 0) (.var 3)) (.disj (.var 2) (.var 4))),
    (.conj (.var 4) (.disj (.var 0) (.var 2))),
    (.disj (.var 2) (.conj (.var 1) (.var 3))),
    (.conj (.disj (.var 1) (.var 4)) (.disj (.var 2) (.var 3))),
    (.disj (.conj (.var 0) (.var 2)) (.conj (.var 3) (.disj (.var 1) (.var 2)))),
    (.conj (.var 3) (.disj (.var 1) (.var 2))),
    (.var 2),
    (.conj (.var 2) (.disj (.var 1) (.var 3))),
    (.conj (.var 2) (.disj (.var 0) (.var 3))),
    (.conj (.var 2) (.var 3)),
    (.disj (.conj (.var 0) (.disj (.var 2) (.var 4))) (.conj (.var 1) (.disj (.var 2) (.var 3)))),
    (.disj (.conj (.var 0) (.var 4)) (.conj (.var 1) (.disj (.var 2) (.var 3)))),
    (.disj (.conj (.var 1) (.var 3)) (.conj (.var 0) (.disj (.var 2) (.var 4)))),
    (.disj (.conj (.var 0) (.var 4)) (.conj (.var 1) (.var 3))),
    (.conj (.disj (.var 0) (.var 1)) (.disj (.var 2) (.conj (.var 0) (.var 4)))),
    (.disj (.conj (.var 0) (.var 4)) (.conj (.var 1) (.var 2))),
    (.conj (.var 0) (.disj (.var 2) (.var 4))),
    (.conj (.var 0) (.var 4)),
    (.conj (.disj (.var 0) (.var 1)) (.disj (.var 2) (.conj (.var 1) (.var 3)))),
    (.conj (.var 1) (.disj (.var 2) (.var 3))),
    (.disj (.conj (.var 0) (.var 2)) (.conj (.var 1) (.var 3))),
    (.conj (.var 1) (.var 3)),
    (.conj (.var 2) (.disj (.var 0) (.var 1))),
    (.conj (.var 1) (.var 2)),
    (.conj (.var 0) (.var 2)),
    .bot] : Array Expr)[code]?.getD .bot

theorem p_cover : ∀ x : Input, f x = true → ∃ i, p i ≤ x := by decide +kernel
theorem n_cover : ∀ x : Input, f x = false → ∃ j, x ≤ n j := by decide +kernel
theorem p_yes : ∀ i, f (p i) = true := by decide +kernel
theorem n_no : ∀ j, f (n j) = false := by decide +kernel

theorem budget : ∀ b, (choose b).gates ≤ 5 := by decide +kernel
theorem pass : ∀ b i, (choose b).val (p i) = true ∨
    ∃ k, b k = true ∧ a k ≤ p i := by decide +kernel
theorem block : ∀ b j, (choose b).val (n j) = false ∨
    ∃ k, b k = false ∧ n j ≤ a k := by decide +kernel

/-- One of 32 fixed formulas (including constants), selected using five evaluations
of the inverter input, works simultaneously for every monotone decoder of the target. -/
theorem chosen_repair (g : Input → Bool) (mg : Monotone g) :
    Universal (fun x => f x = true) (fun x => g x = false)
      (fun x => (choose (fun k => g (a k))).val x = true) := by
  let b : Fin 5 → Bool := fun k => g (a k)
  intro decoder hm hd x
  constructor
  · intro hx
    by_contra h
    have h0 : f x = false := Bool.eq_false_iff.mpr h
    obtain ⟨j,xj⟩ := n_cover x h0
    have hstep : (choose b).val x = true → g (n j) = false := by
      intro hr
      rcases block b j with off | ⟨k,hk,jk⟩
      · have hh := expr_mono (choose b) xj
        rw [hr,off] at hh
        contradiction
      · have hh := mg jk
        change g (a k) = false at hk
        rw [hk] at hh
        exact le_antisymm hh (Bool.false_le _)
    have hn := (hd (n j)).mp (hm xj hstep hx)
    change f (n j) = true at hn
    rw [n_no j] at hn
    contradiction
  · intro hx
    obtain ⟨i,ix⟩ := p_cover x hx
    apply hm ix _ ((hd (p i)).mpr (p_yes i))
    intro hi
    rcases pass b i with on | ⟨k,hk,ki⟩
    · have hh := expr_mono (choose b) ix
      rw [on] at hh
      exact le_antisymm (Bool.le_true _) hh
    · have hh := mg ki
      change g (a k) = true at hk
      rw [hk,hi] at hh
      contradiction

theorem uniform_repair (g : Input → Bool) (mg : Monotone g) :
    ∃ e : Expr, e.gates ≤ 5 ∧ Universal (fun x => f x = true)
      (fun x => g x = false) (fun x => e.val x = true) := by
  exact ⟨_, budget _, chosen_repair g mg⟩

end Inverter96905
#print axioms Inverter96905.expr_mono
#print axioms Inverter96905.p_cover
#print axioms Inverter96905.n_cover
#print axioms Inverter96905.p_yes
#print axioms Inverter96905.n_no
#print axioms Inverter96905.budget
#print axioms Inverter96905.pass
#print axioms Inverter96905.block
#print axioms Inverter96905.uniform_repair
#print axioms Inverter96905.chosen_repair
