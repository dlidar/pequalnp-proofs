import Conditional
namespace Research.Core122327
open Binary
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def delta (i : Fin 64) (w : W) : BitVec 64 :=
  let top := (w >>> 64).setWidth 64
  if w.getLsbD i.val then ~~~top else top
def differences (i : Fin 64) : List W → BitVec 64
  | [] => 0
  | w :: rest => delta i w ||| differences i rest
def separated (ws : List W) : Bool :=
  (List.finRange 10).all fun i => differences ⟨i.val, by omega⟩ ws == -1
theorem delta_bit (i j : Fin 64) (w : W) :
    (delta i w).getLsbD j.val = true ↔ w.getLsbD (64+j.val) ≠ w.getLsbD i.val := by
  have bj := j.isLt
  unfold delta
  cases hv : w.getLsbD i.val <;> simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_not, bj, Nat.add_comm, hv]
theorem differences_bit (i j : Fin 64) (ws : List W) :
    (differences i ws).getLsbD j.val = true ↔ ∃ w ∈ ws, w.getLsbD (64+j.val) ≠ w.getLsbD i.val := by
  induction ws with
  | nil => simp [differences]
  | cons w rest ih =>
    rw [differences, BitVec.getLsbD_or, Bool.or_eq_true, delta_bit, ih]
    simp
theorem arbitrary_diff (i j : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : z.getLsbD (64+j.val) ≠ z.getLsbD i.val) :
    a.getLsbD (64+j.val) ≠ a.getLsbD i.val ∨ b.getLsbD (64+j.val) ≠ b.getLsbD i.val := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  have h₁ : 64+j.val < 128 := by omega
  have h₂ : i.val < 128 := by omega
  rcases hz with rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not,h₁,h₂,decide_true,Bool.true_and,ha,hb]
theorem separated_live {g : W} (hg : g = goal ∨ g = ~~~goal) {k : Nat} {ws : List W}
    (h : live basicOps g k ws.toFinset) : separated ws = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let a : Fin 64 := ⟨i.val, by omega⟩
  let b : Fin 64 := ⟨j,hj⟩
  have h₁ : 64 + b.val < 128 := by omega
  have h₂ : a.val < 64 := a.isLt
  have good : g.getLsbD (64+b.val) ≠ g.getLsbD a.val := by
    rcases hg with rfl|rfl
    · exact (by decide +kernel : ∀ a b : Fin 64, goal.getLsbD (64+b.val) ≠ goal.getLsbD a.val) a b
    · exact (by decide +kernel : ∀ a b : Fin 64, (~~~goal).getLsbD (64+b.val) ≠ (~~~goal).getLsbD a.val) a b
  obtain ⟨w,hw,hd⟩ := live_separates (fun v : W => v.getLsbD (64+b.val) ≠ v.getLsbD a.val)
    good (arbitrary_diff a b) h
  have one := (differences_bit a b ws).mpr ⟨w,List.mem_toFinset.mp hw,hd⟩
  have ones := (by decide +kernel : ∀ b : Fin 64, (-1 : BitVec 64).getLsbD b.val = true) b
  exact one.trans ones.symm
end Research.Core122327
