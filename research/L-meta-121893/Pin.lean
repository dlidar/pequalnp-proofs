import PEqualNP.Defs
import PEqualNP.Research.L_meta_3865_restriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Research.L_meta_3865_restriction
namespace Research.Twins121893
def isInv : GateOp → Bool | .not => true | _ => false
def invGate (g : Gate) := isInv g.op
theorem simp_inverters (op : GateOp) (n : ℕ) (ws : List Stat) :
    ((simplify op n ws).1.toList.countP invGate) ≤ (if isInv op then 1 else 0) := by
  cases op <;> rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
    simp [simplify,simpAnd,simpOr,simpNot,invGate,isInv]
theorem elim_inverters (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    (elim n gs acc).2.countP invGate ≤ acc.2.countP invGate + gs.countP invGate := by
  induction gs generalizing acc with
  | nil => simp [elim]
  | cons g rest ih =>
    rw [elim_cons]
    have h := ih (elimStep n acc g)
    have v := simp_inverters g.op (n+acc.2.length) (g.inputs.map fun j => acc.1.getD j (.inl false))
    apply h.trans
    change (acc.2 ++ _).countP invGate + _ ≤ _
    rw [List.countP_append]
    change _ ≤ acc.2.countP invGate + (([g] ++ rest).countP invGate)
    rw [List.countP_append, ← Nat.add_assoc]
    apply Nat.add_le_add_right
    apply Nat.add_le_add_left
    by_cases hh : isInv g.op = true <;> simpa [hh,List.countP_cons,invGate] using v
theorem norm_inv (g : Gate) : invGate (normGate g) = invGate g := by
  cases g with
  | mk op ins => cases op <;> simp [invGate,isInv,normGate]
def pin (x : Fin 7 → Bool) := [x 0,false,x 1,x 2,x 3,x 4,x 5,x 6]
def reader (g : Gate) := (normGate g).inputs.any fun j => j == 1
theorem erase_twin (C : Circuit) (fan : FanInTwo C) (one : 1 ≤ C.gates.countP reader)
    (hasFalse : ∃ x, C.eval (pin x) = false) :
    ∃ R : Circuit, FanInTwo R ∧ R.size + 1 ≤ C.size ∧
      R.gates.countP invGate ≤ C.gates.countP invGate ∧
      ∀ x, R.eval (List.ofFn x) = C.eval (pin x) := by
  let gs := C.gates.map normGate
  let initial : List Stat := [.inr 0,.inl false,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6]
  let acc := elim 7 gs (initial, [])
  let S := Finset.univ.filter (fun i : Fin C.gates.length => reader (C.gates.get i))
  have cardS : C.gates.countP reader = S.card := by
    have h := List.countP_ofFn (fun i : Fin C.gates.length => C.gates.get i) reader
    simpa [S] using h
  have normOk : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok _ (fan _ hg0)
  have count := elim_count 7 (initial, []) gs normOk (S.image Fin.val) (by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have active := Finset.mem_filter.mp hi
    obtain ⟨j,mem,hj⟩ := List.any_eq_true.mp active.2
    change (j == 1) = true at hj
    have je : j = 1 := by simpa using hj
    subst j
    refine ⟨normGate (C.gates.get i), ?_, 1, mem, ?_, false, ?_⟩
    · simp [gs,i.isLt]
    · change 1 < 8 + i.val; omega
    · rw [elim_getD _ _ _ _ _ (by decide)]; rfl)
  have num : acc.2.length + S.card ≤ C.size := by
    simpa [acc, gs, Circuit.size, Finset.card_image_of_injective S Fin.val_injective] using count
  have cap : acc.2.countP invGate ≤ C.gates.countP invGate := by
    have h := elim_inverters 7 gs (initial, [])
    simpa [acc,gs,List.countP_map,Function.comp_def,norm_inv] using h
  have inv (y : Fin 7 → Bool) : Inv 7 (List.ofFn y) (wiresFrom gs (pin y)) acc := by
    apply inv_elim _ _ (by simp) _ _ _ (fun g hg => (normOk g hg).1)
    refine ⟨rfl, ?_⟩
    intro k
    by_cases hk : k < 8
    · interval_cases k <;> simp [initial, pin, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by change 8 ≤ k; omega), List.getD_eq_default _ _ (by change 8 ≤ k; omega)]
      exact ⟨trivial,rfl⟩
  have value (y : Fin 7 → Bool) :
      (acc.1.getD C.output (Sum.inl false)).val (wiresFrom acc.2 (List.ofFn y)) =
      C.eval (pin y) := by
    rw [((inv y).2 C.output).2, show gs = C.gates.map normGate from rfl, wiresFrom_norm]
    rfl
  cases ho : acc.1.getD C.output (Sum.inl false) with
  | inr k =>
    refine ⟨(⟨acc.2, k⟩ : Circuit), elim_ok 7 gs _ (by simp), ?_, ?_, ?_⟩
    · change acc.2.length + 1 ≤ C.size
      omega
    · exact cap
    · intro y
      change (wiresFrom acc.2 (List.ofFn y)).getD k false = _
      simpa only [ho, Stat.val] using value y
  | inl b =>
    have eqb (y : Fin 7 → Bool) : b = C.eval (pin y) := by
      simpa only [ho, Stat.val] using value y
    obtain ⟨z, hz⟩ := hasFalse
    have hb := (eqb z).trans hz
    subst b
    refine ⟨(⟨[], 7⟩ : Circuit), ?_, ?_, ?_, ?_⟩
    · simp [FanInTwo]
    · change 0 + 1 ≤ C.size; omega
    · simp
    · intro y
      refine Eq.trans ?_ (eqb y)
      change (List.ofFn y).getD 7 false = false
      simp

end Research.Twins121893
#print axioms Research.Twins121893.erase_twin
