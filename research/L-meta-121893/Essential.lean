import Pin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Research.L_meta_3865_restriction

namespace Research.Twins121893
theorem same_off (gs : List Gate) (avoid : ∀ g ∈ gs, 1 ∉ g.inputs)
    (X Y : List Bool) (len : X.length = Y.length)
    (base : ∀ j, j ≠ 1 → X.getD j false = Y.getD j false) :
    ∀ j, j ≠ 1 → (wiresFrom gs X).getD j false = (wiresFrom gs Y).getD j false := by
  induction gs generalizing X Y with
  | nil => exact base
  | cons g rest ih =>
    let v (Z : List Bool) := g.op.eval (g.inputs.map fun i => Z.getD i false)
    have eqv : v X = v Y := by
      apply congrArg g.op.eval
      apply List.map_congr_left
      intro i hi
      exact base i (fun e => avoid g List.mem_cons_self (e ▸ hi))
    apply ih (fun h hh => avoid h (by simp [hh])) (X ++ [v X]) (Y ++ [v Y]) (by simp [len])
    intro j ne
    by_cases endX : j = X.length
    · rw [endX,getD_snoc_eq,len,getD_snoc_eq,eqv]
    · rw [getD_snoc_ne _ _ _ _ endX, getD_snoc_ne _ _ _ _ (by omega)]
      exact base j ne

def A : List Bool := [false,false,false,true,false,false,false,false]
def B : List Bool := [false,true,false,true,false,false,false,false]
def S : List Bool := [false,true,false,false,false,false,false,false]
theorem forced_reader (C : Circuit) (hA : C.eval A = false)
    (hB : C.eval B = true) (hS : C.eval S = false) : 1 ≤ C.gates.countP reader := by
  have out : C.output ≠ 1 := by
    intro e
    obtain ⟨t,ht,_⟩ := wiresFrom_prefix C.gates S
    change (wiresFrom C.gates S).getD C.output false = false at hS
    rw [e,ht,List.getD_append _ _ _ _ (by decide : 1 < S.length)] at hS
    contradiction
  by_contra! zero
  have avoid (g : Gate) (hg : g ∈ C.gates.map normGate) : 1 ∉ g.inputs := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
    intro mem
    have pos : 0 < C.gates.countP reader := List.countP_pos_iff.mpr
      ⟨u,hu,List.any_eq_true.mpr ⟨1,mem,by decide⟩⟩
    omega
  have ab : ∀ j, j ≠ 1 → A.getD j false = B.getD j false := by
    intro j hj
    by_cases h : j < 8
    · interval_cases j <;> first | rfl | contradiction
    · rw [List.getD_eq_default _ _ (by change 8 ≤ j; omega),
          List.getD_eq_default _ _ (by change 8 ≤ j; omega)]
  have e := same_off _ avoid A B rfl ab C.output out
  rw [wiresFrom_norm,wiresFrom_norm] at e
  change C.eval A = C.eval B at e
  simp [hA,hB] at e
theorem erase_essential (C : Circuit) (fan : FanInTwo C) (hA : C.eval A = false)
    (hB : C.eval B = true) (hS : C.eval S = false) :
    ∃ R : Circuit, FanInTwo R ∧ R.size + 1 ≤ C.size ∧
      R.gates.countP invGate ≤ C.gates.countP invGate ∧
      ∀ x, R.eval (List.ofFn x) = C.eval (pin x) :=
  erase_twin C fan (forced_reader C hA hB hS)
    ⟨fun i => decide (i.val = 2), by exact hA⟩
end Research.Twins121893
#print axioms Research.Twins121893.erase_essential
