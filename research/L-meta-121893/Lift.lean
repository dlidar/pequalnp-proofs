import Pin
namespace Research.Twins121893
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Research.L_meta_3865_restriction

def merge (x : Fin 8 → Bool) (i : Fin 7) : Bool :=
  if i.val = 0 then x 0 || x 1 else x ⟨i.val+1, by omega⟩
def ren (j : Nat) := if j = 0 then 8 else if j < 7 then j+1 else j+2
def remap (g : Gate) : Gate := ⟨g.op,g.inputs.map ren⟩
theorem ren_inj : Function.Injective ren := by
  intro i j h
  simp only [ren] at h
  split_ifs at h <;> omega

theorem fold_lift (gs : List Gate) (a b : List Bool) (ha : 7 ≤ a.length)
    (len : b.length = a.length+2) (base : ∀ j, b.getD (ren j) false = a.getD j false) :
    ∀ j, (wiresFrom (gs.map remap) b).getD (ren j) false = (wiresFrom gs a).getD j false := by
  induction gs generalizing a b with
  | nil => exact base
  | cons g rest ih =>
    let v (g : Gate) (xs : List Bool) := g.op.eval (g.inputs.map fun i => xs.getD i false)
    have eqv : v (remap g) b = v g a := by
      simp only [v,remap,List.map_map,Function.comp_def,base]
    apply ih (a ++ [v g a]) (b ++ [v (remap g) b]) (by simp; omega) (by simp [len] <;> omega)
    have he : ren a.length = b.length := by simp [ren,show a.length ≠ 0 by omega,show ¬ a.length < 7 by omega,len]
    intro j
    by_cases hj : j = a.length
    · rw [hj,he,getD_snoc_eq,getD_snoc_eq,eqv]
    · rw [getD_snoc_ne _ _ _ _ (fun h => hj (ren_inj (h.trans he.symm))),getD_snoc_ne _ _ _ _ hj,base]
def lifted (C : Circuit) : Circuit := ⟨⟨.or,[0,1]⟩ :: C.gates.map remap, ren C.output⟩
theorem lift_eval (C : Circuit) (x : Fin 8 → Bool) :
    (lifted C).eval (List.ofFn x) = C.eval (List.ofFn (merge x)) := by
  let a := List.ofFn (merge x)
  let b := List.ofFn x ++ [x 0 || x 1]
  have z : ∀ j, b.getD (ren j) false = a.getD j false := by
    intro j
    by_cases hj : j < 7
    · interval_cases j <;> rfl
    · have H : 7 ≤ j := by omega
      rw [List.getD_eq_default _ _ (by simp [b,ren,show j ≠ 0 by omega,hj]; omega),
          List.getD_eq_default _ _ (by simp [a]; omega)]
  change (wiresFrom _ (List.ofFn x ++ [GateOp.eval .or [x 0,x 1]])).getD _ false = _
  rw [show GateOp.eval .or [x 0,x 1] = (x 0 || x 1) by simp [GateOp.eval]]
  exact fold_lift C.gates a b (by simp [a]) (by simp [a,b]) z C.output
theorem lift_size (C : Circuit) : (lifted C).size = C.size+1 := by simp [lifted,Circuit.size]
theorem lift_inverters (C : Circuit) : (lifted C).gates.countP invGate = C.gates.countP invGate := by
  simp [lifted,invGate,isInv,List.countP_map,Function.comp_def,remap] <;> rfl
theorem lift_fanin {C : Circuit} (fan : FanInTwo C) : FanInTwo (lifted C) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl|hg
  · simp
  · obtain ⟨h,hm,rfl⟩ := List.mem_map.mp hg
    simpa [remap] using fan h hm
end Research.Twins121893
#print axioms Research.Twins121893.lift_eval
#print axioms Research.Twins121893.lift_inverters
