import Profiles
namespace Inverter96905
open Witness96905
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def testRow := @mask [13,19,22,26,35,44,50] 7
def label (i : Fin 6) : BitVec 7 := BitVec.ofNat 7 ((#[19,94,37,41,78,112] : Array Nat)[i.val]?.getD 0)
def tr : Expr → BitVec 7
  | .var i => label i
  | .bot => 0
  | .top => 127
  | .conj a b => tr a &&& tr b
  | .disj a b => tr a ||| tr b

theorem tr_spec (e : Expr) (j : Fin 7) : (tr e).getLsbD j.val = e.val (testRow j) := by
  induction e with
  | var i =>
    exact (show ∀ (i : Fin 6) (j : Fin 7), (label i).getLsbD j.val = testRow j i by decide) i j
  | bot => simp [tr,Expr.val]
  | top => exact (show ∀ j : Fin 7, (127 : BitVec 7).getLsbD j.val = true by decide) j
  | conj a b ha hb => simp only [tr,Expr.val,BitVec.getLsbD_and,BitVec.getLsbD_or,ha,hb]
  | disj a b ha hb => simp only [tr,Expr.val,BitVec.getLsbD_and,BitVec.getLsbD_or,ha,hb]

def price (v : BitVec 7) : Nat := (#[0,1,1,2,1,2,2,4,1,2,2,4,2,3,3,5,1,2,1,0,3,4,2,2,3,4,2,2,4,5,3,3,1,1,3,3,2,0,4,2,2,0,4,2,3,1,5,3,2,3,3,2,4,2,3,1,4,2,3,1,5,3,4,2,1,3,2,4,2,4,3,5,2,4,3,5,3,5,0,2,1,3,2,2,2,3,3,3,2,3,3,3,3,4,0,1,2,3,4,3,4,2,5,3,4,2,5,3,5,3,2,1,0,2,2,1,2,1,3,2,2,1,3,2,3,2,1,0] : Array Nat)[v.toNat]?.getD 5
end Inverter96905
#print axioms Inverter96905.tr_spec
