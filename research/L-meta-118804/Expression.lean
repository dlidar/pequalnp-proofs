import Target
namespace Research118804
open PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
def formula (x : Fin 8 → Bool) : Bool :=
  let w8 := GateOp.eval .or [(x 0),(x 1)]
  let w9 := GateOp.eval .or [(x 4),(x 5)]
  let w10 := GateOp.eval .and [w8,w9]
  let w11 := GateOp.eval .or [w8,w9]
  let w12 := GateOp.eval .or [(x 6),(x 7)]
  let w13 := GateOp.eval .or [(x 6),(x 3)]
  let w14 := GateOp.eval .or [(x 7),(x 2)]
  let w15 := GateOp.eval .or [w10,w12]
  let w16 := GateOp.eval .and [w13,w14]
  let w17 := GateOp.eval .or [w11,w16]
  let w18 := GateOp.eval .and [w15,w17]
  w18

theorem circuit_formula (x : Fin 8 → Bool) : circuit.eval (List.ofFn x) = formula x := by rfl
end Research118804
#print axioms Research118804.circuit_formula
