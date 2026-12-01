import Trace
namespace Inverter96905
set_option maxRecDepth 100000
theorem meet14 : ∀ (i : Fin 8) (b : BitVec 7), let a := BitVec.ofNat 7 (112 + i.val); price (a &&& b) ≤ price a + price b + 1 := by decide +kernel
theorem join14 : ∀ (i : Fin 8) (b : BitVec 7), let a := BitVec.ofNat 7 (112 + i.val); price (a ||| b) ≤ price a + price b + 1 := by decide +kernel
end Inverter96905
