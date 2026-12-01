import Trace
namespace Inverter96905
set_option maxRecDepth 100000
theorem meet6 : ∀ (i : Fin 8) (b : BitVec 7), let a := BitVec.ofNat 7 (48 + i.val); price (a &&& b) ≤ price a + price b + 1 := by decide +kernel
theorem join6 : ∀ (i : Fin 8) (b : BitVec 7), let a := BitVec.ofNat 7 (48 + i.val); price (a ||| b) ≤ price a + price b + 1 := by decide +kernel
end Inverter96905
