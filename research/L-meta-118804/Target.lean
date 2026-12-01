import Rows
import PEqualNP.Defs
namespace Research118804
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000
set_option maxHeartbeats 0
def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def pin (f : (Fin 8 → Bool) → Bool) (i : Fin 8) (x : Fin 8 → Bool) := f (Function.update x i false)
def mask (a : ℕ) (i : Fin 8) := a.testBit i.val
def f1 := pin target 1
def f2 := pin f1 5
def f3 := pin f2 2
def f4 := pin f3 3

def circuit : Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.or, [4, 5]⟩,
  ⟨.and, [8, 9]⟩,
  ⟨.or, [8, 9]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.or, [6, 3]⟩,
  ⟨.or, [7, 2]⟩,
  ⟨.or, [10, 12]⟩,
  ⟨.and, [13, 14]⟩,
  ⟨.or, [11, 16]⟩,
  ⟨.and, [15, 17]⟩], 18⟩

end Research118804
