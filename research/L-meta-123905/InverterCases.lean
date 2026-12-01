import B38
import B39
import B40
import B41
import B42
import B43
import B44
import B45
import B46
import B47
import B48
import B49
import B50
import B51
import B52
import B53
import B54
import B55
import B56
import B57
import B58
import B59
import B60
import B61
import B62
import B63
import B64
import B65
namespace PEqualNP.Outside.Table123905
theorem one_cons {k : Nat} {x : State} {xs : List State} (l : Ban k [x]) (r : Ban k xs) : Ban k (x::xs) := by
  intro y h; rcases List.mem_cons.mp h with rfl | h
  · exact l _ (by simp)
  · exact r _ h
set_option maxRecDepth 32000 in
theorem no_two_inverters : Ban 10 (starts.filter fun x => decide (2 ≤ x.1)) := by
  have e : (starts.filter fun x => decide (2 ≤ x.1)) = [rootAt 2 495, rootAt 2 503, rootAt 2 507, rootAt 2 509, rootAt 2 510, rootAt 2 511, rootAt 2 751, rootAt 2 759, rootAt 2 763, rootAt 2 765, rootAt 2 766, rootAt 2 879, rootAt 2 887, rootAt 2 891, rootAt 2 893, rootAt 2 894, rootAt 2 943, rootAt 2 951, rootAt 2 955, rootAt 2 957, rootAt 2 958, rootAt 2 975, rootAt 2 983, rootAt 2 987, rootAt 2 989, rootAt 2 990, rootAt 2 1007, rootAt 3 495] := by decide +kernel
  rw [e]
  apply one_cons block38
  apply one_cons block39
  apply one_cons block40
  apply one_cons block41
  apply one_cons block42
  apply one_cons block43
  apply one_cons block44
  apply one_cons block45
  apply one_cons block46
  apply one_cons block47
  apply one_cons block48
  apply one_cons block49
  apply one_cons block50
  apply one_cons block51
  apply one_cons block52
  apply one_cons block53
  apply one_cons block54
  apply one_cons block55
  apply one_cons block56
  apply one_cons block57
  apply one_cons block58
  apply one_cons block59
  apply one_cons block60
  apply one_cons block61
  apply one_cons block62
  apply one_cons block63
  apply one_cons block64
  apply one_cons block65
  intro x h; simp at h
theorem few_inverters {x : State} (hx : x ∈ starts) (f : feasible 10 x) : x.1 ≤ 1 := by
  by_contra! h
  exact no_two_inverters x (List.mem_filter.mpr ⟨hx,by simpa only [decide_eq_true_eq] using (show 2 ≤ x.1 by omega)⟩) f
end PEqualNP.Outside.Table123905
#print axioms PEqualNP.Outside.Table123905.no_two_inverters
#print axioms PEqualNP.Outside.Table123905.few_inverters
