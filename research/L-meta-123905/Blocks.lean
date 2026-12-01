import Framework
namespace PEqualNP.Outside.Table123905
def rootAt (t m : Nat) : State :=
  (t,(rawInputs.zipIdx.filter fun p => m.testBit p.2).map Prod.fst)
def piece (xs : List State) (a n : Nat) : List State := (xs.drop a).take n

theorem ban_tail {k a n : Nat} {xs : List State} (h : Ban k (piece xs a n))
    (r : Ban k (xs.drop (a+n))) : Ban k (xs.drop a) := by
  apply ban_split h
  simpa [List.drop_drop, Nat.add_comm] using r

theorem ban_end {k a : Nat} {xs : List State} (h : (xs.drop a).isEmpty = true) :
    Ban k (xs.drop a) := by
  have he := List.isEmpty_iff.mp h
  rw [he]
  intro x hx
  simp at hx

end PEqualNP.Outside.Table123905
