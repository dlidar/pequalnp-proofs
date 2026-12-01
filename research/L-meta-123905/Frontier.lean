import State
namespace PEqualNP.Outside.Table123905

def distinctStates (xs : List State) : List State := (Std.HashSet.ofList xs).toList

theorem mem_distinct {x : State} {xs : List State} : x ∈ distinctStates xs ↔ x ∈ xs := by
  simp [distinctStates]

def nextLayer (k : Nat) (xs : List State) : List State :=
  distinctStates (xs.flatMap (fun x => nextStates k x.1 x.2))

def terminal (x : State) : Bool := x.1 == 0 && x.2 == [target]

def explore : Nat → List State → Bool
  | 0, xs => xs.any terminal
  | k+1, xs => if xs.isEmpty then false else
      xs.any terminal || explore k (nextLayer k xs)

theorem explore_complete {k : Nat} {xs : List State} {x : State}
    (hm : x ∈ xs) (hf : feasible k x) : explore k xs = true := by
  induction k generalizing xs x with
  | zero =>
    rcases x with ⟨t,ws⟩
    obtain ⟨hn,_,hl⟩ := hf
    obtain ⟨rfl,hh⟩ := hl
    have hws : ws = [target] := singleton_list hn hh
    exact List.any_eq_true.mpr ⟨_,hm, by simp [terminal,hws]⟩
  | succ k ih =>
    have ne : xs.isEmpty = false := by cases xs <;> simp_all
    simp only [explore, ne, Bool.false_eq_true, ite_false, Bool.or_eq_true]
    obtain ⟨hn,hv,hl⟩ := hf
    rcases advance hn hv hl with ⟨ha,hb⟩ | ⟨y,hy,fy⟩
    · exact Or.inl (List.any_eq_true.mpr ⟨x,hm,by simp [terminal,ha,hb]⟩)
    · exact Or.inr (ih (xs := nextLayer k xs) (x := y)
        (mem_distinct.mpr (List.mem_flatMap.mpr ⟨x,hm,hy⟩)) fy)

end PEqualNP.Outside.Table123905
#print axioms PEqualNP.Outside.Table123905.explore_complete
