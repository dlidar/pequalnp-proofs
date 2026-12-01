import Core

namespace PEqualNP.Outside.Table123905

def direction (s : Bool) (i : Fin 154) (w : Sig) : Prop :=
  w.1.testBit i = s ∧ w.2.testBit i = !s

theorem direction_target (i : Fin 154) : direction true i target := by
  simp [direction, target, testBit_top, i.isLt]

theorem direction_neg {s : Bool} {i : Fin 154} {w : Sig} (h : direction s i (neg w)) :
    direction (!s) i w := by
  simp only [direction, neg, Nat.testBit_xor, testBit_top, i.isLt, decide_true] at h ⊢
  cases s <;> grind

theorem direction_bin {s d : Bool} {i : Fin 154} {a b : Sig}
    (h : direction s i (bin d a b)) : direction s i a ∨ direction s i b := by
  cases d <;> cases s <;> simp only [direction, bin, ite_true, Bool.false_eq_true, ite_false,
      Nat.testBit_and, Nat.testBit_or] at h ⊢ <;> grind

theorem tight_orient {k t : Nat} {S : Finset Sig} (h : live k t S)
    (budget : S.card + t = k + 1) :
    ∃ sign : Sig → Bool, ∀ i : Fin 154, ∃ w ∈ S, direction (sign w) i w := by
  induction k generalizing t S with
  | zero =>
    rcases h with ⟨rfl,rfl⟩
    exact ⟨fun _ => true, fun i => ⟨target, by simp, direction_target i⟩⟩
  | succ k ih =>
    rcases h with skip | ⟨ht,a,_,_,hout,r,rfl,tail⟩ |
        ⟨a,_,b,_,hab,_,_,d,_,hout,r,rfl,tail⟩
    · have hc := live_card skip
      omega
    · have hz : neg a ∉ r := fun hx => hout (Finset.mem_insert_of_mem hx)
      have hc := live_card tail
      rw [Finset.card_insert_of_notMem hz] at hc
      have ha : a ∉ r := by
        intro ha
        rw [Finset.insert_eq_of_mem ha] at budget
        omega
      rw [Finset.card_insert_of_notMem ha] at budget
      have htight : (insert (neg a) r).card + (t-1) = k+1 := by
        rw [Finset.card_insert_of_notMem hz]; omega
      obtain ⟨s,hs⟩ := ih tail htight
      refine ⟨fun x => if x = a then !(s (neg a)) else s x, ?_⟩
      intro i
      obtain ⟨w,hw,hd⟩ := hs i
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, by simp, by simpa using direction_neg hd⟩
      · have hne : w ≠ a := fun h => ha (h ▸ hw)
        exact ⟨w, Finset.mem_insert_of_mem hw, by simpa [hne] using hd⟩
    · have hz : bin d a b ∉ r := fun hx => hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
      have hc := live_card tail
      rw [Finset.card_insert_of_notMem hz] at hc
      have ha : a ∉ insert b r := by
        intro hh
        rw [Finset.insert_eq_of_mem hh] at budget
        have := Finset.card_insert_le b r
        omega
      rw [Finset.card_insert_of_notMem ha] at budget
      have hb : b ∉ r := by
        intro hh
        rw [Finset.insert_eq_of_mem hh] at budget
        omega
      rw [Finset.card_insert_of_notMem hb] at budget
      have htight : (insert (bin d a b) r).card + t = k+1 := by
        rw [Finset.card_insert_of_notMem hz]; omega
      obtain ⟨s,hs⟩ := ih tail htight
      refine ⟨fun x => if x = a ∨ x = b then s (bin d a b) else s x, ?_⟩
      intro i
      obtain ⟨w,hw,hd⟩ := hs i
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases direction_bin hd with l | l
        · exact ⟨a, by simp, by simpa using l⟩
        · exact ⟨b, by simp, by simpa using l⟩
      · have hna : w ≠ a := fun h => ha (Finset.mem_insert_of_mem (h ▸ hw))
        have hnb : w ≠ b := fun h => hb (h ▸ hw)
        exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw), by simpa [hna,hnb] using hd⟩

end PEqualNP.Outside.Table123905
#print axioms PEqualNP.Outside.Table123905.tight_orient
