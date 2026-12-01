import Mathlib
import PEqualNP.Defs


namespace Research.Dec122469.Binary

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 60
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 30 := ((x >>> 30) ^^^ x).setWidth 30
def cuts (ws : List W) : BitVec 30 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 30) ++ (0 : BitVec 30)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 30) (w : W) : Prop :=
  w.getLsbD (30+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 30) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 30+i.val < 60 := by omega
  have hi' : i.val < 60 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 30) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 30)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def insertW (v : W) : List W → List W
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertW v xs

def ordered (ws : List W) := ws.foldr insertW []

theorem insertW_perm (v : W) (ws : List W) : (insertW v ws).Perm (v :: ws) := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insertW]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem ordered_perm (ws : List W) : (ordered ws).Perm ws := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih => exact (insertW_perm x (ordered xs)).trans (ih.cons x)

def children (k : ℕ) (ws : List W) : List (List W) := (pairs ws).flatMap fun (a,b,r) =>
  (ops a b).flatMap fun z =>
    (keepChoices a b r).filterMap fun kept =>
      if kept.length ≤ k ∧ cuts (z :: kept) = -1 then some (ordered (z :: kept)) else none

def earlier : List W → List W → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: r => if a = b then earlier l r else decide (a.toNat < b.toNat)

def containsKey (q : List W) : BinaryTree (List W) → Bool
  | .nil => false
  | .node a l r => if q = a then true else if earlier q a then containsKey q l else containsKey q r

def everyKey (f : List W → Bool) : BinaryTree (List W) → Bool
  | .nil => true
  | .node a l r => f a && everyKey f l && everyKey f r

theorem every_at {f : List W → Bool} {q : List W} (tr : BinaryTree (List W))
    (ha : everyKey f tr = true) (hm : containsKey q tr = true) : f q = true := by
  induction tr with
  | nil => contradiction
  | node a l r il ir =>
    simp only [everyKey,Bool.and_eq_true] at ha
    simp only [containsKey] at hm
    split at hm
    next e => simpa [e] using ha.1.1
    next e =>
      split at hm
      · exact il ha.1.2 hm
      · exact ir ha.2 hm

def Closed (k : Nat) (tr : BinaryTree (List W)) : Prop :=
  ∀ (g : W), g = goal ∨ g = ~~~goal → ∀ ws : List W,
    ws.Nodup → ws.length ≤ 9 → containsKey ws tr = true → ¬ live basicOps g k ws.toFinset

def doneTest (s : List W) : Bool := s == [goal] || s == [~~~goal]

theorem closed_nil (tr : BinaryTree (List W)) (hc : everyKey (fun q => !doneTest q) tr = true) :
    Closed 0 tr := by
  intro g hg ws hn hl hm h
  have hy := every_at tr hc hm
  have eq := singleton_list hn h
  rcases hg with rfl | rfl <;> simp [eq,doneTest] at hy

def rowOK (k : Nat) (tr : BinaryTree (List W)) (ws : List W) :=
  !doneTest ws && (children k ws).all (fun child => containsKey child tr)

theorem perm_set {u v : List W} (p : u.Perm v) : u.toFinset = v.toFinset := by
  ext a
  simpa only [List.mem_toFinset] using (p.mem_iff : a ∈ u ↔ a ∈ v)

theorem closed_next (k : Nat) (hk : k < 9) (tr next : BinaryTree (List W))
    (hnext : Closed k next) (hc : everyKey (rowOK k next) tr = true) :
    Closed (k+1) tr := by
  intro g hg ws hn hl hm h
  have hy := every_at tr hc hm
  simp only [rowOK,Bool.and_eq_true,List.all_eq_true] at hy
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · have eq := singleton_list hn done
    rcases hg with rfl | rfl <;> simp [eq,doneTest] at hy
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (hp : ws.Perm (a :: b :: r)) (hmem : (a,b,r) ∈ pairs ws)
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) : False := by
      obtain ⟨kept, hkeep, hnk, hfin⟩ := recover_kept hp hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hraw : live basicOps g k (z :: kept).toFinset := by simpa [hfin] using tail
      have hc := live_card hraw
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have hp' := ordered_perm (z :: kept)
      have mem : ordered (z :: kept) ∈ children k ws := by
        apply List.mem_flatMap.mpr
        refine ⟨(a,b,r),hmem,List.mem_flatMap.mpr ⟨z,List.mem_toFinset.mp hop,?_⟩⟩
        exact List.mem_filterMap.mpr ⟨kept,hkeep,by simp [show kept.length ≤ k by omega,cuts_full hg hraw]⟩
      have sz : (ordered (z :: kept)).length ≤ 9 := by rw [hp'.length_eq]; simp only [List.length_cons]; omega
      apply hnext g hg _ (hp'.nodup_iff.mpr hnd) sz (hy.2 _ mem)
      rwa [perm_set hp']
    rcases hm with direct | swap
    · exact go hp direct hs hz
    · exact go (hp.trans (.swap _ _ _)) swap (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)

def startOK (n : Nat) (tr : BinaryTree (List W)) (ws : List W) : Bool :=
  !(decide (ws.length ≤ n+1) && (cuts ws == -1)) || containsKey (ordered ws) tr

theorem no_build (n : Nat) (tr : BinaryTree (List W)) (ins : List W) (nd : ins.Nodup)
    (small : ins.length ≤ 9) (hc : Closed n tr) (hi : ins.sublists.all (startOK n tr) = true)
    (g : W) (hg : g = goal ∨ g = ~~~goal) : ¬ build basicOps g n ins.toFinset := by
  intro hb
  classical
  obtain ⟨s,hs,hl⟩ := compress hb
  let ws := ins.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd := nd.filter (fun u => decide (u ∈ s))
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have size := live_card hl'
  rw [List.toFinset_card_of_nodup (show ws.Nodup from hnd)] at size
  have sub : ws.Sublist ins := List.filter_sublist ..
  have key := List.all_eq_true.mp hi ws (List.mem_sublists.mpr sub)
  have perm := ordered_perm ws
  apply hc g hg (ordered ws) (perm.nodup_iff.mpr hnd) (by rw [perm.length_eq]; exact sub.length_le.trans small) ?_
  · rwa [perm_set perm]
  · simpa [startOK,size,cuts_full hg hl'] using key

open PEqualNP.CircuitLowerBounds

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 60 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 60)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

def bit (k : Fin 60) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 60) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 60) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#60)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      BitVec.getElem_zero,bit0,Bool.not_false] <;> rfl

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by rw [eq, BitVec.not_not]), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩
end Research.Dec122469.Binary
namespace Research.Dec122469
open Research.Dec122469.Binary
set_option maxHeartbeats 1000000 in
def pull (σ : Fin 60 → Fin 60) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => w.getLsbD (σ i).val))).cast (by simp)
set_option maxHeartbeats 1000000 in
theorem pull_bit (σ : Fin 60 → Fin 60) (w : W) (i : ℕ) (hi : i < 60) :
    (pull σ w).getLsbD i = w.getLsbD (σ ⟨i,hi⟩).val := by
  simp only [pull, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some]
set_option maxHeartbeats 1000000 in
theorem pull_and (σ) (a b : W) : pull σ (a &&& b) = pull σ a &&& pull σ b := by
  ext i h
  change (pull σ (a &&& b)).getLsbD i = (pull σ a &&& pull σ b).getLsbD i
  simp only [pull_bit,BitVec.getLsbD_and,h]
set_option maxHeartbeats 1000000 in
theorem pull_or (σ) (a b : W) : pull σ (a ||| b) = pull σ a ||| pull σ b := by
  ext i h
  change (pull σ (a ||| b)).getLsbD i = (pull σ a ||| pull σ b).getLsbD i
  simp only [pull_bit,BitVec.getLsbD_or,h]
set_option maxHeartbeats 1000000 in
theorem pull_not (σ) (a : W) : pull σ (~~~a) = ~~~(pull σ a) := by
  ext i h
  change (pull σ (~~~a)).getLsbD i = (~~~(pull σ a)).getLsbD i
  simp only [pull_bit,BitVec.getLsbD_not,h,(σ ⟨i,h⟩).isLt, decide_true, Bool.true_and]
set_option maxHeartbeats 1000000 in
def IsConst (x : W) := x = 0 ∨ x = ~~~0
set_option maxHeartbeats 1000000 in
theorem signed_op {A : Finset W} {a b z : W} (σ) (op : z ∈ basicOps a b)
    (ha : holds A (pull σ a)) (hb : holds A (pull σ b)) : reachable A (pull σ z) := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at op
  rcases op with rfl|rfl|rfl|rfl <;> simp only [pull_and,pull_or,pull_not]
  · exact and_reach ha hb
  · exact or_reach ha hb
  · exact and_reach ha (holds_not hb)
  · exact and_reach hb (holds_not ha)
set_option maxHeartbeats 1000000 in
theorem signed_skip {A : Finset W} {a b z : W} (σ) (op : z ∈ basicOps a b)
    (ha : holds A (pull σ a)) (hb : holds A (pull σ b))
    (hc : IsConst (pull σ a) ∨ IsConst (pull σ b)) : holds A (pull σ z) := by
  have h0 : holds A (0 : W) := .inl rfl
  have h1 := holds_not h0
  have na := holds_not ha
  have nb := holds_not hb
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at op
  rcases op with rfl|rfl|rfl|rfl <;> simp only [pull_and,pull_or,pull_not] <;>
    rcases hc with (e|e)|(e|e) <;> rw [e] <;>
    first
    | exact (show holds A _ from (BitVec.zero_and _ ▸ h0))
    | rw [show (0 : W) &&& _ = 0 from BitVec.zero_and]; exact h0
    | rw [show _ &&& (0 : W) = 0 from BitVec.and_zero]; exact h0
    | change holds A (BitVec.allOnes 60 &&& _); rw [BitVec.allOnes_and]; assumption
    | change holds A (_ &&& BitVec.allOnes 60); rw [BitVec.and_allOnes]; assumption
    | rw [show (0 : W) ||| _ = _ from BitVec.zero_or]; assumption
    | rw [show _ ||| (0 : W) = _ from BitVec.or_zero]; assumption
    | change holds A (BitVec.allOnes 60 ||| _); rw [BitVec.allOnes_or]; exact h1
    | change holds A (_ ||| BitVec.allOnes 60); rw [BitVec.or_allOnes]; exact h1
    | rw [BitVec.not_not]; rw [show _ &&& (0 : W) = 0 from BitVec.and_zero]; exact h0

set_option maxHeartbeats 1000000 in
theorem transport {k : ℕ} {g : W} {av : Finset W} (run : build basicOps g k av)
    (σ : Fin 60 → Fin 60) (i : Fin 30) (diff : differs i g) (nonconst : ¬ IsConst (pull σ g))
    (A : Finset W) (init : ∀ w ∈ av, holds A (pull σ w))
    (credit : Bool) (reserve : credit = true → ∀ w ∈ av, differs i w → IsConst (pull σ w)) :
    ∃ t j, (t = pull σ g ∨ t = ~~~(pull σ g)) ∧ build basicOps t j A ∧ j + credit.toNat ≤ k := by
  induction k generalizing av A credit with
  | zero =>
    change g ∈ av at run
    cases credit with
    | true => exact False.elim (nonconst (reserve rfl g run diff))
    | false =>
      rcases init g run with e|e|⟨w,hw,e|e⟩
      · exact False.elim (nonconst (.inl e))
      · exact False.elim (nonconst (.inr e))
      · exact ⟨w,0,.inl e.symm,hw,by decide⟩
      · exact ⟨w,0,.inr (by rw [e,BitVec.not_not]),hw,by decide⟩
  | succ k ih =>
    rcases run with skip | ⟨a,ha,b,hb,_,z,hz,tail⟩
    · obtain ⟨t,j,e,run',h⟩ := ih skip A init credit reserve
      exact ⟨t,j,e,run',by omega⟩
    · by_cases free : holds A (pull σ z)
      · have init' : ∀ w ∈ insert z av, holds A (pull σ w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl|hm
          · exact free
          · exact init w hm
        obtain ⟨t,j,e,run',h⟩ := ih tail A init' false (by simp)
        exact ⟨t,j,e,run',by cases credit <;> simp [Bool.toNat] at * <;> omega⟩
      · have reserve' : credit = true → ∀ w ∈ insert z av, differs i w → IsConst (pull σ w) := by
          intro hc w hw hd
          rcases Finset.mem_insert.mp hw with rfl|hm
          · exfalso
            apply free
            apply signed_skip σ hz (init a ha) (init b hb)
            exact (ops_differs i a b w hz hd).imp (reserve hc a ha) (reserve hc b hb)
          · exact reserve hc w hm hd
        rcases signed_op σ hz (init a ha) (init b hb) with old|⟨u,hu,v,hv,ne,new,op,rep⟩
        · exact False.elim (free old)
        · have init' : ∀ w ∈ insert z av, holds (insert new A) (pull σ w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl|hm
            · exact rep
            · exact holds_insert (init w hm)
          obtain ⟨t,j,e,run',h⟩ := ih tail _ init' credit reserve'
          exact ⟨t,j+1,e,Or.inr ⟨u,hu,v,hv,ne,new,op,run'⟩,by omega⟩
end Research.Dec122469
namespace Research.Dec122469
open Research.Dec122469.Binary
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def tr0 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem cl0 : Closed 0 tr0 := closed_nil _ (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def tr1 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem cl1 : Closed 1 tr1 := closed_next 0 (by decide) _ _ cl0 (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def tr2 : BinaryTree (List W) := (.node [0x9d770f00042428,0xff7fcfffc398157,0xffffff3c0c05a80] (.node [0x4b7bf000c05a80,0xff7fcfffc398157,0xfffff3fc0042428] (.node [0x4b7bf000c05a80,0xfbdf70fc0042428,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x5130ff3c398157,0xfbfff0fc0042428] (.node [0x4a2bf000c05a80,0xf6aab3cfc35a46d,0xfa6ecccc0080112] (.node [0x4933f000c05a80,0xfbfff0fc0042428,0xff7fcfffc398157] (.node [0x19330f00042428,0xfeffff0c0c05a80,0xff7fcfffc398157] .nil .nil) .nil) (.node [0x4b1bf000c05a80,0xfbfffcfc00c253a,0xff7fc3ffc318045] (.node [0x4a2bf000c05a80,0xfb7fccfc0080112,0xfffff3ffc35a46d] .nil .nil) .nil)) (.node [0x4b7bf000c05a80,0xfb6eccfc0080112,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0xf6bfb3cfc35a46d,0xfa6ecccc0080112] (.node [0x4b7bf000c05a80,0xf6aab3cfc35a46d,0xfb7fccfc0080112] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0xfb7fccfc0080112,0xfffff3ffc35a46d] .nil .nil))) (.node [0x4b7bf000c05a80,0xfbfffcfc00c253a,0xff7dc3ffc318045] (.node [0x4b7bf000c05a80,0xfbfffcfc0042428,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0xfbfff0fc0042428,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0xfbfdfc3c00c253a,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0xfbfffcfc0080112,0xfffff3ffc35a46d] .nil .nil)) (.node [0x4b7bf000c05a80,0xfbfffcfc00c253a,0xfffff3ffc318045] (.node [0x4b7bf000c05a80,0xfbfffcfc00c253a,0xff7fcfffc318045] (.node [0x4b7bf000c05a80,0xfbfffcfc00c253a,0xff7fc3ffc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0xff7fcffc0080112,0xfffff3ffc35a46d] .nil .nil)))) (.node [0x9d770f00042428,0xfedf73cc0c85b92,0xff7dc33fc318045] (.node [0x9d770f00042428,0xfe6ecfcc0080112,0xffffff3fcf1dac5] (.node [0x9c270f00042428,0xfe7fcfcc0080112,0xffffff3fcf1dac5] (.node [0x5b7bf300c05a80,0xfa6ecccc0080112,0xfffff3ffc35a46d] (.node [0x4b7bfc00c05a80,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x9d770f00042428,0xf6bfbf0c0c05a80,0xff7fcfffc398157] (.node [0x9d170f00042428,0xfeffffcc0c85b92,0xff7fcf3fc318045] .nil .nil) .nil)) (.node [0x9d770f00042428,0xfed973cc0c85b92,0xff7dc33fc318045] (.node [0x9d770f00042428,0xfed973cc0c85b92,0xff59433fc318045] (.node [0x9d770f00042428,0xfe7fcfcc0080112,0xffffff3fcf1dac5] .nil .nil) .nil) (.node [0x9d770f00042428,0xfed973cc0c85b92,0xff7fcf3fc318045] .nil .nil))) (.node [0x9d770f00042428,0xfeffffcc0c85b92,0xff7dcf3fc318045] (.node [0x9d770f00042428,0xfeffffcc0080112,0xffffff3fcf1dac5] (.node [0x9d770f00042428,0xfeffff0c0c05a80,0xff7fcfffc398157] (.node [0x9d770f00042428,0xfefdf3cc0c85b92,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x9d770f00042428,0xfeffffcc0c05a80,0xff7fcfffc398157] .nil .nil)) (.node [0x9d770f00042428,0xfeffffcc0c85b92,0xffffff3fc318045] (.node [0x9d770f00042428,0xfeffffcc0c85b92,0xff7fcfffc318045] (.node [0x9d770f00042428,0xfeffffcc0c85b92,0xff7fcf3fc318045] .nil .nil) .nil) (.node [0x9d770f00042428,0xff7fcffc0080112,0xffffff3fcf1dac5] .nil .nil))))) (.node [0xdf7ff300c05a80,0xfb7fccfc0080112,0xfffff3ffc35a46d] (.node [0xd60cff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0xcf7ffc00c05a80,0xf3b9bc3c00c253a,0xff7dc33fc318045] (.node [0x9f7fcf00042428,0xfeffffcc0c85b92,0xff59433fc318045] (.node [0x9f7fcf00042428,0xfed973cc0c85b92,0xff7dc33fc318045] (.node [0x9d77cf00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x9f7fcf00042428,0xfeffffcc0c85b92,0xff7fcf3fc318045] (.node [0x9f7fcf00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil) .nil)) (.node [0xcf7ffc00c05a80,0xfbfffcfc00c253a,0xff7fc3ffc318045] (.node [0xcf7ffc00c05a80,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0xcf7ffc00c05a80,0xf739833fc318045,0xfbfffcfc00c253a] .nil .nil) .nil) (.node [0xd60cff00c47ea8,0xfa6ecccc0080112,0xff68c33fc318045] .nil .nil))) (.node [0xdf7f3f00042428,0xfa4a4ccc0080112,0xffffff3fcf1dac5] (.node [0xd75cff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0xd66cff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0xd60cff00c47ea8,0xfafffccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0xdd773f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] .nil .nil)) (.node [0xdf7ff300c05a80,0xf22a8ccc0080112,0xfffff3ffc35a46d] (.node [0xdf7f3f00042428,0xfe7fcfcc0080112,0xffffff3fcf1dac5] (.node [0xdf7f3f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] .nil .nil) .nil) (.node [0xdf7ff300c05a80,0xfa6ecccc0080112,0xfffff3ffc35a46d] .nil .nil)))) (.node [0xdf7fff00c47ea8,0xfafffccc0080112,0xff68c33fc318045] (.node [0xdf7fff00c47ea8,0xfa6ecccc0080112,0xfffdf33fc318045] (.node [0xdf7fff00c05a80,0xfa6ecccc0080112,0xfffff3ffc35a46d] (.node [0xdf7fff00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0xdf7fff00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] .nil .nil) .nil) (.node [0xdf7fff00c47ea8,0xfa68cccc0080112,0xfffff33fc318045] (.node [0xdf7fff00c05a80,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil) .nil)) (.node [0xdf7fff00c47ea8,0xfa6ecccc0080112,0xffffff3fc318045] (.node [0xdf7fff00c47ea8,0xfa6ecccc0080112,0xfffff3ffc318045] (.node [0xdf7fff00c47ea8,0xfa6ecccc0080112,0xfffff33fc318045] .nil .nil) .nil) (.node [0xdf7fff00c47ea8,0xfaeefccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0xfa6ecccc0080112,0xfffff3fc0042428,0xffffff3fcf1dac5] (.node [0xdf7fff00c47ea8,0xfbfffcfc0080112,0xff7dc33fc318045] (.node [0xdf7fff00c47ea8,0xfafffccc0080112,0xfffff33fc318045] (.node [0xdf7fff00c47ea8,0xfafffccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0xdf7fff00c47ea8,0xfeffffcc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0xfbfffcfc0042428,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0xfbfff0fc0042428,0xfeffff0c0c05a80,0xff7fcfffc398157] (.node [0xfa6ecccc0080112,0xfffff3ffc35a46d,0xffffff3c0c05a80] .nil .nil) .nil) (.node [0xfbfffcfc00c253a,0xfeffffcc0c05a80,0xff7dc33fc318045] .nil .nil))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem cl2 : Closed 2 tr2 := closed_next 1 (by decide) _ _ cl1 (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def tr3 : BinaryTree (List W) := (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff48433fc318045] (.node [0x4a2bf000c05a80,0x9d770f00042428,0xfb7fccfc0080112,0xff7dc33fc318045] (.node [0x19330f00042428,0xfa6ecccc0080112,0xfeffff0c0c05a80,0xff7dc33fc318045] (.node [0x9130000000000,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x268c000000000,0x9d770f00042428,0xfeffffcc0c85b92,0xff7fcf3fc318045] (.node [0x208c000000000,0x9d770f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x20cc00080112,0x4b7bf000c05a80,0xfbfff0fc0042428,0xff7dc33fc318045] (.node [0x20c000000000,0x9d770f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x200c00000000,0x4b7bf000c05a80,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x20cc00080112,0x9d770f00042428,0xfeffff0c0c05a80,0xff7dc33fc318045] .nil .nil)) (.node [0x268c000000000,0x9d770f00042428,0xfeffffcc0c85b92,0xff59433fc318045] (.node [0x268c000000000,0x9d770f00042428,0xfed973cc0c85b92,0xff7dc33fc318045] (.node [0x268c000000000,0x9d170f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x268c000000000,0x9d770f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil))) (.node [0x8230c00042428,0xdf7ff300c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x8230c00042428,0x4b7bf000c05a80,0xf63d830fc318045,0xfa6ecccc0080112] (.node [0x8230000000000,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x268c000000000,0x9f7fcf00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x8230c00042428,0x4b7bf000c05a80,0xfb7fccfc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x823c000c05a80,0xdf7f3f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x823c000c05a80,0x9d770f00042428,0xfe7fcfcc0080112,0xff7dc33fc318045] .nil .nil) (.node [0x823cc00cc7fba,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112] .nil .nil)))) (.node [0x11100300000000,0x4b7bf000c05a80,0xfa6ecccc0080112,0xfffff3ffc35a46d] (.node [0x9730000000000,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xfffff33fc318045] (.node [0x9730000000000,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff68c33fc318045] (.node [0x9730000000000,0xdf7fff00c47ea8,0xfa68cccc0080112,0xff7dc33fc318045] (.node [0x9730000000000,0xd60cff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x9730000000000,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0xb7bc000000000,0x9d770f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x9730c00042428,0x4b7bf000c05a80,0xf628830fc318045,0xfa6ecccc0080112] (.node [0x9730000000000,0xdf7fff00c47ea8,0xfafffccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0xb7bc000000000,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x19130f00042428,0x4b7bf000c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x19130300042428,0x4b7bf000c05a80,0xfa6ecccc0080112,0xff7fc3ffc318045] (.node [0x19130300042428,0x4b7bf000c05a80,0xfa6ccc0c0080112,0xff7dc33fc318045] (.node [0x18230f00042428,0x4b7bf000c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x19130300042428,0xcf7ffc00c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x19330f00042428,0x4b7bf000c05a80,0xfa6cc00c0000000,0xff7fcfffc398157] (.node [0x19330f00042428,0x4933f000c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) (.node [0x19330f00042428,0x4b7bf000c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))))) (.node [0x4378f000000000,0x9d770f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x4268f000c05a80,0x94040f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4208f000c05a80,0x94640f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x42083000000000,0x9d770f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] (.node [0x41103000000000,0x9d770f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] (.node [0x19730f00042428,0x4b7bf000c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4208f000c05a80,0x94040f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4208f000c05a80,0x9d770f00042428,0xfafffccc0080112,0xff7dc33fc318045] (.node [0x4208f000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfffff33fc318045] (.node [0x4208f000c05a80,0x95540f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4208f000c05a80,0xd60cff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x43583000000000,0x9d770f00042428,0xfe7fcfcc0080112,0xffffff3fcf1dac5] (.node [0x43583000000000,0x9d770f00042428,0xfa6ecccc0080112,0xfbca7c3fcf1dac5] (.node [0x43583000000000,0x9d770f00042428,0xfa4a4ccc0080112,0xffffff3fcf1dac5] (.node [0x43583000000000,0x9c270f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] .nil .nil) .nil) (.node [0x43583000000000,0x9d770f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] .nil .nil)) (.node [0x4358f000c05a80,0x94040f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x43583000000000,0xdf7f3f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] .nil .nil) (.node [0x4378f000000000,0x9d770f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] .nil .nil)))) (.node [0x4933f000c05a80,0x9d770f00042428,0xfa6cc00c0000000,0xff7fcfffc398157] (.node [0x49133000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7fcf3fc318045] (.node [0x49133000c05a80,0x9d770f00042428,0xfa4e40cc0080112,0xff7dc33fc318045] (.node [0x49133000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xff7dc33fc318045] (.node [0x4823f000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x49133000c05a80,0x9d770f00042428,0xfa6cc0cc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x49133000c05a80,0x9f7fcf00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x49133000c05a80,0x9d770f00042428,0xfed973cc0c85b92,0xff7dc33fc318045] .nil .nil) (.node [0x4913f000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x4a0bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x49733000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xff7dc33fc318045] (.node [0x4933f000c05a80,0xfa6ecccc0080112,0xfbfff0fc0042428,0xff7dc33fc318045] (.node [0x4933f000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4973f000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4a2bf000c05a80,0x9d770f00042428,0xf22a8ccc0080112,0xff7dc33fc318045] (.node [0x4a2bf000c05a80,0x95540300000000,0xfa6ecccc0080112,0xfffff3ffc35a46d] .nil .nil) (.node [0x4a2bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)))))) (.node [0x4b7bf000c05a80,0x9c670f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x84640c00000000,0xf3b9bc3c00c253a,0xff7dc33fc318045] (.node [0x4b7b3000000000,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b1bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7fc3ffc318045] (.node [0x4b1bf000c05a80,0x9d770f00042428,0xf739833fc318045,0xfa6ecccc0080112] (.node [0x4b1bf000c05a80,0x84640c00000000,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0x4a6bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b1bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b5bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b5b3000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xff7dc33fc318045] (.node [0x4b3bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7b3000000000,0x9d770f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] .nil .nil))) (.node [0x4b7bf000c05a80,0x5130ff3c398157,0x9d770f00042428,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x5130ff3c398157,0x9d770f00042428,0xfa6cc00c0000000] (.node [0x4b7bf000c05a80,0x5110333c318045,0xfa6ecccc0080112,0xfbfff0fc0042428] (.node [0x4b7bf000000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x5130ff3c398157,0x9d770f00042428,0xfa6ecccc0080112] .nil .nil)) (.node [0x4b7bf000c05a80,0x5913333cf5feed,0x9d770f00042428,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x5130ff3c398157,0x9d770f00042428,0xff7fcfffc398157] .nil .nil) (.node [0x4b7bf000c05a80,0x84040c00000000,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil)))) (.node [0x4b7bf000c05a80,0x95540300000000,0xf6aab3cfc35a46d,0xfa6ecccc0080112] (.node [0x4b7bf000c05a80,0x8d770c00000000,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x84640c00000000,0xfbfffcfc00c253a,0xff7fc3ffc318045] (.node [0x4b7bf000c05a80,0x84640c00000000,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x84640c00000000,0xf739833fc318045,0xfbfffcfc00c253a] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x866ccc00000000,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x94040f00042428,0xfafffccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x94040f00042428,0xfa6ecccc0080112,0xfffff33fc318045] (.node [0x4b7bf000c05a80,0x94040300000000,0xfa6ecccc0080112,0xfffff3ffc35a46d] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x95540300000000,0xf22a8ccc0080112,0xfffff3ffc35a46d] .nil .nil))) (.node [0x4b7bf000c05a80,0x9c070f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x95740f00000000,0xfa6ecccc0080112,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0x95540300000000,0xfb7fccfc0080112,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0x95540300000000,0xfa6ecccc0080112,0xfffff3ffc35a46d] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x95740f00000000,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9c270f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9c270f00042428,0xfa4a4ccc0080112,0xff7dc33fc318045] .nil .nil) (.node [0x4b7bf000c05a80,0x9c270f00042428,0xfe7fcfcc0080112,0xff7dc33fc318045] .nil .nil))))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf728833fc318045,0xfa6ecccc0080112] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf228800c0000000,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x9d570300042428,0xf2288c0c0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d170f00042428,0xfa6ecccc0080112,0xff7fcf3fc318045] (.node [0x4b7bf000c05a80,0x9d170f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d170f00042428,0xfa6ecccc0080112,0xff59433fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d370f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00000000,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770300000000,0xfa6ecccc0080112,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0x9d570f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf20a0ccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf3b9bc3c00c253a,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf22a8ccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf2288ccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf2288c0c0080112,0xff7fc3ffc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf22e8ccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf6aab3cfc35a46d,0xfa6ecccc0080112] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf628830fc318045,0xfb7fccfc0080112] .nil .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf719033fc318045,0xfa6ecccc0080112] .nil .nil)))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa68cccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa484ccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa48400c0000000,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf73d833fc318045,0xfa6ecccc0080112] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf739833fc318045,0xfa6ecccc0080112] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xff7fcf3fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa4e4ccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa4a4ccc0080112,0xff7dc33fc318045] .nil .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa68cccc0080112,0xff68c33fc318045] .nil .nil))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ec0cc0000000,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6cc00c0000000,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6acccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa68cccc0080112,0xfffff33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ccccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0000000,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecc0c0000000,0xff7fcfffc398157] .nil .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfbca7c3fcf1dac5] .nil .nil))))))) (.node [0x4b7bf000c05a80,0xfb7fccfc0080112,0xff7dc33fc318045,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfeffffcc0c85b92,0xff7fcf3fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfaeefccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7fc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff79c33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff68c33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff5d433fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff59433fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff6cc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc3ffc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33c0000000] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dcf3fc318045] .nil .nil))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfffff33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7fcfffc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7fcf3fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7fc3ffc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfffdf33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xffffff3fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfffff3ffc318045] .nil .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa7fcccc0080112,0xff7dc33fc318045] .nil .nil)))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfbfffcfc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfb6eccfc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfafffccc0080112,0xfffff33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfafffccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfafffccc0080112,0xff68c33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfb48403fc318045,0xfe7fcfcc0080112] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfb7fccfc0080112,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfb7fccfc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfb7dc03c0000000,0xff7fcfffc398157] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfbfff0fc0042428,0xff7fcfffc398157] .nil .nil))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfe7fcfcc0080112,0xffffff3fcf1dac5] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfe7dc30c0000000,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfe6ecfcc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfbfffcfc00c253a,0xff7fc3ffc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfe7fcfcc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfeffff0c0c05a80,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfed973cc0c85b92,0xff7dc33fc318045] .nil .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfeffffcc0080112,0xff7dc33fc318045] .nil .nil))))) (.node [0x4b7bf000c05a80,0xdf7fff00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xd60cff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9f7fcf00042428,0xfa6ecccc0080112,0xff59433fc318045] (.node [0x4b7bf000c05a80,0x9f7f0f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d77cf00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xff7dc33fc318045,0xff7fcffc0080112] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9f7fcf00042428,0xfa4840cc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9f7fcf00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9f7fcf00042428,0xfa6ecccc0080112,0xff7fcf3fc318045] (.node [0x4b7bf000c05a80,0x9f7fcf00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0xcf7ffc00c05a80,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil))) (.node [0x4b7bf000c05a80,0xdf7f3f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xdf7f3f00042428,0xfa4a4ccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xdd773f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xd75c3300000000,0xfa6ecccc0080112,0xfffff3ffc35a46d] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0xdf7f3f00042428,0xfa6ecccc0080112,0xfb48403fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0xdf7f3f00042428,0xfe7fcfcc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xdf7f3f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] .nil .nil) (.node [0x4b7bf000c05a80,0xdf7ff300c05a80,0xfa6ecccc0080112,0xfffff3ffc35a46d] .nil .nil)))) (.node [0x4b7bf000c05a80,0xfa6ec0cc0000000,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xf6288f0fcf9dbd7,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xf3b9bc3c00c253a,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xdf7fff00c47ea8,0xfafffccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xfffff33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0xf3b9bc3c00c253a,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0xf6aab3cfc35a46d,0xfa6ecccc0080112,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0xf6aab3cfc35a46d,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) (.node [0x4b7bf000c05a80,0xfa6cc00c0000000,0xfbfff0fc0042428,0xff7fcfffc398157] .nil .nil))) (.node [0x4b7bf000c05a80,0xfa6ecccc0080112,0xfbfff0fc0042428,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0xfa6ecccc0080112,0xfbdf70fc0042428,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xfa6ecccc0080112,0xfb7fccfc0080112,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0xfa6ecccc0080112,0xfb7dc03c0000000,0xfffff3ffc35a46d] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0xfa6ecccc0080112,0xfbfff0fc0042428,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0xfa6ecccc0080112,0xfbfffcfc00c253a,0xff7fc3ffc318045] (.node [0x4b7bf000c05a80,0xfa6ecccc0080112,0xfbfffcfc0042428,0xff7dc33fc318045] .nil .nil) (.node [0x4b7bf000c05a80,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffff3fc0042428] .nil .nil)))))) (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfb4840ffc3da57f,0xff7dc33fc318045] (.node [0x9d770f00042428,0xcf7ffc00c05a80,0xf739833fc318045,0xfa6ecccc0080112] (.node [0x84640c00000000,0xcf7ffc00c05a80,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xfbfffcfc00c253a,0xff7fc3ffc318045] (.node [0x4b7bf000c05a80,0xfbfff0fc0042428,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0xfbfff0fc0042428,0xff7dc33fc318045,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0xfb7fccfc0080112,0xfffff3ffc35a46d] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0xfbfffcfc00c253a,0xff7dc33fc318045,0xff7fc3ffc318045] .nil .nil)) (.node [0x5110333c318045,0x9d770f00042428,0xfa6ecccc0080112,0xfeffff0c0c05a80] (.node [0x4b7bfc00c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xfbfffcfc00c253a,0xff7fcfffc398157,0xfffff3ffc35a46d] .nil .nil) .nil) (.node [0x5b7bf300c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x9d770300000000,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x94040f00042428,0xd60cff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x8d770c00000000,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x866ccc00000000,0x9d770f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x95540300000000,0xdf7ff300c05a80,0xfa6ecccc0080112,0xfffff3ffc35a46d] .nil .nil)) (.node [0x9d770f00042428,0xcf7ff000c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x9d770f00042428,0x9f7fcf00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil) (.node [0x9d770f00042428,0xcf7ffc00c05a80,0xf2288c0c0080112,0xff7dc33fc318045] .nil .nil)))) (.node [0x9d770f00042428,0xdf7ff300c05a80,0xfa6ecccc0080112,0xfffff3ffc35a46d] (.node [0x9d770f00042428,0xd75c3300000000,0xfa6ecccc0080112,0xffffff3fcf1dac5] (.node [0x9d770f00042428,0xcf7ffc00c05a80,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0x9d770f00042428,0xcf7ffc00c05a80,0xfa6ecccc0080112,0xff7fc3ffc318045] (.node [0x9d770f00042428,0xcf7ffc00c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x9d770f00042428,0xd60cff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x9d770f00042428,0xdf7ff300c05a80,0xf628830fc318045,0xfa6ecccc0080112] (.node [0x9d770f00042428,0xdf7ff300c05a80,0xf22a8ccc0080112,0xff7dc33fc318045] (.node [0x9d770f00042428,0xdf7f3f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] .nil .nil) .nil) (.node [0x9d770f00042428,0xdf7ff300c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x9d770f00042428,0xf6bfbf0c0c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x9d770f00042428,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xfffff33fc318045] (.node [0x9d770f00042428,0xdf7fff00c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x9d770f00042428,0xdf7ff300c05a80,0xfb7fccfc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x9d770f00042428,0xdf7fff00c47ea8,0xfafffccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x9d770f00042428,0xfa6cc00c0000000,0xfeffff0c0c05a80,0xff7fcfffc398157] (.node [0x9d770f00042428,0xfa4840cc0080112,0xfed973cc0c85b92,0xff7dc33fc318045] .nil .nil) (.node [0x9d770f00042428,0xfa6ecc0c0000000,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil))))) (.node [0x9d770f00042428,0xfeffffcc0c85b92,0xff7fcfffc398157,0xffffff3fcf1dac5] (.node [0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xffffff3c0c05a80] (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfed973cc0c85b92,0xff7dc33fc318045] (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfe7dc30c0000000,0xffffff3fcf1dac5] (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfbca7c3fcf1dac5,0xffffff3fcf1dac5] (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfbca7c3fcf1dac5,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfe7fcfcc0080112,0xffffff3fcf1dac5] .nil .nil)) (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfeffffcc0c05a80,0xff7dc33fc318045] (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfeffff0c0c05a80,0xff7fcfffc398157] (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfeffff0c0c05a80,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfeffffcc0c85b92,0xff7fcf3fc318045] .nil .nil))) (.node [0x9d770f00042428,0xfeffff0c0c05a80,0xff7dc33fc318045,0xff7fcfffc398157] (.node [0x9d770f00042428,0xfed973cc0c85b92,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x9d770f00042428,0xfe7fcfcc0080112,0xffffff3fcf1dac5] (.node [0x9d770f00042428,0xfe7fcfcc0080112,0xff7dc33fc318045,0xffffff3fcf1dac5] .nil .nil) .nil) (.node [0x9d770f00042428,0xfed973cc0c85b92,0xff7dc33fc318045] .nil .nil)) (.node [0x9d770f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045,0xff7fcf3fc318045] (.node [0x9d770f00042428,0xfeffff0c0c05a80,0xff7fcfffc398157] .nil .nil) (.node [0x9d770f00042428,0xfeffffcc0c85b92,0xff7fcf3fc318045] .nil .nil)))) (.node [0xdf7ff300c05a80,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffff3ffc35a46d] (.node [0xd60cff00c47ea8,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0xcf7ffc00c05a80,0xfa6ecccc0080112,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0x9f7fcf00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x9f7fcf00042428,0xfa6ecccc0080112,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil) .nil) (.node [0xcf7ffc00c05a80,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil)) (.node [0xdf7f3f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xffffff3fcf1dac5] (.node [0xd60cff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) (.node [0xdf7f3f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] .nil .nil))) (.node [0xdf7fff00c47ea8,0xfa6ecccc0080112,0xfffff3ffc35a46d,0xffffff3fcf1dac5] (.node [0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffff33fc318045] (.node [0xdf7fff00c47ea8,0xfa6ecccc0080112,0xfafffccc0080112,0xff7dc33fc318045] (.node [0xdf7ff300c05a80,0xfa6ecccc0080112,0xfffff3ffc35a46d] .nil .nil) .nil) (.node [0xdf7fff00c47ea8,0xfa6ecccc0080112,0xfffff33fc318045] .nil .nil)) (.node [0xdf7fff00c47ea8,0xfbfffcfc00c253a,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0xdf7fff00c47ea8,0xfafffccc0080112,0xff7dc33fc318045] .nil .nil) (.node [0xfa6ecccc0080112,0xfbfff0fc0042428,0xfeffff0c0c05a80,0xff7dc33fc318045] .nil .nil))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem cl3 : Closed 3 tr3 := closed_next 2 (by decide) _ _ cl2 (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def tr4 : BinaryTree (List W) := (.node [0x4b7bf000c05a80,0x8c670c00042428,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x19130300042428,0x4b7bf000c05a80,0x9d770f00042428,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0x8230c00042428,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x2480000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x20cc00080112,0x4b7bf000c05a80,0x9d770f00042428,0xf2288c0c0080112,0xff7dc33fc318045] (.node [0xc000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0xc00080112,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0xc00042428,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x0,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0xc000080112,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x20cc00080112,0x4b7bf000c05a80,0x5110333c318045,0x9d770f00042428,0xfa6ecccc0080112] (.node [0x20c000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x200c00000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x20cc00080112,0x4b7bf000c05a80,0x5110333c318045,0x9d770f00042428,0xff7dc33fc318045] .nil .nil))) (.node [0x20cc00080112,0x4b7bf000c05a80,0x9d770f00042428,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0x20cc00080112,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x20cc00080112,0x4b7bf000c05a80,0x9d770f00042428,0xfa6cc00c0000000,0xff7dc33fc318045] (.node [0x20cc00080112,0x4b7bf000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x20cc00080112,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7fcfffc398157] .nil .nil)) (.node [0x1500000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x600000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x20cc00080112,0x4b7bf000c05a80,0x9d770f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x208c000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)))) (.node [0x268c000000000,0x9d770f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x268c000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x268c000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xff7dc33fc318045] (.node [0x268c000000000,0x4b7bf000c05a80,0x9d170f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x268c000000000,0x49133000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x268c000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff59433fc318045] .nil .nil)) (.node [0x268c000000000,0x4b7bf000c05a80,0x9f7fcf00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x268c000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x268c000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7fcf3fc318045] .nil .nil) .nil) (.node [0x268c000000000,0x9d770f00042428,0xfa6ecccc0080112,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil))) (.node [0x8230c00042428,0x19130300042428,0x4b7bf000c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x8030000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x8030000042428,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x268cc00080112,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x8230000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x8230c00042428,0x4b7bf000c05a80,0x95540300000000,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x8230c00042428,0x4b7bf000c05a80,0x94040f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) (.node [0x8230c00042428,0x4b7bf000c05a80,0x9d770f00042428,0xf628830fc318045,0xfa6ecccc0080112] .nil .nil))))) (.node [0x9730000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa68cccc0080112,0xff7dc33fc318045] (.node [0x823c000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] (.node [0x823c000c05a80,0x4208f000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x8230c00042428,0x4b7bf000c05a80,0xf628830fc318045,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x8230c00042428,0x4b7bf000c05a80,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x8230c00042428,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfffff3ffc35a46d] .nil .nil) .nil) (.node [0x8230c00042428,0x4b7bf000c05a80,0xfa6ecccc0080112,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil)) (.node [0x823c000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb48403fc318045] (.node [0x823c000c05a80,0x49133000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x823c000c05a80,0x43583000000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x823c000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x823cc00c47ea8,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x823c000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x823c000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb48403fc318045,0xff7dc33fc318045] (.node [0x823c000c05a80,0x9d770f00042428,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x823cc000c253a,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x9730000000000,0x4208f000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x9130000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x823cc00c85b92,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x9730000000000,0x4b7bf000c05a80,0x94040f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)))) (.node [0xa6bc000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x9730000000000,0x4b7bf000c05a80,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x9730000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfffff33fc318045] (.node [0x9730000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x9730000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff68c33fc318045] .nil .nil) .nil) (.node [0x9730000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfafffccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x9730c00042428,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x9730000000000,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x9730000000000,0x9d770f00042428,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x973c000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x19130300042428,0x4b7bf000c05a80,0x84640c00000000,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x1000033c318045,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x10000300042428,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0xb7bc000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x11100300000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x19130300042428,0x4b7bf000c05a80,0x9d770f00042428,0xf2288c0c0080112,0xff7dc33fc318045] (.node [0x19130300042428,0x4b7bf000c05a80,0x94040f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) (.node [0x19130300042428,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)))))) (.node [0x4933f000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4268f000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x41103000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x19330f00042428,0x4b7bf000c05a80,0xfa6cc00c0000000,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x19130300042428,0x4b7bf000c05a80,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffff3ffc35a46d] (.node [0x19130300042428,0x4b7bf000c05a80,0xf2288c0c0080112,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x19130300042428,0x4b7bf000c05a80,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x19330f00042428,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x40003000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x19730300042428,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x19330f00042428,0x4b7bf000c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4000303c318045,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x4208f000c05a80,0x4b7bf000c05a80,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4208f000c05a80,0x4b7bf000c05a80,0x94040f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4208f000c05a80,0x49133000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x42083000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4208f000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4208f000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x4208f000c05a80,0x94040f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4208f000c05a80,0x94040f00042428,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4208f000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xffffff3fcf1dac5] .nil .nil)))) (.node [0x4358f000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x43583000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] (.node [0x43583000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb48403fc318045] (.node [0x43583000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa4a4ccc0080112,0xff7dc33fc318045] (.node [0x43583000000000,0x4b7bf000c05a80,0x9c270f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x43583000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x43583000000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xffffff3fcf1dac5] (.node [0x43583000000000,0x4b7bf000c05a80,0xdf7f3f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x43583000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfe7fcfcc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x43583000000000,0x9d770f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] .nil .nil))) (.node [0x49133000c05a80,0x9d770f00042428,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x49133000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x49133000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xff7dc33fc318045] (.node [0x4378f000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x49133000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil)) (.node [0x49133000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xff7dc33fc318045] (.node [0x49133000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) (.node [0x49133000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xffffff3fcf1dac5] .nil .nil))))) (.node [0x4b7bf000c05a80,0x5110333c318045,0x9d770f00042428,0xfa6ecccc0080112,0xffffff3fcf1dac5] (.node [0x4b5b3000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4a2bf000c05a80,0x95540300000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x49733000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4933f000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4933f000c05a80,0x9d770f00042428,0xfa6cc00c0000000,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4a2bf000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b1bf000c05a80,0x84640c00000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b1bf000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4a2bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b1bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x4b7bf000c05a80,0x5110333c318045,0x9d770f00042428,0xf628830fc318045,0xfa6ecccc0080112] (.node [0x4b7bf000c05a80,0x4b7bfc00c47ea8,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7b3000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x4b7bfc00c85b92,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x5110333c318045,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x5110333c318045,0x9d770f00042428,0xfa6ecccc0080112,0xfb48403fc318045] (.node [0x4b7bf000c05a80,0x5110333c318045,0x9d770f00042428,0xfa6cc00c0000000,0xfa6ecccc0080112] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x5110333c318045,0x9d770f00042428,0xfa6ecccc0080112,0xfffff3ffc35a46d] .nil .nil)))) (.node [0x4b7bf000c05a80,0x84640c00000000,0x9d770f00042428,0xf2288c0c0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x5913333cf1dac5,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x59133300c47ea8,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x5358333c318045,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x5110333c318045,0x9d770f00042428,0xff7dc33fc318045,0xff7fcfffc398157] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x5913333c35a46d,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x84040c00000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x5b7bf33cf1dac5,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x5b7bf300c47ea8,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x84440000000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x4b7bf000c05a80,0x84640c00000000,0xfa6ecccc0080112,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x84640c00000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7fc3ffc318045] (.node [0x4b7bf000c05a80,0x84640c00000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x84640c00000000,0x9d770f00042428,0xf739833fc318045,0xfa6ecccc0080112] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x84640c00000000,0x9d770f00042428,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x8464cc00080112,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x84640c00000000,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil) (.node [0x4b7bf000c05a80,0x866ccc00000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))))))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb48403fc318045,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf2288c0c0080112,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d570300042428,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x95540300000000,0x9d770f00042428,0xfa6ecccc0080112,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0x94040f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0x94040f00042428,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x94040300000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x8d770c00000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x94040f00042428,0xfa6ecccc0080112,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x95540300000000,0x9d770f00042428,0xf628830fc318045,0xfa6ecccc0080112] (.node [0x4b7bf000c05a80,0x95540300000000,0x9d770f00042428,0xf22a8ccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x94640f00042428,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x95540300000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x4b7bf000c05a80,0x95740f00000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x95540300000000,0xfa6ecccc0080112,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0x95540300000000,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0x95540300000000,0x9d770f00042428,0xfb7fccfc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x95540f00042428,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d170f00042428,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9c270f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9c270f00042428,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d170f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xdd773f3c35a46d,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0x9f7fcf00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0x9d77cf000c253a,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770300000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0x9d77cf00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xd75c3300000000,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xd554333c318045,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xcf7ffc00c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xdd773f00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf208000fc318045,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xdf7ff300c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xdf7f3f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf208000c0080112,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf2288c0c0080112,0xfa4840cc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf228800c0000000,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf2288c0c0080112,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xff7dc33fc318045,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf6288f0fc398157,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf628830fc318045,0xfa6ecccc0080112,0xfb48403fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf22a8ccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf22a8ccc0080112,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf2288c0c0080112,0xff7dc33fc318045,0xff7fcfffc398157] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf22e8c0c0080112,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf628830fc318045,0xfa6ecccc0080112,0xffffff3fcf1dac5] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf628830fc318045,0xfa6ecccc0080112,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf628830fc318045,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf6288f0c0c85b92,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf739833fc318045,0xfa6ecccc0080112] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf6bfbf0c0c85b92,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf63d830fc318045,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf6288f0fcf1dac5,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf6bfbf0fcf1dac5,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa48400c0000000,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf739833fc318045,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil)))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6cc0cc0080112,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa68cccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa4e40cc0080112,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa4a4ccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa4a4ccc0080112,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa68cccc0080112,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6cc00c0000000,0xff7dc33fc318045,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6cc00c0000000,0xfa6ecccc0080112,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6cc00c0000000,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6cc00c0000000,0xff7fcfffc398157] .nil .nil))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfaeefccc00c253a,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecc0c0000000,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ec0cc0000000,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ccc0c0080112,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfafffccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfaeefccc0c85b92,0xff7dc33fc318045] .nil .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb48403fc318045,0xff7dc33fc318045] .nil .nil)))))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xffffff3fcf1dac5] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfeffff0c0c05a80,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb7fccfc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb5d403fc318045,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb4840ffc35a46d,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb4840fc00c253a,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb48403fc318045,0xfffff3ffc35a46d] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb4840ffc398157,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb6eccffc398157,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb6eccfc00c253a,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb6cc03fc318045,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb7dc03c0000000,0xff7dc33fc318045] .nil .nil))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfe6cc30fc318045,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfbfff0fc0042428,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfbdf70ffc35a46d,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfbdf70fc00c253a,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfe7dc30c0000000,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfe6ecfcfc398157,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfe6ecfcc0c85b92,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfe7fcfcc0080112,0xff7dc33fc318045] .nil .nil)))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xff7dcf3fc398157] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff68c33fc318045,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff59433fc318045,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff59433fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff68c33fc318045] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xff7dc3ffc35a46d] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xff7dc3ffc398157] .nil .nil))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffdf33fc35a46d] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xff7fcf3fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xff7fc3ffc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xff7dcf3fcf1dac5] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xff7fcfffc398157] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffff33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffdf33fcf1dac5] .nil .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffff3ffc35a46d] .nil .nil))))) (.node [0x4b7bf000c05a80,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfffff3ffc35a46d,0xffffff3fcf1dac5] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7fc3ffc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xffffffffcf5feed] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xffffffffc3da57f] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffffffc0cc7fba] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xffffffffcf9dbd7] .nil .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7fcfffc398157,0xffffff3fcf1dac5] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7fcfffc398157,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7fcf3fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfffff33fc318045] .nil .nil))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfe7fcfcc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfbfffcfc00c253a,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfb7fccfc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfafffccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfbfffcfc00c253a,0xff7dc33fc318045,0xff7fcfffc398157] .nil .nil)) (.node [0x4b7bf000c05a80,0x9f7fcf00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfeffffcc0c85b92,0xff7dc33fc318045,0xff7fcfffc398157] .nil .nil) (.node [0x4b7bf000c05a80,0xdf7f3f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)))) (.node [0x9d770f00042428,0xcf7ffc00c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xfa6ecccc0080112,0xfbfff0fc0042428,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xf628830fc318045,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffff3ffc35a46d] (.node [0x4b7bf000c05a80,0xf2288c0c0080112,0xfa6ecccc0080112,0xfbfffcfc00c253a,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffff3ffc35a46d] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0xfa6cc00c0000000,0xfa6ecccc0080112,0xfbfff0fc0042428,0xff7dc33fc318045] .nil .nil)) (.node [0x94040f00042428,0x9d770f00042428,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x84640c00000000,0x9d770f00042428,0xcf7ffc00c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0xfa6ecccc0080112,0xfbfffcfc00c253a,0xff7dc33fc318045,0xfffff3ffc35a46d] .nil .nil) .nil) (.node [0x95540300000000,0x9d770f00042428,0xdf7ff300c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil))) (.node [0x9d770f00042428,0xfa6cc00c0000000,0xfa6ecccc0080112,0xfeffff0c0c05a80,0xff7dc33fc318045] (.node [0x9d770f00042428,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045,0xffffff3fcf1dac5] (.node [0x9d770f00042428,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x9d770f00042428,0xdf7ff300c05a80,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x9d770f00042428,0xfa4840cc0080112,0xfa6ecccc0080112,0xfeffffcc0c85b92,0xff7dc33fc318045] .nil .nil)) (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfeffff0c0c05a80,0xff7dc33fc318045] (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfb48403fc318045,0xff7dc33fc318045,0xffffff3fcf1dac5] .nil .nil) (.node [0x9d770f00042428,0xfa6ecccc0080112,0xfeffffcc0c85b92,0xff7dc33fc318045,0xffffff3fcf1dac5] .nil .nil))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem cl4 : Closed 4 tr4 := closed_next 3 (by decide) _ _ cl3 (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def tr5 : BinaryTree (List W) := (.node [0x4b7bf000c05a80,0x95540300000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4208f000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x823c000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x268c000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x20cc00080112,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) (.node [0x8230c00042428,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)) (.node [0x19130300042428,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x9730000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil)) (.node [0x4b7bf000c05a80,0x5110333c318045,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x49133000c05a80,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x43583000000000,0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x94040f00042428,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x84640c00000000,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil))) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfb48403fc318045,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf628830fc318045,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xf2288c0c0080112,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xdf7fff00c47ea8,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6cc00c0000000,0xfa6ecccc0080112,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa4840cc0080112,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil) .nil)) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xff7fcfffc398157] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfeffffcc0c85b92,0xff7dc33fc318045] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xfbfffcfc00c253a,0xff7dc33fc318045] .nil .nil) .nil) (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xffffff3fcf1dac5] (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045,0xfffff3ffc35a46d] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem cl5 : Closed 5 tr5 := closed_next 4 (by decide) _ _ cl4 (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def tr6 : BinaryTree (List W) := (.node [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045] .nil .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem cl6 : Closed 6 tr6 := closed_next 5 (by decide) _ _ cl5 (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def core : List W := [0x4b7bf000c05a80,0x9d770f00042428,0xfa6ecccc0080112,0xff7dc33fc318045]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem reject (t : W) (h : t = goal ∨ t = ~~~goal) : ¬ build basicOps t 6 core.toFinset := no_build 6 tr6 core (by decide) (by decide) cl6 (by decide +kernel) t h
end Research.Dec122469
namespace Research.Dec122469
open Research.Dec122469.Binary
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
def foldPair (i : Fin 30) (j : Fin 60) : Fin 60 := if j.val = i.val then 0 else if j.val = 30+i.val then 30 else j
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
def ws0 : List W := [0x8f7dc33e0318045, 0x100000000000000, 0x200000000000000, 0x400000000000000, 0x1a6ecccc4080112, 0x800000000000000, 0x69d770f18042428, 0x4b7bf000c05a80]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
def ws1 : List W := [0x9f7dc33e4318045, 0x200000000000000, 0x400000000000000, 0x1a6ecccc0080112, 0x800000000000000, 0x69d770f18042428, 0x4b7bf000c05a80]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
def ws2 : List W := [0xbf7dc33ec318045, 0x400000000000000, 0x3a6ecccc0080112, 0x800000000000000, 0x49d770f10042428, 0x4b7bf000c05a80]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
def ws3 : List W := [0xff7dc33fc318045, 0x7a6ecccc0080112, 0x800000000000000, 0x9d770f00042428, 0x4b7bf000c05a80]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
def ws4 : List W := [0xff7dc33fc318045, 0xfa6ecccc0080112, 0x9d770f00042428, 0x4b7bf000c05a80]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem lift_budget {t : W} {A : Finset W} {k m : ℕ} (h : k ≤ m) (b : build basicOps t k A) : build basicOps t m A := by
  induction h with
  | refl => exact b
  | step _ ih => exact Or.inl ih
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem no4 (t : W) (h : t = goal ∨ t = ~~~goal) : ¬ build basicOps t 6 ws4.toFinset := by
  rw [show ws4.toFinset = core.toFinset by decide +kernel]
  exact reject t h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem no3 (t : W) (h : t = goal ∨ t = ~~~goal) (b : build basicOps t 7 ws3.toFinset) : False := by
  let σ := foldPair 29
  have hd : differs 29 t := by rcases h with rfl|rfl <;> unfold differs <;> decide +kernel
  have hn : ¬ IsConst (pull σ t) := by rcases h with rfl|rfl <;> unfold IsConst <;> decide +kernel
  have init : ∀ w ∈ ws3.toFinset, holds ws4.toFinset (pull σ w) := by
    intro w hw
    simp only [ws3, List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inr ⟨0xff7dc33fc318045,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0xfa6ecccc0080112,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inl (by decide +kernel)
    · exact .inr (.inr ⟨0x9d770f00042428,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x4b7bf000c05a80,by decide +kernel,.inl (by decide +kernel)⟩)
  have res : true = true → ∀ w ∈ ws3.toFinset, differs 29 w → IsConst (pull σ w) := by
    intro _ w hw
    simp only [ws3, List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl <;> unfold differs IsConst <;> decide +kernel
  obtain ⟨u,l,hu,run,le⟩ := transport b σ 29 hd hn ws4.toFinset init true res
  apply no4 u _ (lift_budget (by change l+1 ≤ 7 at le; omega) run)
  rcases h with rfl|rfl <;> rcases hu with rfl|rfl <;> first | exact .inl (by decide +kernel) | exact .inr (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem no2 (t : W) (h : t = goal ∨ t = ~~~goal) (b : build basicOps t 8 ws2.toFinset) : False := by
  let σ := foldPair 28
  have hd : differs 28 t := by rcases h with rfl|rfl <;> unfold differs <;> decide +kernel
  have hn : ¬ IsConst (pull σ t) := by rcases h with rfl|rfl <;> unfold IsConst <;> decide +kernel
  have init : ∀ w ∈ ws2.toFinset, holds ws3.toFinset (pull σ w) := by
    intro w hw
    simp only [ws2, List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inr ⟨0xff7dc33fc318045,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inl (by decide +kernel)
    · exact .inr (.inr ⟨0x7a6ecccc0080112,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x800000000000000,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x9d770f00042428,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x4b7bf000c05a80,by decide +kernel,.inl (by decide +kernel)⟩)
  have res : true = true → ∀ w ∈ ws2.toFinset, differs 28 w → IsConst (pull σ w) := by
    intro _ w hw
    simp only [ws2, List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold differs IsConst <;> decide +kernel
  obtain ⟨u,l,hu,run,le⟩ := transport b σ 28 hd hn ws3.toFinset init true res
  apply no3 u _ (lift_budget (by change l+1 ≤ 8 at le; omega) run)
  rcases h with rfl|rfl <;> rcases hu with rfl|rfl <;> first | exact .inl (by decide +kernel) | exact .inr (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem no1 (t : W) (h : t = goal ∨ t = ~~~goal) (b : build basicOps t 9 ws1.toFinset) : False := by
  let σ := foldPair 27
  have hd : differs 27 t := by rcases h with rfl|rfl <;> unfold differs <;> decide +kernel
  have hn : ¬ IsConst (pull σ t) := by rcases h with rfl|rfl <;> unfold IsConst <;> decide +kernel
  have init : ∀ w ∈ ws1.toFinset, holds ws2.toFinset (pull σ w) := by
    intro w hw
    simp only [ws1, List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inr ⟨0xbf7dc33ec318045,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inl (by decide +kernel)
    · exact .inr (.inr ⟨0x400000000000000,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x3a6ecccc0080112,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x800000000000000,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x49d770f10042428,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x4b7bf000c05a80,by decide +kernel,.inl (by decide +kernel)⟩)
  have res : true = true → ∀ w ∈ ws1.toFinset, differs 27 w → IsConst (pull σ w) := by
    intro _ w hw
    simp only [ws1, List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold differs IsConst <;> decide +kernel
  obtain ⟨u,l,hu,run,le⟩ := transport b σ 27 hd hn ws2.toFinset init true res
  apply no2 u _ (lift_budget (by change l+1 ≤ 9 at le; omega) run)
  rcases h with rfl|rfl <;> rcases hu with rfl|rfl <;> first | exact .inl (by decide +kernel) | exact .inr (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem no0 (t : W) (h : t = goal ∨ t = ~~~goal) (b : build basicOps t 10 ws0.toFinset) : False := by
  let σ := foldPair 26
  have hd : differs 26 t := by rcases h with rfl|rfl <;> unfold differs <;> decide +kernel
  have hn : ¬ IsConst (pull σ t) := by rcases h with rfl|rfl <;> unfold IsConst <;> decide +kernel
  have init : ∀ w ∈ ws0.toFinset, holds ws1.toFinset (pull σ w) := by
    intro w hw
    simp only [ws0, List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inr ⟨0x9f7dc33e4318045,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inl (by decide +kernel)
    · exact .inr (.inr ⟨0x200000000000000,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x400000000000000,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x1a6ecccc0080112,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x800000000000000,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x69d770f18042428,by decide +kernel,.inl (by decide +kernel)⟩)
    · exact .inr (.inr ⟨0x4b7bf000c05a80,by decide +kernel,.inl (by decide +kernel)⟩)
  have res : true = true → ∀ w ∈ ws0.toFinset, differs 26 w → IsConst (pull σ w) := by
    intro _ w hw
    simp only [ws0, List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold differs IsConst <;> decide +kernel
  obtain ⟨u,l,hu,run,le⟩ := transport b σ 26 hd hn ws1.toFinset init true res
  apply no1 u _ (lift_budget (by change l+1 ≤ 10 at le; omega) run)
  rcases h with rfl|rfl <;> rcases hu with rfl|rfl <;> first | exact .inl (by decide +kernel) | exact .inr (by decide +kernel)
end Research.Dec122469
namespace Research.Dec122469
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def mask (a : ℕ) (i : Fin 8) := a.testBit i.val
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def circuit : Circuit := ⟨[
  ⟨.or, [0,2]⟩,
  ⟨.or, [0,1]⟩,
  ⟨.or, [8,3]⟩,
  ⟨.or, [5,4]⟩,
  ⟨.and, [6,7]⟩,
  ⟨.or, [12,10]⟩,
  ⟨.or, [6,7]⟩,
  ⟨.or, [5,14]⟩,
  ⟨.and, [13,15]⟩,
  ⟨.or, [14,9]⟩,
  ⟨.and, [11,17]⟩,
  ⟨.or, [18,16]⟩],19⟩
end Research.Dec122469
namespace Research.Dec122469
open PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
def formula (x : Fin 8 → Bool) : Bool :=
  let w8 := GateOp.eval .or [(x 0),(x 2)]
  let w9 := GateOp.eval .or [(x 0),(x 1)]
  let w10 := GateOp.eval .or [w8,(x 3)]
  let w11 := GateOp.eval .or [(x 5),(x 4)]
  let w12 := GateOp.eval .and [(x 6),(x 7)]
  let w13 := GateOp.eval .or [w12,w10]
  let w14 := GateOp.eval .or [(x 6),(x 7)]
  let w15 := GateOp.eval .or [(x 5),w14]
  let w16 := GateOp.eval .and [w13,w15]
  let w17 := GateOp.eval .or [w14,w9]
  let w18 := GateOp.eval .and [w11,w17]
  let w19 := GateOp.eval .or [w18,w16]
  w19

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem circuit_formula (x : Fin 8 → Bool) : circuit.eval (List.ofFn x) = formula x := by rfl
end Research.Dec122469
namespace Research.Dec122469
open PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem edge_cases (x : Fin 8 → Bool) : target x = true ↔
    (x 0 = true ∧ x 4 = true) ∨ (x 1 = true ∧ x 4 = true) ∨ (x 0 = true ∧ x 5 = true) ∨ (x 1 = true ∧ x 5 = true) ∨ (x 2 = true ∧ x 5 = true) ∨ (x 3 = true ∧ x 5 = true) ∨ (x 0 = true ∧ x 6 = true) ∨ (x 2 = true ∧ x 6 = true) ∨ (x 3 = true ∧ x 6 = true) ∨ (x 4 = true ∧ x 6 = true) ∨ (x 5 = true ∧ x 6 = true) ∨ (x 0 = true ∧ x 7 = true) ∨ (x 2 = true ∧ x 7 = true) ∨ (x 3 = true ∧ x 7 = true) ∨ (x 4 = true ∧ x 7 = true) ∨ (x 5 = true ∧ x 7 = true) ∨ (x 6 = true ∧ x 7 = true) := by
  unfold target
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,ha,hb⟩
    change i < 17 at hi
    interval_cases i
    · apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨ha,hb⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      exact ⟨ha,hb⟩
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact ⟨0,by decide,ha,hb⟩
    · exact ⟨1,by decide,ha,hb⟩
    · exact ⟨2,by decide,ha,hb⟩
    · exact ⟨3,by decide,ha,hb⟩
    · exact ⟨4,by decide,ha,hb⟩
    · exact ⟨5,by decide,ha,hb⟩
    · exact ⟨6,by decide,ha,hb⟩
    · exact ⟨7,by decide,ha,hb⟩
    · exact ⟨8,by decide,ha,hb⟩
    · exact ⟨9,by decide,ha,hb⟩
    · exact ⟨10,by decide,ha,hb⟩
    · exact ⟨11,by decide,ha,hb⟩
    · exact ⟨12,by decide,ha,hb⟩
    · exact ⟨13,by decide,ha,hb⟩
    · exact ⟨14,by decide,ha,hb⟩
    · exact ⟨15,by decide,ha,hb⟩
    · exact ⟨16,by decide,ha,hb⟩
end Research.Dec122469
namespace Research.Dec122469
set_option maxRecDepth 16000 in
def fast (x : Fin 8 → Bool) := (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
set_option maxRecDepth 16000 in
theorem eval_fast (x : Fin 8 → Bool) : target x = fast x := by
  apply Bool.eq_iff_iff.mpr
  change target x = true ↔ fast x = true
  rw [edge_cases]
  simp only [fast, Bool.or_eq_true, Bool.and_eq_true, or_assoc]
end Research.Dec122469
namespace Research.Dec122469
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem witness (x : Fin 8 → Bool) : circuit.eval (List.ofFn x) = target x := by
  rw [circuit_formula, eval_fast]
  simp only [formula, fast, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    id_eq, Bool.and_true, Bool.or_false]
  generalize x 0 = b0
  generalize x 1 = b1
  generalize x 2 = b2
  generalize x 3 = b3
  generalize x 4 = b4
  generalize x 5 = b5
  generalize x 6 = b6
  generalize x 7 = b7
  revert b0 b1 b2 b3 b4 b5 b6 b7
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem monotone : ∀ g ∈ circuit.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem size : circuit.gates.length = 12 := rfl
end Research.Dec122469
namespace Research.Dec122469
open Research.Dec122469.Binary PEqualNP.CircuitLowerBounds
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem probe (k : Fin 60) :
    fast (fun i : Fin 8 => bit k (ws0.getD i.val 0)) = bit k goal := by
  fin_cases k <;> rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lower_binary (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = fast x) :
    10 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ ws0, holds ws0.toFinset u := fun u hu =>
    .inr (.inr ⟨u,List.mem_toFinset.mpr hu,.inl rfl⟩)
  have evaluate (k : Fin 60) :
      (gs.foldl step (ws0.map (bit k))).getD o false = bit k goal := by
    let x (i : Fin 8) : Bool := bit k (ws0.getD i.val 0)
    have same : List.ofFn x = ws0.map (bit k) := by
      apply List.ext_getElem
      · simp [ws0]
      · intro i hi hj
        have hlt : i < ws0.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (ws0.map (bit k)) = bit k goal
    rw [← same, he]
    exact probe k
  obtain ⟨t,ht,run⟩ := compile gs o hg ws0 ws0.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a ws0.toFinset) : build basicOps t b ws0.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact no0 t ht (lift low run)

end Research.Dec122469
open PEqualNP.CircuitLowerBounds in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem Research.Dec122469 :
∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o hg _ hf
  by_cases hn : ∃ g ∈ gs, g.op = .not
  · obtain ⟨g,hm,heq⟩ := hn
    have strict : Research.Dec122469.Binary.binaryCost gs < gs.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨g,hm,by simp [Research.Dec122469.Binary.isBinary,heq]⟩
    have lb := Research.Dec122469.lower_binary gs o hg (fun x => (hf x).trans (Research.Dec122469.eval_fast x))
    refine ⟨Research.Dec122469.circuit.gates,Research.Dec122469.circuit.output,Research.Dec122469.monotone,?_,Research.Dec122469.witness⟩
    rw [Research.Dec122469.size]
    omega
  · refine ⟨gs,o,?_,le_rfl,hf⟩
    intro g hm
    obtain ⟨ops,arity⟩ := hg g hm
    exact ⟨ops.imp_right (fun e => e.resolve_right (fun h => hn ⟨g,hm,h⟩)),arity⟩

theorem Research.Dec122469.exact_negation : ¬ (¬ (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true))) := fun h => h Research.Dec122469
#print axioms Research.Dec122469.exact_negation
#print axioms Research.Dec122469.lower_binary
