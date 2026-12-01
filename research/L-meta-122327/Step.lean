import Strong
namespace Research.Core122327
open Binary
set_option maxHeartbeats 0
set_option maxRecDepth 12000
def strongRow (k : Nat) (tr : BinaryTree (List W)) (ws : List W) : Bool :=
  if separated ws then !doneTest ws && (children k ws).all (fun child =>
    if decide child.Nodup && separated child then containsKey child tr else true) else true
theorem strong_next (k : Nat) (hk : k < 9) (tr next : BinaryTree (List W))
    (hnext : Closed k next) (hc : everyKey (strongRow k next) tr = true) :
    Closed (k+1) tr := by
  intro g hg ws hn hl hm h
  have hy := every_at tr hc hm
  rw [strongRow, separated_live hg h] at hy
  simp only [ite_true,Bool.and_eq_true,List.all_eq_true] at hy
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
      have nd := hp'.nodup_iff.mpr hnd
      have liveChild : live basicOps g k (ordered (z :: kept)).toFinset := by rwa [perm_set hp']
      have member := hy.2 _ mem
      simp only [nd, separated_live hg liveChild, decide_true, Bool.true_and, ite_true] at member
      exact hnext g hg _ nd sz member liveChild
    rcases hm with direct | swap
    · exact go hp direct hs hz
    · exact go (hp.trans (.swap _ _ _)) swap (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)


theorem close_root {k : ℕ} {a : List W} {l r : BinaryTree (List W)}
    (atA : ∀ g : W, g = goal ∨ g = ~~~goal → ¬ live basicOps g k a.toFinset)
    (hl : Closed k l) (hr : Closed k r) : Closed k (.node a l r) := by
  intro g hg ws hn sz hm
  simp only [containsKey] at hm
  split at hm
  next eq => simpa [eq] using atA g hg
  next =>
    split at hm
    · exact hl g hg ws hn sz hm
    · exact hr g hg ws hn sz hm

theorem close_empty (k : ℕ) : Closed k .nil := by
  intro g hg ws hn sz hm
  simp [containsKey] at hm

end Research.Core122327
#print axioms Research.Core122327.strong_next
