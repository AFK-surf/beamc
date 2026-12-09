/-
Bulk set operations of `lower_rt::stackmap_check`: `insert_all`, `remove_all`,
`insert_succ_live` and the membership count `count_members`.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Set
import BeamcProofs.Opt.EscapeLoop

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-- Value ids of a slice as naturals. -/
def ids (vs : List ssa.ValId) : Finset Nat := (vs.map (·.val)).toFinset

theorem ids_take_succ (vs : List ssa.ValId) (k : Nat) (h : k < vs.length) :
    ids (vs.take (k + 1)) = insert (vs[k]).val (ids (vs.take k)) := by
  have take : vs.take (k + 1) = vs.take k ++ [vs[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  rw [take]
  ext u
  simp only [ids, List.map_append, List.toFinset_append, Finset.mem_union, Finset.mem_insert,
    List.mem_toFinset, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem insert_all_spec {f : ssa.SsaFunction} {st st' : LC} {vs : Slice ssa.ValId}
    (inv : Inv f st) (run : lower_rt.stackmap_check.insert_all st f vs = ok st') :
    Inv f st' ∧ st'.tag = st.tag ∧ members st' = members st ∪ ids vs.val := by
  unfold lower_rt.stackmap_check.insert_all lower_rt.stackmap_check.insert_all_loop at run
  refine loop_success _
    (fun (p : LC × Usize) => Inv f p.1 ∧ p.1.tag = st.tag ∧ p.2.val ≤ vs.val.length ∧
      members p.1 = members st ∪ ids (vs.val.take p.2.val))
    (fun r => Inv f r ∧ r.tag = st.tag ∧ members r = members st ∪ ids vs.val)
    ?_ ?_ _ _ ⟨inv, rfl, Nat.zero_le _, by simp [ids]⟩ run
  · rintro ⟨cur, i⟩ ⟨nxt, i'⟩ ⟨curInv, curTag, bound, curMem⟩ step
    dsimp only at bound curMem ⊢
    simp only [lower_rt.stackmap_check.insert_all_loop.body] at step
    split at step
    · rename_i inside
      rw [bind_eq_ok] at step
      obtain ⟨x, read, step⟩ := step
      obtain ⟨insideX, rfl⟩ := sidx_ok _ _ _ read
      rw [bind_eq_ok] at step
      obtain ⟨cur', ins, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨i2, add, step⟩ := step
      cases Result.ok_injective step
      obtain ⟨inv', tag', mem'⟩ := lc_insert_spec curInv ins
      have := add1_ok _ _ add
      have inside' : i.val < vs.val.length := by scalar_tac
      refine ⟨inv', tag'.trans curTag, by omega, ?_⟩
      rw [mem', curMem, this, ids_take_succ _ _ insideX]
      ext u
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
    · simp at step
  · rintro ⟨cur, i⟩ r ⟨curInv, curTag, bound, curMem⟩ step
    dsimp only at bound curMem ⊢
    simp only [lower_rt.stackmap_check.insert_all_loop.body] at step
    split at step
    · rename_i inside
      repeat (rw [bind_eq_ok] at step; obtain ⟨_, _, step⟩ := step)
      simp at step
    · rename_i outside
      cases Result.ok_injective step
      replace outside : ¬ i.val < vs.val.length := by scalar_tac
      refine ⟨curInv, curTag, ?_⟩
      rw [curMem, List.take_of_length_le (by omega)]

theorem remove_all_spec {f : ssa.SsaFunction} {st st' : LC} {vs : Slice ssa.ValId}
    (inv : Inv f st) (run : lower_rt.stackmap_check.remove_all st f vs = ok st') :
    Inv f st' ∧ st'.tag = st.tag ∧ members st' = members st \ ids vs.val := by
  unfold lower_rt.stackmap_check.remove_all lower_rt.stackmap_check.remove_all_loop at run
  refine loop_success _
    (fun (p : LC × Usize) => Inv f p.1 ∧ p.1.tag = st.tag ∧ p.2.val ≤ vs.val.length ∧
      members p.1 = members st \ ids (vs.val.take p.2.val))
    (fun r => Inv f r ∧ r.tag = st.tag ∧ members r = members st \ ids vs.val)
    ?_ ?_ _ _ ⟨inv, rfl, Nat.zero_le _, by simp [ids]⟩ run
  · rintro ⟨cur, i⟩ ⟨nxt, i'⟩ ⟨curInv, curTag, bound, curMem⟩ step
    dsimp only at bound curMem ⊢
    simp only [lower_rt.stackmap_check.remove_all_loop.body] at step
    split at step
    · rename_i inside
      rw [bind_eq_ok] at step
      obtain ⟨x, read, step⟩ := step
      obtain ⟨insideX, rfl⟩ := sidx_ok _ _ _ read
      rw [bind_eq_ok] at step
      obtain ⟨cur', rem, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨i2, add, step⟩ := step
      cases Result.ok_injective step
      obtain ⟨inv', tag', mem'⟩ := lc_remove_spec curInv rem
      have := add1_ok _ _ add
      have inside' : i.val < vs.val.length := by scalar_tac
      refine ⟨inv', tag'.trans curTag, by omega, ?_⟩
      rw [mem', curMem, this, ids_take_succ _ _ insideX]
      ext u
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      tauto
    · simp at step
  · rintro ⟨cur, i⟩ r ⟨curInv, curTag, bound, curMem⟩ step
    dsimp only at bound curMem ⊢
    simp only [lower_rt.stackmap_check.remove_all_loop.body] at step
    split at step
    · repeat (rw [bind_eq_ok] at step; obtain ⟨_, _, step⟩ := step)
      simp at step
    · rename_i outside
      cases Result.ok_injective step
      replace outside : ¬ i.val < vs.val.length := by scalar_tac
      refine ⟨curInv, curTag, ?_⟩
      rw [curMem, List.take_of_length_le (by omega)]

/-- `count_members` counts the entries of `vs` that are members. -/
theorem count_members_spec {st : LC} {vs : Slice ssa.ValId} {c : Usize}
    (run : lower_rt.stackmap_check.count_members st vs = ok c) :
    c.val = (vs.val.filter (fun v => decide (Mem st v.val))).length := by
  unfold lower_rt.stackmap_check.count_members lower_rt.stackmap_check.count_members_loop at run
  refine loop_success _
    (fun (p : Usize × Usize) => p.2.val ≤ vs.val.length ∧
      p.1.val = ((vs.val.take p.2.val).filter (fun v => decide (Mem st v.val))).length)
    (fun r => r.val = (vs.val.filter (fun v => decide (Mem st v.val))).length)
    ?_ ?_ _ _ ⟨Nat.zero_le _, by simp⟩ run
  · rintro ⟨n, i⟩ ⟨n', i'⟩ ⟨bound, count⟩ step
    dsimp only at bound count ⊢
    simp only [lower_rt.stackmap_check.count_members_loop.body] at step
    split at step
    · rename_i inside
      replace inside : i.val < vs.val.length := by scalar_tac
      rw [bind_eq_ok] at step
      obtain ⟨x, read, step⟩ := step
      obtain ⟨insideX, rfl⟩ := sidx_ok _ _ _ read
      simp only [lift, bind_ok] at step
      rw [bind_eq_ok] at step
      obtain ⟨m, readMark, step⟩ := step
      obtain ⟨insideM, rfl⟩ := vidx_ok _ _ _ readMark
      have takeStep : vs.val.take (i.val + 1) = vs.val.take i.val ++ [vs.val[i.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem insideX]; rfl
      have memIff : Mem st vs.val[i.val].val ↔
          st.mark.val[(UScalar.cast .Usize vs.val[i.val]).val] = st.tag := by
        unfold Mem
        rw [← BeamcProofs.Ssa.cast_usize vs.val[i.val], List.getElem?_eq_getElem insideM]
        simp
      rw [bind_eq_ok] at step
      obtain ⟨n2, addN, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨i2, addI, step⟩ := step
      cases Result.ok_injective step
      have iVal := add1_ok _ _ addI
      refine ⟨by omega, ?_⟩
      rw [iVal, takeStep, List.filter_append, List.length_append, ← count]
      split at addN
      · rename_i hit
        rw [add1_ok _ _ addN]
        simp [memIff.2 hit]
      · rename_i miss
        cases Result.ok_injective addN
        simp [show ¬ Mem st vs.val[i.val].val from fun h => miss (memIff.1 h)]
    · simp at step
  · rintro ⟨n, i⟩ r ⟨bound, count⟩ step
    dsimp only at bound count ⊢
    simp only [lower_rt.stackmap_check.count_members_loop.body] at step
    split at step
    · exfalso
      repeat (rw [bind_eq_ok] at step; obtain ⟨_, _, step⟩ := step)
      simp at step
    · rename_i outside
      cases Result.ok_injective step
      replace outside : ¬ i.val < vs.val.length := by scalar_tac
      rw [count, List.take_of_length_le (by omega)]

/-- If the members of a duplicate-free list `vs` that lie in the set are as many as the set
has elements, the set is contained in `vs`. -/
theorem members_sub_of_count {st : LC} {vs : List ssa.ValId}
    (nodup : (vs.map (·.val)).Nodup)
    (count : (vs.filter (fun v => decide (Mem st v.val))).length = (members st).card) :
    members st ⊆ ids vs := by
  let inter := (members st).filter (· ∈ ids vs)
  have interCard : inter.card = (vs.filter (fun v => decide (Mem st v.val))).length := by
    have : inter = ((vs.filter (fun v => decide (Mem st v.val))).map (·.val)).toFinset := by
      ext u
      simp only [inter, Finset.mem_filter, mem_members, ids, List.mem_toFinset, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨mem, v, inVs, rfl⟩
        exact ⟨v, ⟨inVs, mem⟩, rfl⟩
      · rintro ⟨v, ⟨inVs, mem⟩, rfl⟩
        exact ⟨mem, v, inVs, rfl⟩
    rw [this, List.toFinset_card_of_nodup (nodup.sublist ((List.filter_sublist).map _)),
      List.length_map]
  have sub : inter ⊆ members st := Finset.filter_subset _ _
  have eq : inter = members st := Finset.eq_of_subset_of_card_le sub (by omega)
  intro u hu
  rw [← eq] at hu
  exact (Finset.mem_filter.1 hu).2

end BeamcProofs.Sim.SsaToMach.StackMapCheck
