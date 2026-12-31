import BeamcProofs.Opt.Extracted.BsmContextSeeds

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok)
open Specret (open_row read_row written_row)

abbrev FailureStack := alloc.vec.Vec Usize
abbrev Successors := alloc.vec.Vec U32

def Seen (marks : Contexts) (b : Usize) : Prop := marks.val[b.val]? = some true

def Pending (stack : FailureStack) (size b : Usize) : Prop :=
  ∃ (i : Nat), i < size.val ∧ stack.val[i]? = some b

structure Enqueued (stop : Usize) (succ : Successors)
    (seen after : Contexts) (stack out : FailureStack) (top size : Usize) (checked : Nat) : Prop where
  sizeBound : size.val ≤ out.val.length
  keepsSeen : ∀ b, Seen seen b → Seen after b
  keepsPending : ∀ b, Pending stack top b → Pending out size b
  addedPending : ∀ b, Seen after b → Seen seen b ∨ Pending out size b
  covers : ∀ (i : Nat) dst, i < checked → succ.val[i]? = some dst →
    UScalar.cast .Usize dst ≠ stop → Seen after (UScalar.cast .Usize dst)

private theorem appends_pending {stack out : FailureStack} {top size node : Usize}
    (incr : size.val = top.val + 1)
    (edit : (∃ set old, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize)
      stack top = ok (old, set) ∧ out = set node) ∨
      (top.val = stack.val.length ∧ alloc.vec.Vec.push stack node = ok out)) :
    size.val ≤ out.val.length ∧ (∀ b, Pending stack top b → Pending out size b) ∧ Pending out size node := by
  have form : top.val < out.val.length ∧ out.val[top.val]? = some node ∧
      ∀ i : Nat, i < top.val → out.val[i]? = stack.val[i]? := by
    rcases edit with ⟨set, old, opened, rfl⟩ | ⟨same, pushed⟩
    · obtain ⟨atSlot, rfl⟩ := open_row opened
      refine ⟨?_, written_row opened, ?_⟩
      · simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using (List.getElem?_eq_some_iff.mp atSlot).1
      · intro i early
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : top.val ≠ i)]
    · rw [push_ok _ _ _ pushed]
      refine ⟨by simp [same], by simp [same], ?_⟩
      intro i early
      exact List.getElem?_append_left (by omega)
  refine ⟨by omega, fun b ⟨i, early, member⟩ => ⟨i, by omega, (form.2.2 i early).trans member⟩,
    ⟨top.val, by omega, form.2.1⟩⟩

private theorem added_mark {before after : Contexts} {node : Usize} {old : Bool} {put}
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) before node = ok (old, put))
    (out : after = put true) :
    Seen after node ∧ (∀ b, Seen before b → Seen after b) ∧
      (∀ b, Seen after b → Seen before b ∨ b = node) := by
  subst after
  have atNode : Seen (put true) node := written_row run
  refine ⟨atNode, ?_, ?_⟩
  · intro b prior
    by_cases same : b.val = node.val
    · cases UScalar.eq_of_val_eq same
      exact atNode
    · obtain ⟨_, rfl⟩ := open_row run
      change (before.set node true).val[b.val]? = some true
      rwa [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm same)]
  · intro b current
    by_cases same : b.val = node.val
    · exact .inr (UScalar.eq_of_val_eq same)
    · obtain ⟨_, rfl⟩ := open_row run
      change (before.set node true).val[b.val]? = some true at current
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm same)] at current
      exact .inl current

private theorem queue_step {stop top size i j : Usize} {succ : Successors}
    {seen after : Contexts} {stack out : FailureStack}
    (bound : top.val ≤ stack.val.length)
    (run : opt.bsm.fail_region_clean_loop0_loop0.body stop succ seen stack top i =
      ok (.cont (after, out, size, j))) :
    j.val = i.val + 1 ∧
      size.val ≤ out.val.length ∧
      (∀ b, Seen seen b → Seen after b) ∧
      (∀ b, Pending stack top b → Pending out size b) ∧
      (∀ b, Seen after b → Seen seen b ∨ Pending out size b) ∧
      (∀ dst, succ.val[i.val]? = some dst → UScalar.cast .Usize dst ≠ stop → Seen after (UScalar.cast .Usize dst)) := by
  simp only [opt.bsm.fail_region_clean_loop0_loop0.body, lift, bind_ok] at run
  split at run
  · obtain ⟨dst, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _, _⟩, attempt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    let node : Usize := UScalar.cast .Usize dst
    refine ⟨add1_ok _ _ inc, ?_⟩
    split at attempt
    · obtain ⟨flag, found, attempt⟩ := (bind_eq_ok _ _ _).mp attempt
      cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte] at attempt
      · obtain ⟨⟨old, put⟩, opened, attempt⟩ := (bind_eq_ok _ _ _).mp attempt
        obtain ⟨⟨marks, added⟩, append, attempt⟩ := (bind_eq_ok _ _ _).mp attempt
        obtain ⟨_, incr, attempt⟩ := (bind_eq_ok _ _ _).mp attempt
        cases Result.ok_injective attempt
        have wrote : after = put true ∧
            ((∃ set old, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize)
              stack top = ok (old, set) ∧ out = set node) ∨
              (top.val = stack.val.length ∧ alloc.vec.Vec.push stack node = ok out)) := by
          split at append
          · obtain ⟨⟨previous, write⟩, indexed, append⟩ := (bind_eq_ok _ _ _).mp append
            cases Result.ok_injective append
            exact ⟨rfl, .inl ⟨write, previous, indexed, rfl⟩⟩
          · rename_i outside
            obtain ⟨_, pushed, append⟩ := (bind_eq_ok _ _ _).mp append
            cases Result.ok_injective append
            have full : stack.val.length ≤ top.val := by simpa using outside
            exact ⟨rfl, .inr ⟨le_antisymm bound full, pushed⟩⟩
        obtain ⟨within, retains, queued⟩ := appends_pending (add1_ok _ _ incr) wrote.2
        obtain ⟨marked, oldMarks, origin⟩ := added_mark opened wrote.1
        refine ⟨within, oldMarks, retains, fun b carries => (origin b carries).imp_right (fun (eq : b = node) => eq.symm ▸ queued), ?_⟩
        intro d indexed _
        cases Option.some.inj ((read_row read).symm.trans indexed)
        exact marked
      · cases Result.ok_injective attempt
        refine ⟨bound, fun _ a => a, fun _ a => a, fun _ a => .inl a, ?_⟩
        intro d indexed _
        cases Option.some.inj ((read_row read).symm.trans indexed)
        exact read_row found
    · rename_i skipped
      cases Result.ok_injective attempt
      refine ⟨bound, fun _ a => a, fun _ a => a, fun _ a => .inl a, ?_⟩
      intro d indexed different
      cases Option.some.inj ((read_row read).symm.trans indexed)
      exact (skipped (by simpa using different)).elim
  · cases Result.ok_injective run

theorem enqueue {stop top size : Usize} {succ : Successors}
    {seen after : Contexts} {stack out : FailureStack} (bound : top.val ≤ stack.val.length)
    (run : opt.bsm.fail_region_clean_loop0_loop0 stop seen stack top succ 0#usize = ok (after, out, size)) :
    Enqueued stop succ seen after stack out top size succ.val.length := by
  unfold opt.bsm.fail_region_clean_loop0_loop0 at run
  refine loop_partial _ (fun (marks, pending, count, i) =>
      i.val ≤ succ.val.length ∧ Enqueued stop succ seen marks stack pending top count i.val)
    (fun (marks, pending, count) => Enqueued stop succ seen marks stack pending top count succ.val.length)
    ?_ _ ⟨Nat.zero_le _, ⟨bound, fun _ a => a, fun _ a => a, fun _ a => .inl a, by simp⟩⟩ _ run
  rintro ⟨marks, pending, count, i⟩ ⟨visited, prior⟩
  constructor
  · rintro ⟨_, _, _⟩ stopRun
    simp only [opt.bsm.fail_region_clean_loop0_loop0.body] at stopRun
    split at stopRun
    · simp [bind_eq_ok] at stopRun
    · rename_i outside
      cases Result.ok_injective stopRun
      have finish : succ.val.length ≤ i.val := by simpa using outside
      exact le_antisymm visited finish ▸ prior
  · rintro ⟨newMarks, newStack, top', j⟩ step
    obtain ⟨inc, bounded, retains, pending', new, checked⟩ := queue_step prior.sizeBound step
    have internal : i.val < succ.val.length := by
      by_contra! outside
      have stopped : ¬ i < succ.len := by
        intro lt
        exact (Nat.not_lt_of_ge outside) lt
      simp [opt.bsm.fail_region_clean_loop0_loop0.body, stopped] at step
    refine ⟨by omega, ⟨bounded, fun b a => retains b (prior.keepsSeen b a),
      fun b a => pending' b (prior.keepsPending b a), ?_, ?_⟩⟩
    · intro b marked
      rcases new b marked with old | added
      · exact (prior.addedPending b old).imp_right (pending' b)
      · exact .inr added
    · intro k dst inside atDst distinct
      by_cases earlier : k < i.val
      · exact retains _ (prior.covers k dst earlier atDst distinct)
      · have same : k = i.val := by omega
        exact checked dst (same ▸ atDst) distinct

end BeamcProofs.Opt.Extracted.Bsm
