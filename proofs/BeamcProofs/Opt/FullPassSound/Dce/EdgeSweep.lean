import BeamcProofs.Opt.FullPassSound.Dce.Parameters

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize deref_val vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Extracted.InstDce (selectArguments)

abbrev Blocks := alloc.vec.Vec ssa.SsaBlock

def shapes (blocks : Blocks) : List ssa.SsaTerm :=
  blocks.val.map (termShape ∘ ssa.SsaBlock.term)

def argumentsAt (blocks : Blocks) (pred : Nat) (arm : U32) : Option (List ssa.ValId) :=
  blocks.val[pred]?.bind fun block => armArguments block.term arm

def sweptArm (visited : List (U32 × U32)) (pred : Nat) (arm : U32) : Bool :=
  visited.any fun (index, tag) => index.val == pred && tag == arm

private theorem sweptArm_append {visited : List (U32 × U32)} {pred : Nat}
    {index arm written : U32} :
    sweptArm (visited ++ [(index, written)]) pred arm =
      (sweptArm visited pred arm || (index.val == pred && written == arm)) := by
  simp [sweptArm, List.any_append]

private theorem same_shape_noSwitch {before after : ssa.SsaTerm} (supported : noSwitch before)
    (shape : termShape after = termShape before) : noSwitch after := by
  cases after <;> try trivial
  cases before <;> contradiction

theorem noSwitch_of_shapes {before after : Blocks}
    (supported : ∀ block ∈ before.val, noSwitch block.term)
    (layout : shapes after = shapes before) :
    ∀ block ∈ after.val, noSwitch block.term := by
  intro block member
  obtain ⟨index, inside, atBlock⟩ := List.getElem_of_mem member
  have fromShape := congrArg (fun terms : List ssa.SsaTerm => terms[index]?) layout
  have read : after.val[index]? = some block :=
    (List.getElem?_eq_getElem inside).trans (congrArg some atBlock)
  simp only [shapes, List.getElem?_map, read, Option.map_some] at fromShape
  cases atBefore : before.val[index]? with
  | none => simp [atBefore] at fromShape
  | some original =>
    simp only [atBefore, Option.map_some, Option.some.injEq, Function.comp_apply] at fromShape
    exact same_shape_noSwitch (supported original (List.mem_of_getElem? atBefore)) fromShape

private def EdgeSweep (initial current : Blocks) (mask : List Bool)
    (visited : List (U32 × U32)) : Prop :=
  shapes current = shapes initial ∧
  ∀ pred arm, argumentsAt current pred arm = if sweptArm visited pred arm then
    (argumentsAt initial pred arm).map (fun args => selectArguments args mask args.length)
  else argumentsAt initial pred arm

private theorem edge_sweep_step {initial current : Blocks} {mask : Slice Bool}
    {visited : List (U32 × U32)} {index arm : U32} {old : ssa.SsaBlock} {term : ssa.SsaTerm}
    (supported : ∀ block ∈ initial.val, noSwitch block.term)
    (prior : EdgeSweep initial current mask.val visited) (fresh : (index, arm) ∉ visited)
    (inside : index.val < current.val.length) (read : current.val[index.val]? = some old)
    (run : opt.rewrite.filter_edge_args old.term arm mask = ok term) :
    EdgeSweep initial (current.set (UScalar.cast .Usize index) { old with term })
      mask.val (visited ++ [(index, arm)]) := by
  classical
  obtain ⟨shape, readArgs⟩ := filter_reference_arm
    (noSwitch_of_shapes supported prior.1 old (List.mem_of_getElem? read)) run
  constructor
  · unfold shapes
    simp only [alloc.vec.Vec.set_val_eq, cast_usize, List.map_set, Function.comp_apply, shape]
    have oldAt : current.val[index.val] = old :=
      (List.getElem?_eq_some_iff.mp read).2
    have mappedInside : index.val < (current.val.map (termShape ∘ ssa.SsaBlock.term)).length :=
      by simpa only [List.length_map] using inside
    have mappedAt : (current.val.map (termShape ∘ ssa.SsaBlock.term))[index.val]'mappedInside =
        termShape old.term := by
      rw [List.getElem_map, oldAt]
      rfl
    rw [← mappedAt, List.set_getElem_self]
    exact prior.1
  · intro pred queried
    rw [sweptArm_append]
    by_cases atPred : pred = index.val
    · subst pred
      have previous := prior.2 index.val queried
      simp only [argumentsAt, alloc.vec.Vec.set_val_eq, cast_usize,
        List.getElem?_set_self inside, Option.bind_some, read] at previous ⊢
      change armArguments term queried = _
      rw [readArgs, previous]
      by_cases atArm : queried = arm
      · subst queried
        have unseen : sweptArm visited index.val arm = false := by
          cases wasSeen : sweptArm visited index.val arm with
          | false => rfl
          | true =>
            obtain ⟨⟨seen, tag⟩, member, same⟩ := List.any_eq_true.mp wasSeen
            simp only [Bool.and_eq_true, beq_iff_eq] at same
            obtain ⟨indexEq, tagEq⟩ := same
            cases (UScalar.eq_of_val_eq indexEq : seen = index)
            subst tag
            exact (fresh member).elim
        simp [unseen]
      · simp [atArm, Ne.symm atArm]
    · simp only [argumentsAt, alloc.vec.Vec.set_val_eq, cast_usize,
        List.getElem?_set_ne (Ne.symm atPred)]
      simpa [argumentsAt, Ne.symm atPred] using prior.2 pred queried

private theorem new_edge_is_fresh {edges : List (U32 × U32)} {cursor : Nat}
    (distinct : edges.Nodup) (inside : cursor < edges.length) :
    edges[cursor] ∉ edges.take cursor := by
  have visited := (List.take_sublist (cursor + 1) edges).nodup distinct
  rw [List.take_succ_eq_append_getElem inside] at visited
  intro earlier
  exact (List.nodup_append.mp visited).2.2 _ earlier _ (by simp) rfl

/-- The real incoming-arm loop filters exactly the edges in the selected
destination row. Every other argument and the terminator shapes stay intact. -/
theorem filter_incoming_row {before after : Blocks} {mask : alloc.vec.Vec Bool}
    {edges : alloc.vec.Vec (U32 × U32)} (distinct : edges.val.Nodup)
    (supported : ∀ block ∈ before.val, noSwitch block.term)
    (run : opt.rewrite.dce_loop4_loop2 before mask edges 0#usize = ok after) :
    shapes after = shapes before ∧ ∀ pred arm,
      argumentsAt after pred arm = if sweptArm edges.val pred arm then
        (argumentsAt before pred arm).map (fun args => selectArguments args mask.val args.length)
      else argumentsAt before pred arm := by
  classical
  unfold opt.rewrite.dce_loop4_loop2 at run
  refine Extracted.loop_partial _
    (fun (current, cursor) => EdgeSweep before current mask.val (edges.val.take cursor.val))
    (fun result => EdgeSweep before result mask.val edges.val) ?_ _ ?_ _ run
  swap
  · exact ⟨rfl, by intro pred arm; simp [sweptArm]⟩
  rintro ⟨current, cursor⟩ earlier
  constructor
  · intro result done
    simp only [opt.rewrite.dce_loop4_loop2.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i finished
      cases Result.ok_injective done
      have passed : edges.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using finished)
      simpa only [List.take_of_length_le passed] using earlier
  · rintro ⟨next, index⟩ written
    simp only [opt.rewrite.dce_loop4_loop2.body] at written
    split at written
    · rw [bind_eq_ok] at written
      obtain ⟨⟨pred, arm⟩, edgeRead, written⟩ := written
      change (do
        let idx ← lift (UScalar.cast .Usize pred)
        let (block, put) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) current idx
        let term ← opt.rewrite.filter_edge_args block.term arm mask.deref
        let following ← cursor + 1#usize
        ok (cont (put { block with term }, following))) = ok (cont (next, index)) at written
      simp only [lift, bind_ok] at written
      rw [bind_eq_ok] at written
      obtain ⟨⟨old, save⟩, read, written⟩ := written
      obtain ⟨inside, atOld, rfl⟩ := vidx_mut_ok _ _ _ _ read
      change (do
        let term ← opt.rewrite.filter_edge_args old.term arm mask.deref
        let following ← cursor + 1#usize
        ok (cont (current.set (UScalar.cast .Usize pred) { old with term }, following))) =
          ok (cont (next, index)) at written
      rw [bind_eq_ok] at written
      obtain ⟨term, filtered, written⟩ := written
      rw [bind_eq_ok] at written
      obtain ⟨cursor', bumped, written⟩ := written
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective written))
      obtain ⟨edgeInside, edgeAt⟩ := vidx_ok _ _ _ edgeRead
      have currentAt : current.val[pred.val]? = some old := by
        simpa only [cast_usize] using
          (List.getElem?_eq_getElem inside).trans (congrArg some atOld.symm)
      have currentBound : pred.val < current.val.length := by simpa only [cast_usize] using inside
      have fresh := new_edge_is_fresh distinct edgeInside
      rw [← edgeAt] at fresh
      change EdgeSweep before _ mask.val (edges.val.take cursor'.val)
      rw [add1_ok _ _ bumped, List.take_succ_eq_append_getElem edgeInside, ← edgeAt]
      simpa only [deref_val] using edge_sweep_step (mask := mask.deref) supported
        (by simpa only [deref_val] using earlier) fresh currentBound currentAt filtered
    · simp at written

end BeamcProofs.Opt.FullPassSound.Dce
