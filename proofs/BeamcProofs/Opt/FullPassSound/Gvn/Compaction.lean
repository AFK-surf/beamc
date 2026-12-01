import BeamcProofs.Opt.Extracted.Gvn
import BeamcProofs.Opt.FullPassSound.Layout

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)

def retainedSuffix (marks : List Bool) (index : Nat) (code : List α) : List α :=
  Compaction.compact (fun offset => !(marks[index + offset]?.getD true)) (code.drop index)

private theorem retainedSuffix_step {marks : List Bool} {index : Nat} {code : List α}
    {deleted : Bool} (flag : marks[index]? = some deleted) (inside : index < code.length) :
    retainedSuffix marks index code =
      if deleted then retainedSuffix marks (index + 1) code
      else code[index] :: retainedSuffix marks (index + 1) code := by
  have shifted :
      (fun offset => !(marks[index + (offset + 1)]?.getD true)) =
        (fun offset => !(marks[index + 1 + offset]?.getD true)) := by
    funext offset
    have indexEq : index + (offset + 1) = index + 1 + offset := by omega
    rw [indexEq]
  unfold retainedSuffix
  rw [List.drop_eq_getElem_cons inside]
  simp only [Compaction.compact, Nat.add_zero, flag, Option.getD_some, shifted]
  cases deleted <;> rfl

/-- The production compaction loop keeps the unmarked instructions in
their source order. Replacing a moved element with a temporary instruction
does not affect the suffix still to be traversed. -/
theorem production_compacts_instruction_suffix
    {gone : alloc.vec.Vec (alloc.vec.Vec Bool)} {block start : Std.Usize}
    {marks : alloc.vec.Vec Bool} {old accumulated output : alloc.vec.Vec ssa.SsaInstr}
    (marksAtBlock : gone.val[block.val]? = some marks)
    (actual : opt.gvn.gvn_loop3_loop0 gone block old accumulated start = ok output) :
    output.val = accumulated.val ++ retainedSuffix marks.val start.val old.val := by
  let finish := accumulated.val ++ retainedSuffix marks.val start.val old.val
  unfold opt.gvn.gvn_loop3_loop0 at actual
  refine Extracted.loop_partial
    (fun (remaining, copied, index) => opt.gvn.gvn_loop3_loop0.body gone block remaining copied index)
    (fun (remaining, copied, index) =>
      copied.val ++ retainedSuffix marks.val index.val remaining.val = finish)
    (fun copied => copied.val = finish) ?_ _ rfl _ actual
  rintro ⟨remaining, copied, index⟩ earlier
  change copied.val ++ retainedSuffix marks.val index.val remaining.val = finish at earlier
  constructor
  · intro result step
    simp only [opt.gvn.gvn_loop3_loop0.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i exhausted
      simp at step
      subst result
      have last : remaining.val.length ≤ index.val := Nat.le_of_not_gt (by simpa using exhausted)
      simpa [retainedSuffix, List.drop_eq_nil_of_le last, Compaction.compact] using earlier
  · intro result step
    simp only [opt.gvn.gvn_loop3_loop0.body] at step
    split at step
    · rename_i inCode
      rw [bind_eq_ok] at step
      obtain ⟨row, readRow, step⟩ := step
      obtain ⟨rowIndex, rowRead⟩ := vidx_ok _ _ _ readRow
      have sameRow : gone.val[block.val]? = some row :=
        (List.getElem?_eq_getElem rowIndex).trans (congrArg some rowRead.symm)
      have selected : row = marks := Option.some.inj (sameRow.symm.trans marksAtBlock)
      rw [selected] at step
      rw [bind_eq_ok] at step
      obtain ⟨deleted, readFlag, step⟩ := step
      obtain ⟨flagIndex, flagRead⟩ := vidx_ok _ _ _ readFlag
      have flag : marks.val[index.val]? = some deleted :=
        (List.getElem?_eq_getElem flagIndex).trans (congrArg some flagRead.symm)
      have inside : index.val < remaining.val.length := by simpa using inCode
      have splitCode := retainedSuffix_step flag inside
      rw [bind_eq_ok] at step
      obtain ⟨⟨nextOld, nextOut⟩, modify, step⟩ := step
      change Std.bind (index + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨next, advanced, step⟩ := step
      have nextIndex := add1_ok _ _ advanced
      simp at step
      subst result
      cases deleted with
      | true =>
        simp at modify splitCode
        obtain ⟨rfl, rfl⟩ := modify
        simpa [nextIndex, splitCode] using earlier
      | false =>
        simp only [Bool.false_eq_true, ite_false] at modify splitCode
        rw [bind_eq_ok] at modify
        obtain ⟨⟨instruction, put⟩, read, modify⟩ := modify
        obtain ⟨_, instructionAt, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ read
        change Std.bind (alloc.vec.Vec.push copied instruction) _ = _ at modify
        rw [bind_eq_ok] at modify
        obtain ⟨pushed, append, modify⟩ := modify
        have pushedValues := push_ok _ _ _ append
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective modify)
        simp only [nextIndex, retainedSuffix, alloc.vec.Vec.set_val_eq,
          List.drop_set_of_lt (Nat.lt_succ_self _), pushedValues, List.append_assoc, List.singleton_append,
          instructionAt]
        rw [splitCode] at earlier
        exact earlier
    · simp at step

/-- In a block with a deletion bitmap, the compiler compacts the
instructions while preserving the block ID, parameters, and terminator. -/
theorem production_compacts_block {gone : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {blocks compacted : alloc.vec.Vec ssa.SsaBlock} {block next : Std.Usize}
    {marks : alloc.vec.Vec Bool}
    (marksAtBlock : gone.val[block.val]? = some marks) (nonempty : marks.val ≠ [])
    (actual : opt.gvn.gvn_loop3.body gone blocks block = ok (.cont (compacted, next))) :
    ∃ original instructions, blocks.val[block.val]? = some original ∧
      instructions.val = retainedSuffix marks.val 0 original.instrs.val ∧
      compacted = blocks.set block { original with instrs := instructions } ∧
      next.val = block.val + 1 := by
  obtain ⟨inRange, _⟩ := List.getElem?_eq_some_iff.mp marksAtBlock
  have step : block < gone.len := by simpa using inRange
  simp only [opt.gvn.gvn_loop3.body, ite_eq_left step] at actual
  rw [bind_eq_ok] at actual
  obtain ⟨readMarks, lookupMarks, actual⟩ := actual
  obtain ⟨marksIndex, gotMarks⟩ := vidx_ok _ _ _ lookupMarks
  have sameMarks : readMarks = marks := Option.some.inj
    ((congrArg some gotMarks).trans ((List.getElem?_eq_getElem marksIndex).symm.trans marksAtBlock))
  rw [sameMarks] at actual
  have isNotEmpty : alloc.vec.Vec.is_empty marks = ok false := by
    simp [alloc.vec.Vec.is_empty, nonempty]
  simp only [isNotEmpty, bind_ok, Bool.false_eq_true, ite_false] at actual
  rw [bind_eq_ok] at actual
  obtain ⟨⟨original, restore⟩, readBlock, actual⟩ := actual
  obtain ⟨inside, originalAt, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ readBlock
  let emptyInstructions := alloc.vec.Vec.new ssa.SsaInstr
  let cleared := blocks.set block { original with instrs := emptyInstructions }
  let initial := alloc.vec.Vec.with_capacity ssa.SsaInstr original.instrs.len
  change Std.bind (opt.gvn.gvn_loop3_loop0 gone block original.instrs initial 0#usize) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨instructions, copied, actual⟩ := actual
  have kept := production_compacts_instruction_suffix marksAtBlock copied
  change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
    cleared block) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨⟨readBack, put⟩, readCleared, actual⟩ := actual
  obtain ⟨clearIndex, clearAt, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ readCleared
  have clearedAt : cleared.val[block.val]? = some readBack :=
    (List.getElem?_eq_getElem clearIndex).trans (congrArg some clearAt.symm)
  have expected : cleared.val[block.val]? = some { original with instrs := emptyInstructions } := by
    simp only [cleared, alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
  have sameBlock := Option.some.inj (clearedAt.symm.trans expected)
  change Std.bind (block + 1#usize) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨incremented, increment, actual⟩ := actual
  have advance := add1_ok _ _ increment
  simp at actual
  obtain ⟨rfl, rfl⟩ := actual
  refine ⟨original, instructions, ?_, ?_, ?_, advance⟩
  · exact (List.getElem?_eq_getElem inside).trans (congrArg some originalAt.symm)
  · exact kept
  · rw [sameBlock, alloc.vec.Vec.eq_iff]
    simp [cleared, alloc.vec.Vec.set_val_eq, List.set_set]

end BeamcProofs.Opt.FullPassSound.Gvn
