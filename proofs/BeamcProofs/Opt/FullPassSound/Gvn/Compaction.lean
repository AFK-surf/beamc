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
    (marksAtBlock : gone.val[block.val]? = some marks) (startInside : start.val ≤ marks.val.length)
    (actual : opt.gvn.gvn_loop3_loop0 gone block old accumulated start = ok output) :
    output.val = accumulated.val ++ retainedSuffix marks.val start.val old.val ∧
      old.val.length ≤ marks.val.length := by
  let finish := accumulated.val ++ retainedSuffix marks.val start.val old.val
  unfold opt.gvn.gvn_loop3_loop0 at actual
  refine Extracted.loop_partial
    (fun (remaining, copied, index) => opt.gvn.gvn_loop3_loop0.body gone block remaining copied index)
    (fun (remaining, copied, index) =>
      (copied.val ++ retainedSuffix marks.val index.val remaining.val = finish) ∧
        remaining.val.length = old.val.length ∧ index.val ≤ marks.val.length)
    (fun copied => copied.val = finish ∧ old.val.length ≤ marks.val.length)
    ?_ _ ⟨rfl, rfl, startInside⟩ _ actual
  rintro ⟨remaining, copied, index⟩ ⟨earlier, length, width⟩
  constructor
  · intro result step
    simp only [opt.gvn.gvn_loop3_loop0.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i exhausted
      simp at step
      subst result
      have last : remaining.val.length ≤ index.val := Nat.le_of_not_gt (by simpa using exhausted)
      refine ⟨?_, (length.symm.trans_le last).trans width⟩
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
        refine ⟨?_, length, ?_⟩
        · simpa [nextIndex, splitCode] using earlier
        · exact nextIndex.symm ▸ Nat.succ_le_of_lt flagIndex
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
        refine ⟨?_, ?_, nextIndex.symm ▸ Nat.succ_le_of_lt flagIndex⟩
        · simp only [nextIndex, retainedSuffix, alloc.vec.Vec.set_val_eq,
            List.drop_set_of_lt (Nat.lt_succ_self _), pushedValues, List.append_assoc, List.singleton_append,
            instructionAt]
          rw [splitCode] at earlier
          exact earlier
        · simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using length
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
      next.val = block.val + 1 ∧ original.instrs.val.length ≤ marks.val.length := by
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
  obtain ⟨kept, width⟩ := production_compacts_instruction_suffix marksAtBlock
    (by simp [UScalar.ofNatCore_val_eq]) copied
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
  refine ⟨original, instructions, ?_, ?_, ?_, advance, width⟩
  · exact (List.getElem?_eq_getElem inside).trans (congrArg some originalAt.symm)
  · exact kept
  · rw [sameBlock, alloc.vec.Vec.eq_iff]
    simp [cleared, alloc.vec.Vec.set_val_eq, List.set_set]

def CompactedBlock (bitmap : Option (alloc.vec.Vec Bool))
    (original compacted : Option ssa.SsaBlock) : Prop :=
  match bitmap with
  | none => compacted = original
  | some marks =>
    if marks.val = [] then compacted = original
    else ∃ source instructions, original = some source ∧
      instructions.val = retainedSuffix marks.val 0 source.instrs.val ∧
      compacted = some { source with instrs := instructions } ∧
      source.instrs.val.length ≤ marks.val.length

private theorem production_compaction_iteration
    {gone : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {blocks compacted : alloc.vec.Vec ssa.SsaBlock} {index next : Std.Usize}
    (actual : opt.gvn.gvn_loop3.body gone blocks index = ok (.cont (compacted, next))) :
    next.val = index.val + 1 ∧
      CompactedBlock gone.val[index.val]? blocks.val[index.val]? compacted.val[index.val]? ∧
      ∀ other, other ≠ index.val → compacted.val[other]? = blocks.val[other]? := by
  by_cases hasRow : index < gone.len
  · have inside : index.val < gone.val.length := by simpa using hasRow
    let marks := gone.val[index.val]
    have lookup : gone.val[index.val]? = some marks := List.getElem?_eq_getElem inside
    by_cases empty : marks.val = []
    · have output := actual
      simp only [opt.gvn.gvn_loop3.body, ite_eq_left hasRow] at output
      rw [bind_eq_ok] at output
      obtain ⟨checked, read, output⟩ := output
      obtain ⟨_, same⟩ := vidx_ok _ _ _ read
      have checkedAt : checked = marks := same
      have isEmpty : alloc.vec.Vec.is_empty marks = ok true := by
        simp [alloc.vec.Vec.is_empty, empty]
      simp only [checkedAt, isEmpty, bind_ok, ite_true] at output
      rw [bind_eq_ok] at output
      obtain ⟨advanced, added, output⟩ := output
      simp at output
      obtain ⟨rfl, rfl⟩ := output
      exact ⟨add1_ok _ _ added, by simp [CompactedBlock, lookup, empty], fun _ _ => rfl⟩
    · obtain ⟨source, instructions, sourceAt, retained, rfl, advanced, width⟩ :=
        production_compacts_block lookup empty actual
      have inCode := (List.getElem?_eq_some_iff.mp sourceAt).1
      refine ⟨advanced, ?_, ?_⟩
      · simp only [CompactedBlock, lookup, ite_eq_right empty]
        refine ⟨source, instructions, sourceAt, retained, ?_, width⟩
        simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inCode]
      · intro other different
        simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm different)]
  · simp [opt.gvn.gvn_loop3.body, hasRow] at actual

/-- The entire production compaction loop projects pointwise to the
same list filter used by the FullSSA layout, leaving all other blocks intact. -/
theorem production_compacts_blocks {gone : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {blocks compacted : alloc.vec.Vec ssa.SsaBlock}
    (actual : opt.gvn.gvn_loop3 blocks gone 0#usize = ok compacted) :
    ∀ index : Nat, CompactedBlock gone.val[index]? blocks.val[index]? compacted.val[index]? := by
  let checked (current : alloc.vec.Vec ssa.SsaBlock) (next : Nat) :=
    ∀ index : Nat, if index < next then
      CompactedBlock gone.val[index]? blocks.val[index]? current.val[index]?
    else current.val[index]? = blocks.val[index]?
  unfold opt.gvn.gvn_loop3 at actual
  refine Extracted.loop_partial (fun (current, index) => opt.gvn.gvn_loop3.body gone current index)
    (fun (current, index) => checked current index.val)
    (fun output => ∀ index : Nat, CompactedBlock gone.val[index]? blocks.val[index]? output.val[index]?)
    ?_ _ (by intro index; simp) _ actual
  rintro ⟨current, index⟩ previous
  change checked current index.val at previous
  constructor
  · intro result step
    simp only [opt.gvn.gvn_loop3.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨_, _, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨_, _, step⟩ := step
      split at step <;> simp [bind_eq_ok] at step
    · rename_i exhausted
      simp at step
      subst result
      intro blockIndex
      have doneAt : gone.val.length ≤ index.val := Nat.le_of_not_gt (by simpa using exhausted)
      by_cases visited : blockIndex < index.val
      · simpa only [ite_eq_left visited] using previous blockIndex
      · have noRow : gone.val[blockIndex]? = none := List.getElem?_eq_none (by omega)
        have untouched := previous blockIndex
        simpa only [ite_eq_right visited, CompactedBlock, noRow] using untouched
  · rintro ⟨output, next⟩ step
    change checked output next.val
    obtain ⟨advanced, atIndex, elsewhere⟩ := production_compaction_iteration step
    intro blockIndex
    by_cases here : blockIndex = index.val
    · subst blockIndex
      have untouched : current.val[index.val]? = blocks.val[index.val]? := by
        simpa only [Nat.lt_irrefl, ite_false] using previous index.val
      simpa only [advanced, Nat.lt_succ_self, ite_true, untouched] using atIndex
    · have samePrefix : blockIndex < next.val ↔ blockIndex < index.val := by omega
      simpa only [samePrefix, elsewhere blockIndex here] using previous blockIndex


/-- A row's bitmap records the omitted source columns. Empty and absent
rows retain the complete instruction list. -/
def retainedAt (bitmap : Option (alloc.vec.Vec Bool)) (column : Nat) : Bool :=
  !((bitmap.bind (fun flags => flags.val[column]?)).getD false)

theorem retainedAt_false_iff {bitmap : alloc.vec.Vec (alloc.vec.Vec Bool)} {row column : Nat} :
    retainedAt (bitmap.val[row]?) column = false ↔
      ∃ flags, bitmap.val[row]? = some flags ∧ flags.val[column]? = some true := by
  unfold retainedAt
  cases found : bitmap.val[row]? with
  | none => simp
  | some flags =>
    cases atColumn : flags.val[column]? with
    | none => simp [atColumn]
    | some deleted => cases deleted <;> simp [atColumn]

private theorem compact_keeps_all (code : List α) : Compaction.compact (fun _ => true) code = code := by
  induction code with
  | nil => rfl
  | cons head rest ih => simp only [Compaction.compact, ite_true, ih]

private theorem compact_congr_bounded {code : List α} {first second : Nat → Bool}
    (same : ∀ index < code.length, first index = second index) :
    Compaction.compact first code = Compaction.compact second code := by
  induction code generalizing first second with
  | nil => rfl
  | cons head rest ih =>
    simp only [Compaction.compact, same 0 (Nat.zero_lt_succ _)]
    rw [ih (fun index inside => same (index + 1) (Nat.succ_lt_succ inside))]

private theorem compact_length (code : List α) (keep : Nat → Bool) :
    (Compaction.compact keep code).length = Compaction.position keep code.length := by
  induction code generalizing keep with
  | nil => rfl
  | cons head rest ih =>
    simp only [Compaction.compact, Compaction.position, List.length_cons]
    split <;> simp_all [Nat.add_comm]

/-- The extracted per-block compaction has this exact list of surviving
instructions, with an absent flag interpreted as a retained instruction. -/
theorem CompactedBlock.instructions {bitmap : Option (alloc.vec.Vec Bool)} {source target : ssa.SsaBlock}
    (actual : CompactedBlock bitmap (some source) (some target)) :
    target.instrs.val = Compaction.compact (retainedAt bitmap) source.instrs.val := by
  cases bitmap with
  | none =>
    have same : target = source := Option.some.inj actual
    subst target
    change source.instrs.val = Compaction.compact (fun _ => true) source.instrs.val
    exact (compact_keeps_all _).symm
  | some flags =>
    by_cases empty : flags.val = []
    · simp only [CompactedBlock, empty, ite_true] at actual
      have same : target = source := Option.some.inj actual
      subst target
      have keeps : retainedAt (some flags) = fun _ => true := by
        funext column
        simp [retainedAt, empty]
      rw [keeps]
      exact (compact_keeps_all _).symm
    · simp only [CompactedBlock, ite_eq_right empty] at actual
      obtain ⟨original, output, same, copied, result, width⟩ := actual
      have originalMatches := Option.some.inj same
      subst original
      cases Option.some.inj result
      rw [copied]
      unfold retainedSuffix
      simp only [Nat.zero_add, List.drop_zero]
      apply compact_congr_bounded
      intro index within
      have stored : index < flags.val.length := within.trans_le width
      simp [retainedAt, List.getElem?_eq_getElem stored]

theorem CompactedBlock.instruction_count {bitmap : Option (alloc.vec.Vec Bool)} {source target : ssa.SsaBlock}
    (actual : CompactedBlock bitmap (some source) (some target)) :
    target.instrs.val.length = Compaction.position (retainedAt bitmap) source.instrs.val.length := by
  rw [actual.instructions, compact_length]

theorem CompactedBlock.at_retained {bitmap : Option (alloc.vec.Vec Bool)} {source target : ssa.SsaBlock}
    (actual : CompactedBlock bitmap (some source) (some target)) {column : Nat}
    (retained : retainedAt bitmap column = true) :
    target.instrs.val[Compaction.position (retainedAt bitmap) column]? = source.instrs.val[column]? := by
  rw [actual.instructions, Compaction.compact_lookup _ _ _ retained]

end BeamcProofs.Opt.FullPassSound.Gvn
