import BeamcProofs.Opt.FullPassSound.Fold.Cloning
import BeamcProofs.Opt.EscapeCommon

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok)

abbrev Functions := alloc.vec.Vec ssa.SsaFunction
abbrev BlockRows := alloc.vec.Vec ssa.SsaBlock

/-- Reading a vector by a successful production index gives the corresponding list lookup. -/
theorem vector_index {α : Type} {items : alloc.vec.Vec α} {i : Usize} {item : α} :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) items i = ok item ↔
      items.val[i.val]? = some item := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  split <;> simp_all

theorem vector_mutable_index {α : Type} {items : alloc.vec.Vec α} {i : Usize} {item : α}
    (found : items.val[i.val]? = some item) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) items i =
      ok (item, items.set i) := by
  have indexed := vector_index.mpr found
  rw [alloc.vec.Vec.index_slice_index] at indexed
  simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, indexed]

theorem vector_set_self {α : Type} {items : alloc.vec.Vec α} {i : Usize} {item : α}
    (found : items.val[i.val]? = some item) : items.set i item = items := by
  apply alloc.vec.Vec.ext
  rw [alloc.vec.Vec.set_val_eq]
  apply List.ext_getElem?
  intro j
  by_cases same : j = i.val
  · subst j
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1, found]
  · rw [List.getElem?_set_ne (Ne.symm same)]

theorem vector_get_set {α : Type} {items : alloc.vec.Vec α} {i : Usize} {item : α}
    (inside : i.val < items.val.length) :
    (items.set i item).val[i.val]? = some item := by
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]

theorem vector_set_twice {α : Type} (items : alloc.vec.Vec α) (i : Usize) (a b : α) :
    (items.set i a).set i b = items.set i b := by
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set_val_eq, List.set_set]

/-- The two rewrites of one instruction use the exact production rule results
and preserve its position in the selected block. -/
def replaceInstruction (f : ssa.SsaFunction) (row : ssa.SsaBlock) (b i : Usize)
    (instruction : ssa.SsaInstr) : ssa.SsaFunction :=
  { f with blocks := f.blocks.set b { row with instrs := row.instrs.set i instruction } }

structure InstructionChange (atoms : Slice String) (facts : opt.facts.Facts) (fi b i : Usize)
    (functions updated : Functions) : Prop where
  changed : ∃ f block instruction intrinsic folded,
    functions.val[fi.val]? = some f ∧ f.blocks.val[b.val]? = some block ∧
    block.instrs.val[i.val]? = some instruction ∧
    opt.fold.inline_bif atoms instruction = ok intrinsic ∧
    opt.fold.fold_instr (replaceInstruction f block b i (intrinsic.getD instruction)) fi facts
      (intrinsic.getD instruction) = ok folded ∧
    updated = functions.set fi
      (replaceInstruction f block b i (folded.getD (intrinsic.getD instruction)))

private theorem replaceInstruction_same {f : ssa.SsaFunction} {row : ssa.SsaBlock} {b i : Usize}
    {instruction : ssa.SsaInstr} (blockAt : f.blocks.val[b.val]? = some row)
    (atIndex : row.instrs.val[i.val]? = some instruction) :
    replaceInstruction f row b i instruction = f := by
  simp [replaceInstruction, vector_set_self blockAt, vector_set_self atIndex]

private theorem replaceInstruction_twice (f : ssa.SsaFunction) (row : ssa.SsaBlock) (b i : Usize)
    (first second : ssa.SsaInstr) :
    replaceInstruction (replaceInstruction f row b i first)
      { row with instrs := row.instrs.set i first } b i second =
    replaceInstruction f row b i second := by
  simp [replaceInstruction, vector_set_twice]

private theorem indexed_function_after {functions : Functions} {f : ssa.SsaFunction} {fi : Usize}
    (found : functions.val[fi.val]? = some f) (replacement : ssa.SsaFunction) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      (functions.set fi replacement) fi = ok replacement :=
  vector_index.mpr (vector_get_set (List.getElem?_eq_some_iff.mp found).1)

private theorem instruction_update {α : Type} {functions : Functions} {fi b i : Usize}
    {f : ssa.SsaFunction} {row : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (functionAt : functions.val[fi.val]? = some f) (rowAt : f.blocks.val[b.val]? = some row)
    (instructionAt : row.instrs.val[i.val]? = some instruction) (replacement : ssa.SsaInstr)
    (finish : Functions → Result α) :
    (do
      let (fn, restoreFn) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) functions fi
      let (block, restoreBlock) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) fn.blocks b
      let (_, restoreInstr) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) block.instrs i
      finish (restoreFn { fn with blocks := restoreBlock { block with instrs := restoreInstr replacement } })) =
      finish (functions.set fi (replaceInstruction f row b i replacement)) := by
  rw [vector_mutable_index functionAt, bind_ok]
  change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) f.blocks b) _ = _
  rw [vector_mutable_index rowAt, bind_ok]
  change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) row.instrs i) _ = _
  rw [vector_mutable_index instructionAt, bind_ok]
  rfl

private theorem assignment_shape {functions updated : Functions} {fi b i j : Usize}
    {f : ssa.SsaFunction} {row : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (functionAt : functions.val[fi.val]? = some f) (rowAt : f.blocks.val[b.val]? = some row)
    (instructionAt : row.instrs.val[i.val]? = some instruction) (folded : Option ssa.SsaInstr)
    (run : (do
      let arena ← match folded with
        | none => ok functions
        | some replacement => do
          let (fn, restoreFn) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) functions fi
          let (block, restoreBlock) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) fn.blocks b
          let (_, restoreInstr) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) block.instrs i
          ok (restoreFn { fn with blocks := restoreBlock { block with instrs := restoreInstr replacement } })
      let next ← i + 1#usize
      (ok (cont (arena, next)) : Result (ControlFlow (Functions × Usize) Functions))) =
        ok (.cont (updated, j))) :
    updated = functions.set fi (replaceInstruction f row b i (folded.getD instruction)) ∧
      j.val = i.val + 1 := by
  cases folded with
  | none =>
    simp only [bind_ok, bind_eq_ok] at run
    obtain ⟨next, advanced, done⟩ := run
    cases Result.ok_injective done
    exact ⟨by simp [replaceInstruction_same rowAt instructionAt, vector_set_self functionAt],
      add1_ok i _ advanced⟩
  | some replacement =>
    dsimp only at run
    rw [instruction_update functionAt rowAt instructionAt replacement (fun fs => ok fs)] at run
    simp only [bind_ok, bind_eq_ok] at run
    obtain ⟨next, advanced, done⟩ := run
    cases Result.ok_injective done
    exact ⟨rfl, add1_ok i _ advanced⟩

/-- In the active case, the cursor advances by one and records the two concrete
production rewrites, which together affect only the current instruction. -/
theorem fold_instruction_body {atoms : alloc.vec.Vec String} {fi b ni i j : Usize}
    {facts : opt.facts.Facts} {functions updated : Functions}
    (step : opt.fold.fold_function_loop0_loop1.body atoms fi facts b ni functions i =
      ok (.cont (updated, j))) :
    InstructionChange atoms.deref facts fi b i functions updated ∧ j.val = i.val + 1 := by
  unfold opt.fold.fold_function_loop0_loop1.body at step
  split at step
  swap
  · cases Result.ok_injective step
  rw [bind_eq_ok] at step
  obtain ⟨f, fRead, step⟩ := step
  rw [bind_eq_ok] at step
  obtain ⟨row, rowRead, step⟩ := step
  rw [bind_eq_ok] at step
  obtain ⟨instruction, instructionRead, step⟩ := step
  rw [clone_instruction, bind_ok, bind_eq_ok] at step
  obtain ⟨inline, inlined, step⟩ := step
  have fAt := vector_index.mp fRead
  have rowAt := vector_index.mp rowRead
  have atIndex := vector_index.mp instructionRead
  cases inline with
  | none =>
    rw [bind_ok] at step
    change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) functions fi) _ = _ at step
    rw [fRead, bind_ok, bind_eq_ok] at step
    obtain ⟨folded, foldedAt, step⟩ := step
    obtain ⟨shape, next⟩ := assignment_shape fAt rowAt atIndex folded step
    exact ⟨⟨f, row, instruction, none, folded, fAt, rowAt, atIndex, inlined,
      by simpa [replaceInstruction_same rowAt atIndex] using foldedAt, shape⟩, next⟩
  | some intrinsic =>
    dsimp only at step
    rw [clone_instruction, bind_ok] at step
    rw [instruction_update fAt rowAt atIndex intrinsic (fun fs => ok (fs, intrinsic)),
      bind_ok] at step
    change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      (functions.set fi (replaceInstruction f row b i intrinsic)) fi) _ = _ at step
    rw [indexed_function_after fAt, bind_ok, bind_eq_ok] at step
    obtain ⟨folded, foldedAt, step⟩ := step
    have rowUpdated : (replaceInstruction f row b i intrinsic).blocks.val[b.val]? =
        some { row with instrs := row.instrs.set i intrinsic } :=
      vector_get_set (List.getElem?_eq_some_iff.mp rowAt).1
    have instructionUpdated : (row.instrs.set i intrinsic).val[i.val]? = some intrinsic :=
      vector_get_set (List.getElem?_eq_some_iff.mp atIndex).1
    obtain ⟨shape, next⟩ := assignment_shape
      (vector_get_set (List.getElem?_eq_some_iff.mp fAt).1) rowUpdated instructionUpdated folded step
    rw [replaceInstruction_twice, vector_set_twice] at shape
    exact ⟨⟨f, row, instruction, some intrinsic, folded, fAt, rowAt, atIndex, inlined,
      foldedAt, shape⟩, next⟩

/-- Both source-level branches use the same inner instruction sweep. -/
theorem fold_instruction_body_exec (atoms : alloc.vec.Vec String) (fi b ni i : Usize)
    (facts : opt.facts.Facts) (functions : Functions) :
    opt.fold.fold_function_loop0_loop0.body atoms fi facts.vals facts.rets facts.exec facts.accepted
      b ni functions i =
    opt.fold.fold_function_loop0_loop1.body atoms fi facts b ni functions i := by
  cases facts
  rfl

end BeamcProofs.Opt.FullPassSound.Fold
