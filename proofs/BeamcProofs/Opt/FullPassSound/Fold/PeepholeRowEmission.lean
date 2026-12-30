import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFunctionFrame
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFinalCoordinates
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeScanHistory
import BeamcProofs.Opt.FullPassSound.Gvn.ScanOrder

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (cast_usize)

theorem PeepholeBlocks.start_le {lits fi cfg start initial cursor final}
    (seen : PeepholeBlocks lits fi cfg start initial cursor final) : start.val ≤ cursor := by
  induction seen with
  | start => exact Nat.le_refl _
  | next _ _ _ ih => exact ih.trans (Nat.le_succ _)

private theorem PeepholeBlockChange.other_row {lits fi row before after}
    (step : PeepholeBlockChange lits fi row before after) {index : Nat} (different : index ≠ row.val) :
    after.fn.blocks.val[index]? = before.fn.blocks.val[index]? := by
  obtain ⟨_, _, _, _, _, blocks, _, _⟩ := step.frame
  rw [blocks, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm different)]

/-- A row that the actual RPO prefix did not visit still has its original
block before the final whole-function substitution. -/
theorem PeepholeBlocks.unvisited_row {lits fi cfg start initial cursor final}
    (seen : PeepholeBlocks lits fi cfg start initial cursor final) {row : U32}
    (unvisited : ∀ index, start.val ≤ index → index < cursor → cfg.rpo.val[index]? ≠ some row) :
    final.fn.blocks.val[row.val]? = initial.fn.blocks.val[row.val]? := by
  induction seen with
  | start => rfl
  | @next index next before after earlier atRpo changed ih =>
    have different : row.val ≠ (UScalar.cast .Usize next).val := by
      rw [cast_usize]
      intro same
      have sameRow : row = next := UScalar.eq_of_val_eq same
      exact unvisited _ earlier.start_le (Nat.lt_succ_self _) (sameRow.symm ▸ atRpo)
    rw [changed.other_row different]
    exact ih (fun i lo hi => unvisited i lo (hi.trans (Nat.lt_succ_self _)))

/-- The actual RPO contains each visited row once. Its call reads the
original row and supplies the exact body present after the outer loop. -/
theorem PeepholeBlocks.visited_row {lits fi cfg start initial cursor final}
    (seen : PeepholeBlocks lits fi cfg start initial cursor final)
    (unique : cfg.rpo.val.Nodup) {row : U32} {index : Nat}
    (atIndex : cfg.rpo.val[index]? = some row) (scanned : start.val ≤ index) (beforeEnd : index < cursor) :
    ∃ (before after : PeepholeBlockState),
      before.fn.blocks.val[row.val]? = initial.fn.blocks.val[row.val]? ∧
      after.fn.blocks.val[row.val]? = final.fn.blocks.val[row.val]? ∧
      PeepholeBlockChange lits fi (UScalar.cast .Usize row) before after := by
  induction seen with
  | start => omega
  | @next i updated before after earlier atRpo changed ih =>
    have inOrder := (List.getElem?_eq_some_iff.mp atIndex).1
    by_cases finishedEarlier : index < i.val
    · obtain ⟨prior, completed, origin, same, calls⟩ := ih finishedEarlier
      have different : row.val ≠ (UScalar.cast .Usize updated).val := by
        rw [cast_usize]
        intro equal
        have sameRow : row = updated := UScalar.eq_of_val_eq equal
        have actual : cfg.rpo.val[i.val]? = some row := sameRow.symm ▸ atRpo
        have sameIndex := unique.eq_of_getElem?_eq inOrder (atIndex.trans actual.symm)
        omega
      exact ⟨prior, completed, origin, same.trans (changed.other_row different).symm, calls⟩
    · have here : index = i.val := by omega
      subst index
      have sameRow := Option.some.inj (atRpo.symm.trans atIndex)
      subst updated
      have beforeAt := earlier.unvisited_row (row := row) (by
        intro older _ inside same
        have sameIndex := unique.eq_of_getElem?_eq inOrder (atIndex.trans same.symm)
        omega)
      exact ⟨before, after, beforeAt, rfl, changed⟩

private theorem PeepholeBlockChange.emits_row {lits fi row before after}
    (changeAt : PeepholeBlockChange lits fi row before after)
    {original staged : ssa.SsaBlock}
    (originalAt : before.fn.blocks.val[row.val]? = some original)
    (stagedAt : after.fn.blocks.val[row.val]? = some staged) :
    ∃ (initial : PeepholeRowState) (chunks : List (List ssa.SsaInstr)),
      initial = ⟨before.facts, replaceInstructions before.fn row original (alloc.vec.Vec.new ssa.SsaInstr),
        before.origins, alloc.vec.Vec.with_capacity ssa.SsaInstr original.instrs.len⟩ ∧ chunks.length = original.instrs.val.length ∧
      staged.instrs.val = chunks.flatten ∧
      ∀ {column chunk}, chunks[column]? = some chunk →
        PeepholeChunkAt lits.deref fi original.instrs 0#usize initial column
          ((chunks.take column).flatten) chunk := by
  cases changeAt with
  | @change old restored processed term read scan restoredAt rewritten =>
    have same := Option.some.inj (read.symm.trans originalAt)
    subst old
    change (processed.fn.blocks.set row { restored with instrs := processed.output, term := term }).val[row.val]? =
      some staged at stagedAt
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp restoredAt).1] at stagedAt
    obtain rfl := (Option.some.inj stagedAt).symm
    obtain ⟨chunks, count, contents, sites⟩ := scan.emitted_sites
    refine ⟨⟨before.facts, replaceInstructions before.fn row original (alloc.vec.Vec.new ssa.SsaInstr),
      before.origins, alloc.vec.Vec.with_capacity ssa.SsaInstr original.instrs.len⟩, chunks, rfl, ?_, ?_, ?_⟩
    · simpa using count
    · simpa [alloc.vec.Vec.with_capacity] using contents
    · intro column chunk read
      simpa [alloc.vec.Vec.with_capacity] using sites read

/-- The origin table at the start of a row is the actual table after the
preceding rows in the production scan. -/
def PeepholeRowEntry {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) (row : U32) (state : PeepholeRowState) : Prop :=
  ∃ (index next : Usize) (before after : PeepholeBlockState) (origins : alloc.vec.Vec opt.fold.Origin)
      (original : ssa.SsaBlock),
    run.cfg.rpo.val[index.val]? = some row ∧ next.val = index.val + 1 ∧
    run.original.blocks.val[row.val]? = some original ∧
    state = ⟨before.facts,
      replaceInstructions before.fn (UScalar.cast .Usize row) original (alloc.vec.Vec.new ssa.SsaInstr),
      before.origins, alloc.vec.Vec.with_capacity ssa.SsaInstr original.instrs.len⟩ ∧
    PeepholeBlocks input.literals fi run.cfg 0#usize ⟨initial, run.original, run.initialState⟩ index.val before ∧
    PeepholeBlockChange input.literals fi (UScalar.cast .Usize row) before after ∧
    PeepholeBlocks input.literals fi run.cfg next after run.cfg.rpo.val.length
      ⟨final, run.scanned, ⟨run.rawSubstitution, origins⟩⟩

/-- Follow a row through the actual RPO invocation and final substitution.
Each old instruction names the code emitted by its own production call. -/
theorem PeepholeExecution.row_emission {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) {row : U32} {block : ssa.SsaBlock}
    (atSource : run.original.blocks.val[row.val]? = some block)
    (inRpo : row ∈ run.cfg.rpo.val) :
    ∃ (state : PeepholeRowState) (staged target : ssa.SsaBlock) (chunks : List (List ssa.SsaInstr)),
      run.scanned.blocks.val[row.val]? = some staged ∧
      run.updated.blocks.val[row.val]? = some target ∧
      Gvn.RewrittenBlock run.resolved staged target ∧
      chunks.length = block.instrs.val.length ∧ staged.instrs.val = chunks.flatten ∧
      PeepholeRowEntry run row state ∧
      ∀ {column chunk}, chunks[column]? = some chunk →
        PeepholeChunkAt input.literals.deref fi block.instrs 0#usize state column
          ((chunks.take column).flatten) chunk := by
  obtain ⟨origins, sweep⟩ := peephole_blocks (initial := ⟨initial, run.original, run.initialState⟩)
    (by simp) run.rows
  have unique := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
  obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp inRpo
  have indexFits := (List.getElem?_eq_some_iff.mp atIndex).1
  have width : run.cfg.rpo.val.length ≤ Usize.max := run.cfg.rpo.slice.property
  let cursor : Usize := UScalar.ofNatCore index (by scalar_tac)
  have cursorAt : cursor.val = index := UScalar.ofNatCore_val_eq ..
  obtain ⟨selected, before, after, next, found, nextAt, earlier, changed, later⟩ :=
    sweep.visit_at (index := cursor) (by simp) (by simpa only [cursorAt] using indexFits)
  have atCursor : run.cfg.rpo.val[cursor.val]? = some row := cursorAt.symm ▸ atIndex
  cases Option.some.inj (atCursor.symm.trans found)
  have original := earlier.unvisited_row (row := row) (by
    intro i _ past same
    have equal := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atCursor).1
      (atCursor.trans same.symm)
    omega)
  have finished := later.unvisited_row (row := row) (by
    intro i follows _ same
    have equal := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atCursor).1
      (atCursor.trans same.symm)
    omega)
  have originalAt : before.fn.blocks.val[(UScalar.cast .Usize row).val]? = some block := by
    rw [cast_usize, original]
    exact atSource
  obtain ⟨staged, atStage, _, _⟩ := sweep.function_frame.2.2.2 atSource
  have stagedAt : after.fn.blocks.val[(UScalar.cast .Usize row).val]? = some staged := by
    rw [cast_usize, ← finished]
    exact atStage
  obtain ⟨state, chunks, entry, count, contents, sites⟩ := changed.emits_row originalAt stagedAt
  obtain ⟨target, atTarget, rewritten⟩ := run.final_code atStage
  exact ⟨state, staged, target, chunks, atStage, atTarget, rewritten, count, contents,
    ⟨cursor, next, before, after, origins, block, atCursor, nextAt, atSource, entry, earlier, changed, later⟩, sites⟩

private theorem PeepholeBlockChange.terminator {lits fi row before after}
    (changed : PeepholeBlockChange lits fi row before after) {original staged : ssa.SsaBlock}
    (originalAt : before.fn.blocks.val[row.val]? = some original)
    (stagedAt : after.fn.blocks.val[row.val]? = some staged) :
    opt.ir.term_subst_uses original.term after.origins.subst.deref = ok staged.term := by
  cases changed with
  | @change old restored processed term read scan restoredAt rewritten =>
    obtain rfl := Option.some.inj (originalAt.symm.trans read)
    have oldInside := (List.getElem?_eq_some_iff.mp originalAt).1
    have blocks := congrArg ssa.SsaFunction.blocks scan.instruction_frame.fields
    change processed.fn.blocks = before.fn.blocks.set row
      { original with instrs := alloc.vec.Vec.new ssa.SsaInstr } at blocks
    rw [blocks, alloc.vec.Vec.set_val_eq, List.getElem?_set_self oldInside] at restoredAt
    obtain rfl := (Option.some.inj restoredAt).symm
    change (processed.fn.blocks.set row
      { original with instrs := processed.output, term := term }).val[row.val]? = some staged at stagedAt
    have restoredInside : row.val < processed.fn.blocks.val.length := by
      rw [blocks, alloc.vec.Vec.set_val_eq, List.length_set]
      exact oldInside
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self restoredInside] at stagedAt
    cases Option.some.inj stagedAt
    exact rewritten

/-- The staged terminator receives the substitution of its actual row
visit. Unvisited rows go directly to the final substitution. -/
theorem PeepholeExecution.staged_terminator {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) {row : U32} {original staged : ssa.SsaBlock}
    (originalAt : run.original.blocks.val[row.val]? = some original)
    (stagedAt : run.scanned.blocks.val[row.val]? = some staged) :
    staged.term = original.term ∨
      ∃ after : PeepholeBlockState, PeepholeBlockStage run after ∧
        opt.ir.term_subst_uses original.term after.origins.subst.deref = ok staged.term := by
  obtain ⟨origins, sweep⟩ := peephole_blocks (initial := ⟨initial, run.original, run.initialState⟩)
    (by simp) run.rows
  by_cases visited : row ∈ run.cfg.rpo.val
  · obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp visited
    have indexFits := (List.getElem?_eq_some_iff.mp atIndex).1
    have width : run.cfg.rpo.val.length ≤ Usize.max := run.cfg.rpo.slice.property
    let cursor : Usize := UScalar.ofNatCore index (by scalar_tac)
    have cursorAt : cursor.val = index := UScalar.ofNatCore_val_eq ..
    obtain ⟨actual, before, after, next, found, nextAt, earlier, changed, later⟩ :=
      sweep.visit_at (index := cursor) (by simp) (by simpa only [cursorAt] using indexFits)
    rw [cursorAt] at found
    have sameRow := Option.some.inj (found.symm.trans atIndex)
    subst actual
    have unique := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
    have began := earlier.unvisited_row (row := row) (by
      intro i _ inside other
      have same := unique.eq_of_getElem?_eq indexFits (atIndex.trans other.symm)
      omega)
    have finished := later.unvisited_row (row := row) (by
      intro i inside _ other
      have same := unique.eq_of_getElem?_eq indexFits (atIndex.trans other.symm)
      omega)
    have sb : before.fn.blocks.val[(UScalar.cast .Usize row).val]? = some original := by
      rw [cast_usize, began]
      exact originalAt
    have sa : after.fn.blocks.val[(UScalar.cast .Usize row).val]? = some staged := by
      rw [cast_usize, ← finished]
      exact stagedAt
    have through : PeepholeBlocks input.literals fi run.cfg 0#usize
        ⟨initial, run.original, run.initialState⟩ next.val after :=
      nextAt.symm ▸ .next earlier (cursorAt.symm ▸ atIndex) changed
    exact .inr ⟨after, ⟨next, origins, through, later⟩, changed.terminator sb sa⟩
  · have unvisited := sweep.unvisited_row (row := row) (fun _ _ _ found =>
      visited (List.mem_of_getElem? found))
    rw [stagedAt, originalAt] at unvisited
    exact .inl (congrArg ssa.SsaBlock.term (Option.some.inj unvisited))

end BeamcProofs.Opt.FullPassSound.Fold
