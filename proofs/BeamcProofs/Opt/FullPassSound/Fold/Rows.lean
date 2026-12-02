import BeamcProofs.Opt.FullPassSound.Fold.InstructionSweep
import BeamcProofs.Opt.EscapeCommon

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok)

private abbrev FactRow := alloc.vec.Vec witness.ValFact

def replaceRow (functions : Functions) (f : ssa.SsaFunction) (fi b : Usize)
    (row : ssa.SsaBlock) : Functions :=
  functions.set fi { f with blocks := f.blocks.set b row }

def execContains (facts : opt.facts.Facts) (fi b : Usize) (active : Bool) : Prop :=
  ∃ bits, facts.exec.val[fi.val]? = some bits ∧ opt.util.BitSet.contains bits b = ok active

/-- A production row is either cleared by its executable bitmap or processed
by the complete instruction sweep and the extracted terminator pruner. -/
inductive RowChange (atoms : alloc.vec.Vec String) (fi : Usize) (facts : opt.facts.Facts)
    (useExec : Bool) (defs : alloc.vec.Vec opt.cfg.DefSite) (b : Usize)
    (functions : Functions) : Functions → Prop where
  | inactive {f row} :
      useExec = true → execContains facts fi b false →
      functions.val[fi.val]? = some f → f.blocks.val[b.val]? = some row →
      RowChange atoms fi facts useExec defs b functions
        (replaceRow functions f fi b { row with instrs := alloc.vec.Vec.new _, term := .Unreachable })
  | active {f row middle current edited values pruned} :
      (useExec = false ∨ execContains facts fi b true) →
      functions.val[fi.val]? = some f → f.blocks.val[b.val]? = some row →
      InstructionSweep atoms.deref facts fi b 0#usize functions row.instrs.len.val middle →
      middle.val[fi.val]? = some current → current.blocks.val[b.val]? = some edited →
      facts.vals.val[fi.val]? = some values →
      opt.fold.prune_term current defs.deref (values : FactRow).deref edited.term = ok pruned →
      RowChange atoms fi facts useExec defs b functions
        (replaceRow middle current fi b { edited with term := pruned.getD edited.term })

private theorem replaceRow_same {functions : Functions} {f : ssa.SsaFunction}
    {fi b : Usize} {row : ssa.SsaBlock}
    (functionAt : functions.val[fi.val]? = some f) (blockAt : f.blocks.val[b.val]? = some row) :
    replaceRow functions f fi b row = functions := by
  rw [replaceRow, vector_set_self blockAt]
  exact vector_set_self functionAt

private theorem replace_selected_row {α : Type} {functions : Functions} {fi b : Usize}
    {f : ssa.SsaFunction} {row : ssa.SsaBlock}
    (functionAt : functions.val[fi.val]? = some f) (rowAt : f.blocks.val[b.val]? = some row)
    (rewrite : ssa.SsaBlock → ssa.SsaBlock) (finish : Functions → Result α) :
    (do
      let (fn, restoreFn) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) functions fi
      let (block, restoreBlock) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) fn.blocks b
      finish (restoreFn { fn with blocks := restoreBlock (rewrite block) })) =
      finish (replaceRow functions f fi b (rewrite row)) := by
  rw [vector_mutable_index functionAt, bind_ok]
  change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) f.blocks b) _ = _
  rw [vector_mutable_index rowAt, bind_ok]
  rfl

private theorem prune_active_row {atoms : alloc.vec.Vec String} {fi b j : Usize}
    {facts : opt.facts.Facts} {useExec : Bool} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {functions middle updated : Functions} {f : ssa.SsaFunction} {row : ssa.SsaBlock}
    (gate : useExec = false ∨ execContains facts fi b true)
    (functionAt : functions.val[fi.val]? = some f) (rowAt : f.blocks.val[b.val]? = some row)
    (sweep : InstructionSweep atoms.deref facts fi b 0#usize functions row.instrs.len.val middle)
    (run : (do
      let current ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) middle fi
      let block ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) current.blocks b
      let term ← ssa.SsaTerm.Insts.CoreCloneClone.clone block.term
      let values ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice FactRow) facts.vals fi
      let prune ← opt.fold.prune_term current defs.deref values.deref term
      let changed ← match prune with
        | none => ok middle
        | some term => do
          let (fn, restoreFn) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) middle fi
          let (row, restoreRow) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) fn.blocks b
          ok (restoreFn { fn with blocks := restoreRow { row with term } })
      let next ← b + 1#usize
      (ok (.cont (changed, next)) : Result (ControlFlow (Functions × Usize) (Functions × opt.facts.Facts)))) =
        ok (.cont (updated, j))) :
    RowChange atoms fi facts useExec defs b functions updated ∧ j.val = b.val + 1 := by
  rw [bind_eq_ok] at run
  obtain ⟨current, currentAt, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨edited, editedAt, run⟩ := run
  rw [clone_terminator, bind_ok, bind_eq_ok] at run
  obtain ⟨values, valuesAt, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨pruned, didPrune, run⟩ := run
  have newFunction := vector_index.mp currentAt
  have newRow := vector_index.mp editedAt
  have frame := RowChange.active gate functionAt rowAt sweep newFunction newRow
    (vector_index.mp valuesAt) didPrune
  cases pruned with
  | none =>
    simp only [bind_ok, bind_eq_ok] at run
    obtain ⟨next, advanced, done⟩ := run
    cases Result.ok_injective done
    have same : { edited with term := (none : Option ssa.SsaTerm).getD edited.term } = edited := by
      cases edited
      rfl
    rw [same, replaceRow_same newFunction newRow] at frame
    exact ⟨frame, add1_ok b _ advanced⟩
  | some term =>
    dsimp only at run
    rw [replace_selected_row newFunction newRow (fun row => { row with term }) (fun fs => ok fs),
      bind_ok, bind_eq_ok] at run
    obtain ⟨next, advanced, done⟩ := run
    cases Result.ok_injective done
    exact ⟨frame, add1_ok b _ advanced⟩

/-- The successful extracted row update accounts for all writes, including
the exact cursor and writes on the non-executable path. -/
theorem fold_row_body {atoms : alloc.vec.Vec String} {fi b j limit : Usize}
    {facts : opt.facts.Facts} {useExec : Bool} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {functions updated : Functions}
    (run : opt.fold.fold_function_loop0.body atoms fi facts useExec defs limit functions b =
      ok (.cont (updated, j))) :
    RowChange atoms fi facts useExec defs b functions updated ∧ j.val = b.val + 1 := by
  have active : b < limit := by
    by_contra outside
    simp only [opt.fold.fold_function_loop0.body, ite_eq_right outside] at run
    cases Result.ok_injective run
  cases useExec with
  | false =>
    simp only [opt.fold.fold_function_loop0.body, ite_eq_left active, Bool.false_eq_true,
      ↓reduceIte] at run
    rw [bind_eq_ok] at run
    obtain ⟨f, fRead, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨row, rowRead, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨middle, instructions, run⟩ := run
    exact prune_active_row (.inl rfl) (vector_index.mp fRead) (vector_index.mp rowRead)
      (fold_instruction_sweep (by simp) instructions) run
  | true =>
    simp only [opt.fold.fold_function_loop0.body, ite_eq_left active, ↓reduceIte] at run
    rw [bind_eq_ok] at run
    obtain ⟨bits, bitsRead, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨enabled, test, run⟩ := run
    cases enabled with
    | true =>
      rw [ite_eq_left (show true = true from rfl)] at run
      rw [bind_eq_ok] at run
      obtain ⟨f, fRead, run⟩ := run
      rw [bind_eq_ok] at run
      obtain ⟨row, rowRead, run⟩ := run
      rw [fold_instruction_loop_exec, bind_eq_ok] at run
      obtain ⟨middle, instructions, run⟩ := run
      exact prune_active_row (.inr ⟨bits, vector_index.mp bitsRead, test⟩)
        (vector_index.mp fRead) (vector_index.mp rowRead)
        (fold_instruction_sweep (by simp) instructions) run
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at run
      rw [bind_eq_ok] at run
      obtain ⟨⟨f, store⟩, fRead, run⟩ := run
      change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) f.blocks b) _ =
        _ at run
      rw [bind_eq_ok] at run
      obtain ⟨⟨row, storeRow⟩, rowRead, run⟩ := run
      change Std.bind (b + 1#usize) _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨next, advanced, run⟩ := run
      obtain ⟨fInside, fAt, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ fRead
      obtain ⟨rowInside, rowAt, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ rowRead
      cases Result.ok_injective run
      exact ⟨.inactive rfl ⟨bits, vector_index.mp bitsRead, test⟩
        (List.getElem?_eq_some_iff.mpr ⟨fInside, fAt.symm⟩)
        (List.getElem?_eq_some_iff.mpr ⟨rowInside, rowAt.symm⟩), add1_ok b _ advanced⟩

end BeamcProofs.Opt.FullPassSound.Fold
