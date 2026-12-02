import BeamcProofs.Opt.FullPassSound.Fold.FunctionFrame
import BeamcProofs.Opt.FullPassSound.Fold.InstructionPoints

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

/-- Each final block either comes from its actual executable-mask decision
or contains the original instructions rewritten in place and the actual
terminator pruner result. -/
inductive FoldedRow (atoms : Slice String) (fi : Usize) (facts : opt.facts.Facts)
    (useExec : Bool) (defs : alloc.vec.Vec opt.cfg.DefSite) (b : Usize)
    (original : ssa.SsaFunction) (source : ssa.SsaBlock) : ssa.SsaBlock → Prop where
  | inactive : useExec = true → execContains facts fi b false →
      FoldedRow atoms fi facts useExec defs b original source
        { source with instrs := alloc.vec.Vec.new _, term := .Unreachable }
  | active {staged : ssa.SsaFunction} {values : alloc.vec.Vec witness.ValFact}
      {instructions : alloc.vec.Vec ssa.SsaInstr} {pruned : Option ssa.SsaTerm} :
      (useExec = false ∨ execContains facts fi b true) →
      staged.val_types = original.val_types →
      facts.vals.val[fi.val]? = some values →
      opt.fold.prune_term staged defs.deref values.deref source.term = ok pruned →
      instructions.val.length = source.instrs.val.length →
      (∀ {col : Nat} {old : ssa.SsaInstr}, source.instrs.val[col]? = some old →
        ∃ new, instructions.val[col]? = some new ∧ FoldedInstruction atoms facts fi original old new) →
      FoldedRow atoms fi facts useExec defs b original source
        { source with instrs := instructions, term := pruned.getD source.term }

theorem RowChange.folded {atoms fi facts useExec defs b functions updated}
    (changes : RowChange atoms fi facts useExec defs b functions updated)
    {original source : ssa.SsaFunction} {row : ssa.SsaBlock}
    (types : source.val_types = original.val_types)
    (functionAt : functions.val[fi.val]? = some source)
    (rowAt : source.blocks.val[b.val]? = some row) :
    ∃ new, updated = replaceRow functions source fi b new ∧
      FoldedRow atoms.deref fi facts useExec defs b original row new := by
  cases changes with
  | @inactive f old usingExec test selected atRow =>
    have same := Option.some.inj (selected.symm.trans functionAt)
    subst f
    have sameRow := Option.some.inj (atRow.symm.trans rowAt)
    subst old
    exact ⟨_, rfl, .inactive usingExec test⟩
  | @active f old middle current edited values pruned gate selected atRow sweep found editedAt factsAt prune =>
    have same := Option.some.inj (selected.symm.trans functionAt)
    subst f
    have sameRow := Option.some.inj (atRow.symm.trans rowAt)
    subst old
    obtain ⟨instructions, frame, width⟩ := sweep.row_frame functionAt rowAt
    have currentAt : middle.val[fi.val]? =
        some { source with blocks := source.blocks.set b { row with instrs := instructions } } := by
      rw [frame]
      exact vector_get_set (List.getElem?_eq_some_iff.mp functionAt).1
    have functionIdentity := Option.some.inj (found.symm.trans currentAt)
    subst current
    have outRow :
        (source.blocks.set b { row with instrs := instructions }).val[b.val]? =
          some { row with instrs := instructions } :=
      vector_get_set (List.getElem?_eq_some_iff.mp rowAt).1
    have blockIdentity := Option.some.inj (editedAt.symm.trans outRow)
    subst edited
    let staged : ssa.SsaFunction :=
      { source with blocks := source.blocks.set b { row with instrs := instructions } }
    refine ⟨{ row with instrs := instructions, term := pruned.getD row.term }, ?_,
      .active (staged := staged) gate types factsAt prune width ?_⟩
    · simp only [replaceRow, frame, vector_set_twice]
    · intro col originalInstruction located
      obtain ⟨result, stored, rewrite⟩ := sweep.instruction_at functionAt rowAt located
      have inside : col < row.instrs.len.val := (List.getElem?_eq_some_iff.mp located).1
      rw [ite_eq_left inside] at rewrite
      unfold arenaInstruction at stored
      rw [currentAt] at stored
      change (do
        let block ← (source.blocks.set b { row with instrs := instructions }).val[b.val]?
        block.instrs.val[col]?) = _ at stored
      rw [outRow] at stored
      obtain ⟨intrinsic, folded, inlined, summarized, produces⟩ := rewrite
      rw [fold_instruction_same_types types] at summarized
      exact ⟨result, stored, intrinsic, folded, inlined, summarized, produces⟩

def arenaRow (functions : Functions) (fi : Usize) (index : Nat) : Option ssa.SsaBlock := do
  let f ← functions.val[fi.val]?
  f.blocks.val[index]?

/-- The final program contains the exact Fold output of each original block. -/
theorem RowSweep.row_at {atoms fi facts useExec defs initial cursor updated}
    (sweep : RowSweep atoms fi facts useExec defs 0#usize initial cursor updated)
    {original : ssa.SsaFunction} (functionAt : initial.val[fi.val]? = some original) :
    ∀ {index : Usize} {old : ssa.SsaBlock}, original.blocks.val[index.val]? = some old →
      ∃ new, arenaRow updated fi index.val = some new ∧
        if index.val < cursor then FoldedRow atoms.deref fi facts useExec defs index original old new
        else new = old := by
  induction sweep with
  | start =>
    intro index old found
    exact ⟨old, by simp [arenaRow, functionAt, found], by simp⟩
  | @next index before after earlier changeAt ih =>
    intro queried old found
    obtain ⟨current, stored, shape⟩ := earlier.function_frame functionAt
    have currentAt : before.val[fi.val]? = some current := by
      rw [stored]
      exact vector_get_set (List.getElem?_eq_some_iff.mp functionAt).1
    have code := shape.codeOnly
    have types : current.val_types = original.val_types := by
      have fields := congrArg ssa.SsaFunction.val_types code
      exact fields
    obtain ⟨now, nowAt, nowKind⟩ := ih found
    have inCurrent : current.blocks.val[queried.val]? = some now := by
      simpa [arenaRow, currentAt] using nowAt
    by_cases chosen : queried = index
    · subst queried
      rw [ite_eq_right (Nat.lt_irrefl _)] at nowKind
      subst now
      obtain ⟨out, written, folded⟩ := changeAt.folded types currentAt inCurrent
      refine ⟨out, ?_, by simpa only [Nat.lt_succ_self, ite_true] using folded⟩
      have fNow : after.val[fi.val]? = some { current with blocks := current.blocks.set index out } := by
        rw [written, replaceRow]
        exact vector_get_set (List.getElem?_eq_some_iff.mp currentAt).1
      have rowNow : (current.blocks.set index out).val[index.val]? = some out :=
        vector_get_set (List.getElem?_eq_some_iff.mp inCurrent).1
      unfold arenaRow
      rw [fNow]
      exact rowNow
    · obtain ⟨changeSource, changeTarget, changeBlock, written, _⟩ := changeAt.only_row currentAt
      have different : index.val ≠ queried.val := by
        intro same
        exact chosen (UScalar.eq_of_val_eq same.symm)
      have fNow : after.val[fi.val]? =
          some { current with blocks := current.blocks.set index changeTarget } := by
        rw [written, replaceRow]
        exact vector_get_set (List.getElem?_eq_some_iff.mp currentAt).1
      have rowNow : (current.blocks.set index changeTarget).val[queried.val]? = some now := by
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne different]
        exact inCurrent
      have equalCut : queried.val < index.val + 1 ↔ queried.val < index.val := by omega
      refine ⟨now, ?_, by simpa only [equalCut] using nowKind⟩
      unfold arenaRow
      rw [fNow]
      exact rowNow

end BeamcProofs.Opt.FullPassSound.Fold
