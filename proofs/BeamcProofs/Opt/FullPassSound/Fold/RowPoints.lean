import BeamcProofs.Opt.FullPassSound.Fold.FunctionFrame
import BeamcProofs.Opt.FullPassSound.Fold.ComparisonPreserved

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

/-- A staged comparison retains its original instruction coordinate. -/
def ComparisonOrigins (original staged : ssa.SsaFunction) : Prop :=
  ∀ {row : Usize} {block : ssa.SsaBlock} {column : Nat} {instruction : ssa.SsaInstr},
    staged.blocks.val[row.val]? = some block →
    block.instrs.val[column]? = some instruction →
    IsComparison instruction →
    ∃ source, original.blocks.val[row.val]? = some source ∧
      source.instrs.val[column]? = some instruction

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
      ComparisonOrigins original staged →
      FoldedRow atoms fi facts useExec defs b original source
        { source with instrs := instructions, term := pruned.getD source.term }

theorem FoldedRow.comparison_at {atoms fi facts useExec defs row original before after}
    (folded : FoldedRow atoms fi facts useExec defs row original before after)
    {column : Nat} {instruction : ssa.SsaInstr}
    (found : after.instrs.val[column]? = some instruction)
    (comparison : IsComparison instruction) :
    before.instrs.val[column]? = some instruction := by
  cases folded with
  | inactive _ _ => cases found
  | active _ _ _ _ width rewritten _ =>
    have within : column < before.instrs.val.length :=
      width ▸ (List.getElem?_eq_some_iff.mp found).1
    have old := List.getElem?_eq_getElem within
    obtain ⟨new, atNew, rule⟩ := rewritten old
    cases Option.some.inj (atNew.symm.trans found)
    rw [rule.comparison_unchanged comparison] at old
    exact old

theorem RowChange.folded {atoms fi facts useExec defs b functions updated}
    (changes : RowChange atoms fi facts useExec defs b functions updated)
    {original source : ssa.SsaFunction} {row : ssa.SsaBlock}
    (types : source.val_types = original.val_types)
    (sourceComparisons : ComparisonOrigins original source)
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
    have visited : ∀ {col : Nat} {originalInstruction : ssa.SsaInstr},
        row.instrs.val[col]? = some originalInstruction →
        ∃ result, instructions.val[col]? = some result ∧
          FoldedInstruction atoms.deref facts fi original originalInstruction result := by
      intro col originalInstruction located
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
    have comparisons : ComparisonOrigins original staged := by
      intro selected current column instruction atStage read comparison
      change (source.blocks.set b { row with instrs := instructions }).val[selected.val]? =
        some current at atStage
      by_cases same : selected = b
      · subst selected
        cases Option.some.inj (outRow.symm.trans atStage)
        have within : column < row.instrs.val.length :=
          width ▸ (List.getElem?_eq_some_iff.mp read).1
        have atOld := List.getElem?_eq_getElem within
        obtain ⟨new, atNew, rewrite⟩ := visited atOld
        cases Option.some.inj (atNew.symm.trans read)
        rw [rewrite.comparison_unchanged comparison] at atOld
        exact sourceComparisons rowAt atOld comparison
      · have distinct : b.val ≠ selected.val := fun equal => same (UScalar.eq_of_val_eq equal.symm)
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne distinct] at atStage
        exact sourceComparisons atStage read comparison
    refine ⟨{ row with instrs := instructions, term := pruned.getD row.term }, ?_,
      .active (staged := staged) gate types factsAt prune width visited comparisons⟩
    simp only [replaceRow, frame, vector_set_twice]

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
    have currentComparisons : ComparisonOrigins original current := by
      intro row block column instruction currentRow read comparison
      have within : row.val < original.blocks.val.length := by
        rw [← shape.width]
        exact (List.getElem?_eq_some_iff.mp currentRow).1
      have sourceRow := List.getElem?_eq_getElem within
      obtain ⟨now, nowAt, origin⟩ := ih (index := row) sourceRow
      have actual : current.blocks.val[row.val]? = some now := by
        simpa [arenaRow, currentAt] using nowAt
      cases Option.some.inj (actual.symm.trans currentRow)
      by_cases processed : row.val < index.val
      · rw [ite_eq_left processed] at origin
        exact ⟨_, sourceRow, origin.comparison_at read comparison⟩
      · rw [ite_eq_right processed] at origin
        exact ⟨_, sourceRow, origin ▸ read⟩
    obtain ⟨now, nowAt, nowKind⟩ := ih found
    have inCurrent : current.blocks.val[queried.val]? = some now := by
      simpa [arenaRow, currentAt] using nowAt
    by_cases chosen : queried = index
    · subst queried
      rw [ite_eq_right (Nat.lt_irrefl _)] at nowKind
      subst now
      obtain ⟨out, written, folded⟩ := changeAt.folded types currentComparisons currentAt inCurrent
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
