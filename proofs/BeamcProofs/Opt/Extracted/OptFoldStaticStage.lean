import BeamcProofs.Opt.Extracted.OptFoldExecution
import BeamcProofs.Opt.Extracted.FoldLiteralStage
import BeamcProofs.Opt.Extracted.FoldProductionStage
import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.Extracted.FoldDrivers
import BeamcProofs.Opt.FullPassSound.Fold.CalleesNotApplyNames

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.OptFold

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound Fold
open Pipeline (replaceFunction)

/-- The actual Fold sweep, annotated with the cleanup stages run on each slot.
Each annotation retains Fold's function lookup and the ordered prune and merge
equations from the cleanup of that same function. -/
inductive CleanupHistory {initial : ssa.SsaProgram} {facts : opt.facts.Facts} :
    {p : ssa.SsaProgram} → {next : opt.facts.Facts} → {i : Usize} →
    History initial facts p next i → Prop where
  | start : CleanupHistory History.start
  | step {p q : ssa.SsaProgram} {before after : opt.facts.Facts} {fi nextIndex : Usize}
      {prior : History initial facts p before fi} {inBounds : fi.val < p.functions.val.length}
      {run : (∃ st st', opt.fold_one p before fi st = ok (q, after, st'))} {advance : fi + 1#usize = ok nextIndex}
      (earlier : CleanupHistory prior) (row : Row p q fi before after)
      (phases : Cleanup.ScheduledExecution row.beforeCleanup row.cleaned) :
      CleanupHistory (History.step prior inBounds run advance)

theorem History.with_cleanup {initial p : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {i : Usize} (history : History initial facts p next i) : CleanupHistory history := by
  induction history with
  | start => exact .start
  | step _ inBounds run advance ih =>
    obtain ⟨row⟩ := row_of_run run
    obtain ⟨phases⟩ := Cleanup.scheduled_execution row.cleanup
    exact .step (inBounds := inBounds) (run := run) (advance := advance) ih row phases

theorem cleanup_history_of_run {initial out : opt.OptRun} (run : opt.opt_fold initial = ok out) :
    ∃ (facts : opt.facts.Facts) (i : Usize) (history : History initial.p initial.fx out.p facts i),
      CleanupHistory history := by
  obtain ⟨facts, i, history⟩ := history_of_run run
  exact ⟨facts, i, history, history.with_cleanup⟩

structure LiteralChecks (p q : ssa.SsaProgram) (fi : Usize) (facts : opt.facts.Facts) where
  function : ssa.SsaFunction
  selected : p.functions.val[fi.val]? = some function
  witnesses : Slice witness.FuncFactsWitness
  declarations : Dce.checkClosureDeclarations p q = true
  checked : opt.facts.check p witnesses = ok facts
  structural : opt.wf.check_program p = ok (.Ok ())
  bounds : FactReadScope.IndexBounds p
  shapes : FoldEntryShapes p
  static : UnboxScalar.StaticReplayProgram p
  ranges : FactsWellFormed facts
  literal : LiteralFoldInput function
  active : ∀ row : Usize, row.val < function.blocks.val.length → execContains facts fi row true

/-- The general Fold domain of a row (`ProductionFoldReplay`): no restriction on the function's
rows. Stated for every lowering `source` of the input, every linked edit of the run and every
runtime that satisfies the stage's contract (on `CoreToFullSsa.program`; the certified build
needs the `programExt` restatement). -/
structure ProductionChecks (contract : ProgramPassContract) (p q : ssa.SsaProgram) (fi : Usize) (facts final : opt.facts.Facts)
    (external : Exports) (target : Program) : Prop where
  declarations : Dce.checkClosureDeclarations p q = true
  replay : ∀ {World : Type} {source : Program}, CoreToFullSsa.program (funIndex := none) p external = some source →
    ∀ {execution : FoldExecution p q fi facts final true} (linked : LinkedFold execution source target)
      (runtime : Runtime World), contract runtime →
      ProductionFoldReplay linked runtime ∧ BifDestinationFacts linked.code.original runtime fi

/-- What a row that Fold changed needs: the literal-box domain (`LiteralChecks`) or the general
domain (`ProductionChecks`). -/
inductive FoldChecks (contract : ProgramPassContract) (p q : ssa.SsaProgram) (fi : Usize) (facts final : opt.facts.Facts)
    (external : Exports) (target : Program) : Prop where
  | literal : Nonempty (LiteralChecks p q fi facts) →
      FoldChecks contract p q fi facts final external target
  | production : ProductionChecks contract p q fi facts final external target →
      FoldChecks contract p q fi facts final external target

structure RowChecks (contract : ProgramPassContract) {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (row : Row p q fi facts next) (external : Exports) where
  foldedCode : Program
  resultCode : Program
  foldedLowered : CoreToFullSsa.program (funIndex := none) row.folded external = some foldedCode
  resultLowered : CoreToFullSsa.program (funIndex := none) q external = some resultCode
  fold : p ≠ row.folded → FoldChecks contract p row.folded fi facts next external foldedCode
  cleanup : row.beforeCleanup ≠ row.cleaned →
    ∀ phases : Cleanup.ScheduledExecution row.beforeCleanup row.cleaned,
      Cleanup.ScheduledInput row.folded fi phases external foldedCode

/-- Check only the inputs and code of the actual rows of a successful sweep. -/
def StaticInput (contract : ProgramPassContract) (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {fi : Usize},
    History initial.p initial.fx p facts fi →
    fi.val < p.functions.val.length →
    (∃ st st', opt.fold_one p facts fi st = ok (q, next, st')) →
    ∀ row : Row p q fi facts next, Nonempty (RowChecks contract row external)

private theorem row_stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {external : Exports} {source : Program}
    (row : Row p q fi facts next) (phases : Cleanup.ScheduledExecution row.beforeCleanup row.cleaned)
    (checks : RowChecks contract row external)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (callees : Fold.ExportsNotApplyUnder contract p) :
    ProductionOptStageR contract source checks.resultCode := by
  have folded : ProductionOptStageR contract source checks.foldedCode := by
    by_cases same : p = row.folded
    · exact .ofIdentity contract (Option.some.inj ((same ▸ before).symm.trans checks.foldedLowered))
    · cases checks.fold same with
      | literal literal =>
        obtain ⟨domain⟩ := literal
        exact .ofFoldLiteralInputsWithBitmap row.foldRun domain.selected before checks.foldedLowered
          outside domain.declarations domain.checked domain.structural domain.bounds domain.shapes
          domain.static domain.ranges domain.literal callees.callees (.inr domain.active)
      | production domain =>
        exact .ofFoldProduction row.foldRun before checks.foldedLowered outside domain.declarations
          (fun linked runtime valid => domain.replay before linked runtime valid)
  have cleaned : ProductionOptStageR contract checks.foldedCode checks.resultCode := by
    have after : CoreToFullSsa.program (funIndex := none) (replaceFunction row.folded fi row.cleaned) external =
        some checks.resultCode := row.output ▸ checks.resultLowered
    by_cases same : row.beforeCleanup = row.cleaned
    · rw [← same, Cleanup.replace_self row.selected] at after
      exact .ofIdentity contract (Option.some.inj (checks.foldedLowered.symm.trans after))
    · exact .ofScheduledCleanupExecution phases row.selected checks.foldedLowered after outside (checks.cleanup same phases)
  exact folded.trans cleaned

/-- A Fold sweep never changes the export table (`fold_function` and the cleanup write back only
the function slot). -/
theorem History.exports_within {initial p : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {i : Usize} (history : History initial facts p next i) : Fold.ExportsWithin p initial := by
  induction history with
  | start => exact .refl _
  | step _ _ run _ ih =>
    obtain ⟨row⟩ := row_of_run run
    have folded := Fold.ExportsWithin.of_functions
      (FoldDrivers.fold_function_updates_only_functions row.foldRun)
    rw [row.output]
    exact ((Fold.ExportsWithin.of_eq rfl).trans folded).trans ih

theorem cleanup_history_stage {contract : ProgramPassContract}
    {initial : opt.OptRun} {p : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {external : Exports} {source : Program}
    {history : History initial.p initial.fx p facts fi} (cleanup : CleanupHistory history)
    (before : CoreToFullSsa.program (funIndex := none) initial.p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : StaticInput contract initial external)
    (callees : Fold.ExportsNotApplyUnder contract initial.p) :
    ∃ code, CoreToFullSsa.program (funIndex := none) p external = some code ∧ ProductionOptStageR contract source code := by
  induction cleanup with
  | start => exact ⟨source, before, .ofIdentity contract rfl⟩
  | @step _ _ _ _ _ _ prior inBounds actual _ _ row phases ih =>
    obtain ⟨middle, lowered, earlier⟩ := ih
    obtain ⟨checks⟩ := checked prior inBounds actual row
    have next := row_stage (contract := contract) row phases checks lowered outside
      (callees.within prior.exports_within)
    exact ⟨checks.resultCode, checks.resultLowered, earlier.trans next⟩

theorem history_stage {contract : ProgramPassContract}
    {initial : opt.OptRun} {p : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {external : Exports} {source : Program}
    (history : History initial.p initial.fx p facts fi)
    (before : CoreToFullSsa.program (funIndex := none) initial.p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : StaticInput contract initial external)
    (callees : Fold.ExportsNotApplyUnder contract initial.p) :
    ∃ code, CoreToFullSsa.program (funIndex := none) p external = some code ∧ ProductionOptStageR contract source code :=
  cleanup_history_stage history.with_cleanup before outside checked callees

end BeamcProofs.Opt.Extracted.OptFold

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

/-- Compose the checked literal Fold and Cleanup phases of every slot in
the real initial Fold sweep. The optimizer epilogue preserves the resulting code. -/
theorem ProductionOptStageR.ofOptFoldStatic {contract : ProgramPassContract}
    {initial out : opt.OptRun} {external : Exports} {source target : Program}
    (run : opt.opt_fold initial = ok out)
    (before : CoreToFullSsa.program (funIndex := none) initial.p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) out.p external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : OptFold.StaticInput contract initial external)
    (callees : Fold.ExportsNotApplyUnder contract initial.p) :
    ProductionOptStageR contract source target := by
  obtain ⟨_, _, history⟩ := OptFold.history_of_run run
  obtain ⟨code, lowered, stage⟩ := OptFold.history_stage (contract := contract) history before outside checked
    callees
  cases Option.some.inj (lowered.symm.trans after)
  exact stage

theorem ProductionOptStage.ofOptFoldStatic {contract : ProgramPassContract}
    {initial out : opt.OptRun} {external : Exports} {source target : Program}
    (run : opt.opt_fold initial = ok out)
    (before : CoreToFullSsa.program (funIndex := none) initial.p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) out.p external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : OptFold.StaticInput contract initial external)
    (callees : Fold.ExportsNotApplyUnder contract initial.p) :
    ProductionOptStage contract source target :=
  (ProductionOptStageR.ofOptFoldStatic run before after outside checked callees).toProductionOptStage

end BeamcProofs.Opt.FullPassSound
