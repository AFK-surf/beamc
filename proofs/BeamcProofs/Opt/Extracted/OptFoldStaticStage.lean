import BeamcProofs.Opt.Extracted.OptFoldExecution
import BeamcProofs.Opt.Extracted.FoldLiteralStage
import BeamcProofs.Opt.Extracted.CleanupStaticStage

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.OptFold

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound Fold
open Pipeline (replaceFunction)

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

structure RowChecks {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (row : Row p q fi facts next) (external : Exports) where
  foldedCode : Program
  resultCode : Program
  foldedLowered : CoreToFullSsa.program row.folded external = some foldedCode
  resultLowered : CoreToFullSsa.program q external = some resultCode
  fold : p ≠ row.folded → Nonempty (LiteralChecks p row.folded fi facts)
  cleanup : row.beforeCleanup ≠ row.cleaned →
    ∀ phases : Cleanup.Execution row.beforeCleanup row.cleaned,
      Cleanup.StaticInput row.folded fi phases external foldedCode

/-- Check only the inputs and code of the actual rows of a successful sweep. -/
def StaticInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {fi : Usize},
    History initial.p initial.fx p facts fi →
    fi.val < p.functions.val.length →
    opt.fold_one p facts fi = ok (q, next) →
    ∀ row : Row p q fi facts next, Nonempty (RowChecks row external)

private theorem row_stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {external : Exports} {source : Program}
    (row : Row p q fi facts next) (checks : RowChecks row external)
    (before : CoreToFullSsa.program p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) :
    ProductionOptStage contract source checks.resultCode := by
  have folded : ProductionOptStage contract source checks.foldedCode := by
    by_cases same : p = row.folded
    · exact .ofIdentity contract (Option.some.inj ((same ▸ before).symm.trans checks.foldedLowered))
    · obtain ⟨domain⟩ := checks.fold same
      exact .ofFoldLiteralInputsWithBitmap row.foldRun domain.selected before checks.foldedLowered
        outside domain.declarations domain.checked domain.structural domain.bounds domain.shapes
        domain.static domain.ranges domain.literal (.inr domain.active)
  have cleaned : ProductionOptStage contract checks.foldedCode checks.resultCode := by
    have after : CoreToFullSsa.program (replaceFunction row.folded fi row.cleaned) external =
        some checks.resultCode := row.output ▸ checks.resultLowered
    by_cases same : row.beforeCleanup = row.cleaned
    · rw [← same, Cleanup.replace_self row.selected] at after
      exact .ofIdentity contract (Option.some.inj (checks.foldedLowered.symm.trans after))
    · exact .ofCleanupStatic row.cleanup row.selected checks.foldedLowered after outside (checks.cleanup same)
  exact ⟨fun runtime valid => (folded.sound runtime valid).trans (cleaned.sound runtime valid)⟩

theorem history_stage {contract : ProgramPassContract}
    {initial : opt.OptRun} {p : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {external : Exports} {source : Program}
    (history : History initial.p initial.fx p facts fi)
    (before : CoreToFullSsa.program initial.p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : StaticInput initial external) :
    ∃ code, CoreToFullSsa.program p external = some code ∧ ProductionOptStage contract source code := by
  induction history with
  | start => exact ⟨source, before, .ofIdentity contract rfl⟩
  | step prior inBounds actual _ ih =>
    obtain ⟨middle, lowered, earlier⟩ := ih
    obtain ⟨row⟩ := row_of_run actual
    obtain ⟨checks⟩ := checked prior inBounds actual row
    have next := row_stage (contract := contract) row checks lowered outside
    exact ⟨checks.resultCode, checks.resultLowered,
      ⟨fun runtime valid => (earlier.sound runtime valid).trans (next.sound runtime valid)⟩⟩

end BeamcProofs.Opt.Extracted.OptFold

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

/-- Compose the checked literal Fold and Cleanup phases of every slot in
the real initial Fold sweep. The optimizer epilogue preserves the resulting code. -/
theorem ProductionOptStage.ofOptFoldStatic {contract : ProgramPassContract}
    {initial out : opt.OptRun} {external : Exports} {source target : Program}
    (run : opt.opt_fold initial = ok out)
    (before : CoreToFullSsa.program initial.p external = some source)
    (after : CoreToFullSsa.program out.p external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : OptFold.StaticInput initial external) :
    ProductionOptStage contract source target := by
  obtain ⟨_, _, history⟩ := OptFold.history_of_run run
  obtain ⟨code, lowered, stage⟩ := OptFold.history_stage (contract := contract) history before outside checked
  cases Option.some.inj (lowered.symm.trans after)
  exact stage

end BeamcProofs.Opt.FullPassSound
