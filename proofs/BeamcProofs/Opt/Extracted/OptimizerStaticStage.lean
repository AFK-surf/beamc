import BeamcProofs.Opt.Extracted.FinishStaticStage
import BeamcProofs.Opt.Extracted.OptimizerMiddleStage

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.OptimizerPrefix

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.FullPassSound (ProgramPassContract)

/-- Static checks are indexed by a single extracted execution. Every
intermediate program is taken from that execution. -/
structure StaticInput (contract : ProgramPassContract) {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} (execution : Execution p plan output stats) (external : Exports)
    (finishCheck : opt.OptRun → Exports → Prop := Finish.StaticInput)
    (inlineMode : InlineTco.CheckMode := .unchanged) where
  foldedCode : Program
  inlinedCode : Program
  preparedCode : Program
  foldLowered : CoreToFullSsa.program (funIndex := none) execution.foldChecked.p external = some foldedCode
  inlineLowered : CoreToFullSsa.program (funIndex := none) execution.inlineChecked.p external = some inlinedCode
  prepareLowered : CoreToFullSsa.program (funIndex := none) execution.prepared.p external = some preparedCode
  inlineKeys : inlineMode.inlineInput execution.foldChecked external
  fold : OptFold.StaticInput contract execution.begun external
  /-- `NO-APPLY-FACT-NOT-THREADED` (optimizer half): one fact on the optimizer's input; every
  stage reads it on its own input through `Fold.ExportsWithin`. -/
  callees : BeamcProofs.Opt.FullPassSound.Fold.ExportsNotApplyUnder contract p
  inlineTco : inlineMode.tcoInput execution.foldChecked external
  specialize : Sroa.DriverChecks execution.inlineChecked execution.specialized plan external
  rounds : ScalarRounds.StaticInput contract execution.prepared external
  finish : ∀ {last}, ScalarRounds.ReachedFinish execution.prepared last → finishCheck last external

abbrev RecordedInput (contract : ProgramPassContract) {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} (execution : Execution p plan output stats) (external : Exports) :=
  StaticInput contract execution external Finish.RecordedInput .recorded

def StaticInput.withRecordedInline {contract : ProgramPassContract} {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} {execution : Execution p plan output stats} {external : Exports}
    {finishCheck : opt.OptRun → Exports → Prop} (checked : StaticInput contract execution external finishCheck) :
    StaticInput contract execution external finishCheck .recorded :=
  { checked with
    inlineKeys := InlineTco.CheckedKeys.recorded checked.inlineKeys
    inlineTco := InlineTco.StaticInput.recorded checked.inlineTco checked.inlineKeys }

def StaticInput.withRecordedFinish {contract : ProgramPassContract} {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} {execution : Execution p plan output stats} {external : Exports}
    (checked : StaticInput contract execution external) : RecordedInput contract execution external :=
  { checked.withRecordedInline with finish := fun reached => Finish.StaticInput.recorded (checked.finish reached) }

theorem with_stats_of_plain {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (.Ok q)) :
    ∃ stats, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) := by
  unfold opt.optimize_program at ran
  obtain ⟨result, ranWithStats, matched⟩ := (bind_eq_ok _ _ _).mp ran
  cases result with
  | Err error => cases ok_injective matched
  | Ok pair =>
    obtain ⟨output, stats⟩ := pair
    cases ok_injective matched
    exact ⟨stats, ranWithStats⟩

/-- The proof-relevant milestones recovered from one optimizer invocation. -/
structure StageHistory {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (execution : Execution p plan output stats) where
  foldFacts : opt.facts.Facts
  foldIndex : Usize
  fold : OptFold.History execution.begun.p execution.begun.fx execution.folded.p foldFacts foldIndex
  foldStages : OptFold.CleanupHistory fold
  inlineTco : InlineTco.RecordedExecution execution.foldChecked execution.inlined
  last : opt.OptRun
  reached : ScalarRounds.ReachedFinish execution.prepared last
  rounds : ScalarRounds.FinishHistory execution.prepared last
  finish : opt.opt_finish last p plan = ok (output, stats)
  finishStages : FinishHistory last p plan output stats

end BeamcProofs.Opt.Extracted.OptimizerPrefix

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

/-- Build the stage from the recorded Inline/TCO and scalar histories.
The same finish equation supplies the final selection and the forwarding trace. -/
theorem ProductionOptStage.ofOptimizeProgramExecutionWithHistory {contract : ProgramPassContract}
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (execution : OptimizerPrefix.Execution p plan output stats)
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) output external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : OptimizerPrefix.RecordedInput contract execution external) :
    ∃ _ : OptimizerPrefix.StageHistory execution, ProductionOptStage contract source target := by
  have begun := (execution.begin_lowering external).trans before
  obtain ⟨facts, i, history, phases⟩ := OptFold.cleanup_history_of_run execution.foldRun
  obtain ⟨foldedCode, foldedLowered, folded⟩ := OptFold.cleanup_history_stage (contract := contract)
    phases begun outside checked.fold (BeamcProofs.Opt.FullPassSound.Fold.ExportsNotApplyUnder.within checked.callees execution.begin_exports_within)
  have foldCode : CoreToFullSsa.program (funIndex := none) execution.folded.p external = some checked.foldedCode := by
    simpa only [Pipeline.checkpoint_preserves_program execution.foldCheck] using checked.foldLowered
  have sameFolded := Option.some.inj (foldedLowered.symm.trans foldCode)
  have inlineCode : CoreToFullSsa.program (funIndex := none) execution.inlined.p external = some checked.inlinedCode := by
    simpa only [Pipeline.checkpoint_preserves_program execution.inlineCheck] using checked.inlineLowered
  obtain ⟨inlineRun⟩ := InlineTco.recorded_execution_of_run execution.inlineRun
  have inlined : ProductionOptStage contract checked.foldedCode checked.inlinedCode :=
    .ofRecordedInlineTcoExecution inlineRun checked.foldLowered inlineCode outside checked.inlineKeys checked.inlineTco
  have afterSroa : CoreToFullSsa.program (funIndex := none) execution.specialized.p external = some checked.preparedCode := by
    simpa only [execution.prepared_program] using checked.prepareLowered
  obtain ⟨sroa, specs⟩ := ofOptSroaDualAbiStatic (contract := contract) execution.specializeRun
    checked.inlineLowered afterSroa outside checked.specialize
  have preparedSpecs : execution.prepared.specs.val = [] := execution.prepared_specs.symm ▸ specs
  obtain ⟨last, reached, finished⟩ := ScalarRounds.finish_input execution
  have roundStages := ScalarRounds.finish_history_of_reached reached
  obtain ⟨finishCode, atFinish, rounds⟩ := ScalarRounds.finish_history_sound (contract := contract)
    roundStages checked.prepareLowered outside checked.rounds preparedSpecs
    (BeamcProofs.Opt.FullPassSound.Fold.ExportsNotApplyUnder.within checked.callees
      (ExportsKept.prepared execution))
  have foldedToCheckpoint : ProductionOptStage contract source checked.foldedCode :=
    sameFolded ▸ folded.toProductionOptStage
  have earlier : ProductionOptStage contract source finishCode :=
    ⟨fun runtime valid => (foldedToCheckpoint.sound runtime valid).trans
      ((inlined.sound runtime valid).trans ((sroa.sound runtime valid).trans (rounds.sound runtime valid)))⟩
  have finishStages := OptimizerPrefix.finish_history_of_run finished
  exact ⟨⟨facts, i, history, phases, inlineRun, last, reached, roundStages, finished, finishStages⟩,
    Finish.stage_from_history finishStages before atFinish after earlier outside (checked.finish reached)⟩

/-- Recover the Fold and finish milestones from the checked execution. -/
theorem ProductionOptStage.ofOptimizeProgramExecutionStatic {contract : ProgramPassContract}
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (execution : OptimizerPrefix.Execution p plan output stats)
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) output external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : OptimizerPrefix.StaticInput contract execution external) :
    ∃ (facts : opt.facts.Facts) (i : Usize)
      (history : OptFold.History execution.begun.p execution.begun.fx execution.folded.p facts i)
      (last : opt.OptRun), OptFold.CleanupHistory history ∧
      ScalarRounds.ReachedFinish execution.prepared last ∧
      opt.opt_finish last p plan = ok (output, stats) ∧ ProductionOptStage contract source target := by
  obtain ⟨stages, stage⟩ :=
    ofOptimizeProgramExecutionWithHistory (contract := contract) execution before after outside checked.withRecordedFinish
  exact ⟨stages.foldFacts, stages.foldIndex, stages.fold, stages.last, stages.foldStages,
    stages.reached, stages.finish, stage⟩

/-- A certificate for the actual optimizer result, including the branch
that discards a rejected candidate and returns the original program. -/
theorem ProductionOptStage.ofOptimizeProgramStatic {contract : ProgramPassContract}
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (.Ok (output, stats)))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) output external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : ∀ execution : OptimizerPrefix.Execution p plan output stats,
      Nonempty (OptimizerPrefix.StaticInput contract execution external)) :
    ProductionOptStage contract source target := by
  obtain ⟨execution⟩ := OptimizerPrefix.execution_of_run ran
  obtain ⟨checks⟩ := checked execution
  obtain ⟨_, stage⟩ :=
    ofOptimizeProgramExecutionWithHistory (contract := contract) execution before after outside checks.withRecordedFinish
  exact stage

/-- The plain entry point projects the output of the same checked run. -/
theorem ProductionOptStage.ofOptimizeProgramPlainStatic {contract : ProgramPassContract}
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (.Ok output))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) output external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : ∀ {stats : opt.OptStats},
      opt.optimize_program_with_stats p plan = ok (.Ok (output, stats)) →
      ∀ execution : OptimizerPrefix.Execution p plan output stats,
        Nonempty (OptimizerPrefix.StaticInput contract execution external)) :
    ProductionOptStage contract source target := by
  obtain ⟨_, executed⟩ := OptimizerPrefix.with_stats_of_plain ran
  exact .ofOptimizeProgramStatic executed before after outside (checked executed)

end BeamcProofs.Opt.FullPassSound
