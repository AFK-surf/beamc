import BeamcProofs.Opt.Extracted.OptimizerPrefixStage
import BeamcProofs.Opt.Extracted.ScalarRoundsStaticStage
import BeamcProofs.Opt.Extracted.ExportsKeptPrefix

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.OptimizerPrefix

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

private theorem checkpoint_preserves_specs {before after : opt.OptRun}
    (run : opt.opt_checkpoint before = ok after) : after.specs = before.specs := by
  unfold opt.opt_checkpoint at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · cases ok_injective run
    rfl
  · obtain ⟨checked, _, saved⟩ := (bind_eq_ok _ _ _).mp run
    cases checked <;> cases ok_injective saved <;> rfl

private theorem prepare_preserves_specs {before after : opt.OptRun}
    (run : opt.opt_prepare_rounds before = ok after) : after.specs = before.specs := by
  unfold opt.opt_prepare_rounds at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · cases ok_injective run
    rfl
  · obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp run
    cases ok_injective saved
    rfl

theorem Execution.prepared_specs {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} (execution : Execution p plan output stats) :
    execution.prepared.specs = execution.specialized.specs :=
  (prepare_preserves_specs execution.prepareRun).trans
    (checkpoint_preserves_specs execution.specializeCheck)

end BeamcProofs.Opt.Extracted.OptimizerPrefix

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

/-- Certify the middle of the same production trajectory through all enabled
scalar rounds, returning the exact input and equation for finish. -/
theorem ProductionOptStage.ofOptimizeProgramMiddleStatic {contract : ProgramPassContract}
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (execution : OptimizerPrefix.Execution p plan output stats)
    {external : Exports} {source prepared : Program}
    (before : CoreToFullSsa.program (funIndex := none) execution.inlineChecked.p external = some source)
    (afterPrepare : CoreToFullSsa.program (funIndex := none) execution.prepared.p external = some prepared)
    (outside : ScalarPost.ExternalWithoutCode external)
    (sroaChecks : Sroa.DriverChecks execution.inlineChecked execution.specialized plan external)
    (roundChecks : ScalarRounds.StaticInput contract execution.prepared external)
    (callees : Fold.ExportsNotApplyUnder contract p) :
    ∃ finishInput target, ScalarRounds.ReachedFinish execution.prepared finishInput ∧
      opt.opt_finish finishInput p plan = ok (output, stats) ∧
      CoreToFullSsa.program (funIndex := none) finishInput.p external = some target ∧
      ProductionOptStage contract source target := by
  have afterSroa : CoreToFullSsa.program (funIndex := none) execution.specialized.p external = some prepared := by
    simpa only [execution.prepared_program] using afterPrepare
  obtain ⟨sroa, specs⟩ := ofOptSroaDualAbiStatic (contract := contract)
    execution.specializeRun before afterSroa outside sroaChecks
  have preparedSpecs : execution.prepared.specs.val = [] := execution.prepared_specs.symm ▸ specs
  obtain ⟨last, ran, finished⟩ := ScalarRounds.finish_input execution
  rcases ran with ⟨off, rfl⟩ | ⟨enabled, rounds⟩
  · exact ⟨_, prepared, .inl ⟨off, rfl⟩, finished, afterPrepare, sroa⟩
  · obtain ⟨_, history⟩ := ScalarRounds.history_of_run rounds
    obtain ⟨target, lowered, scalar, _⟩ :=
      ScalarRounds.history_stage (contract := contract) history afterPrepare outside roundChecks preparedSpecs
        (Fold.ExportsNotApplyUnder.within callees (ExportsKept.prepared execution))
    exact ⟨last, target, .inr ⟨enabled, rounds⟩, finished, lowered,
      ⟨fun runtime valid => (sroa.sound runtime valid).trans (scalar.sound runtime valid)⟩⟩

/-- The prefix and the middle are related to one another by the states of a
single successful optimizer run. Finish remains an extracted equation. -/
theorem ProductionOptStage.ofOptimizeProgramThroughRoundsStatic {contract : ProgramPassContract}
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (execution : OptimizerPrefix.Execution p plan output stats)
    {external : Exports} {source folded inlined prepared : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (afterFold : CoreToFullSsa.program (funIndex := none) execution.foldChecked.p external = some folded)
    (afterInline : CoreToFullSsa.program (funIndex := none) execution.inlineChecked.p external = some inlined)
    (afterPrepare : CoreToFullSsa.program (funIndex := none) execution.prepared.p external = some prepared)
    (inlineKeys : InlineTco.CheckedKeys execution.foldChecked)
    (outside : ScalarPost.ExternalWithoutCode external)
    (foldChecks : OptFold.StaticInput contract execution.begun external)
    (inlineChecks : InlineTco.StaticInput execution.foldChecked external)
    (sroaChecks : Sroa.DriverChecks execution.inlineChecked execution.specialized plan external)
    (roundChecks : ScalarRounds.StaticInput contract execution.prepared external)
    (callees : Fold.ExportsNotApplyUnder contract p) :
    ∃ finishInput target, ScalarRounds.ReachedFinish execution.prepared finishInput ∧
      opt.opt_finish finishInput p plan = ok (output, stats) ∧
      CoreToFullSsa.program (funIndex := none) finishInput.p external = some target ∧
      ProductionOptStage contract source target := by
  have prefixStage : ProductionOptStage contract source inlined :=
    .ofOptimizeProgramPrefixStatic execution before afterFold afterInline inlineKeys outside foldChecks inlineChecks
      callees
  obtain ⟨last, target, reached, finished, lowered, middle⟩ := ofOptimizeProgramMiddleStatic (contract := contract)
    execution afterInline afterPrepare outside sroaChecks roundChecks callees
  exact ⟨last, target, reached, finished, lowered,
    ⟨fun runtime valid => (prefixStage.sound runtime valid).trans (middle.sound runtime valid)⟩⟩

end BeamcProofs.Opt.FullPassSound
