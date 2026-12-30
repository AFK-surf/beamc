import BeamcProofs.Opt.Extracted.OptimizerStaticStage
import BeamcProofs.Opt.Extracted.OptimizerTerminal
import BeamcProofs.Sim.EndToEnd.OptimizerRun

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.Extracted

/-- Link the extracted invocation certified by the static optimizer theorem
to the existing native end-to-end entry. The frontend supplies only the
refinement to the optimizer's actual input entry. -/
theorem VerifiedOptimizerRun.of_static {World : Type} {runtime : Runtime World}
    {contract : ProgramPassContract} (valid : contract runtime)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {source input target : FullSsa.Program} {external : Exports} {start : State World}
    {call : ExportedCall} {sourcePoint targetPoint : Point} {process : Process World}
    (ran : OptimizerResult p plan q)
    (before : CoreToFullSsa.program (funIndex := none) p external = some input)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (frontend : ForwardRewrite.Refines runtime source input start (State.initial sourcePoint process call.args))
    (stage : ProductionOptStage contract input target) (linked : input.RuntimeLinked runtime)
    (callValid : call.ValidFor input) (sourceEntry : call.entry input = some sourcePoint)
    (targetEntry : call.entry target = some targetPoint) :
    VerifiedOptimizerRun runtime p plan q source target start (State.initial targetPoint process call.args) :=
  ⟨ran, external, external, input, _, before, after, frontend,
    forward_refines_of_observable ((stage.sound runtime valid).finite linked call process
      callValid targetEntry sourceEntry)⟩

theorem VerifiedOptimizerRun.of_optimize_program_static {World : Type} {runtime : Runtime World}
    {contract : ProgramPassContract} (valid : contract runtime)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    {source input target : FullSsa.Program} {external : Exports} {start : State World}
    {call : ExportedCall} {sourcePoint targetPoint : Point} {process : Process World}
    (ran : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
    (before : CoreToFullSsa.program (funIndex := none) p external = some input)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : ∀ execution : OptimizerPrefix.Execution p plan q stats,
      Nonempty (OptimizerPrefix.StaticInput contract execution external))
    (frontend : ForwardRewrite.Refines runtime source input start (State.initial sourcePoint process call.args))
    (linked : input.RuntimeLinked runtime)
    (callValid : call.ValidFor input) (sourceEntry : call.entry input = some sourcePoint)
    (targetEntry : call.entry target = some targetPoint) :
    VerifiedOptimizerRun runtime p plan q source target start (State.initial targetPoint process call.args) :=
  .of_static valid (.withStats ran) before after frontend
    (.ofOptimizeProgramStatic ran before after outside checked) linked callValid sourceEntry targetEntry

/-- Return the recorded pipeline and the verified executable result of the
same optimizer invocation, including its final selection. -/
theorem VerifiedOptimizerRun.of_optimize_program_execution_static {World : Type} {runtime : Runtime World}
    {contract : ProgramPassContract} (valid : contract runtime)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    {source input target : FullSsa.Program} {external : Exports} {start : State World}
    {call : ExportedCall} {sourcePoint targetPoint : Point} {process : Process World}
    (ran : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
    (before : CoreToFullSsa.program (funIndex := none) p external = some input)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : ∀ execution : OptimizerPrefix.Execution p plan q stats,
      Nonempty (OptimizerPrefix.RecordedInput contract execution external))
    (frontend : ForwardRewrite.Refines runtime source input start (State.initial sourcePoint process call.args))
    (linked : input.RuntimeLinked runtime)
    (callValid : call.ValidFor input) (sourceEntry : call.entry input = some sourcePoint)
    (targetEntry : call.entry target = some targetPoint) :
    ∃ (execution : OptimizerPrefix.Execution p plan q stats), ∃ _ : OptimizerPrefix.StageHistory execution,
      VerifiedOptimizerRun runtime p plan q source target start (State.initial targetPoint process call.args) := by
  obtain ⟨execution⟩ := OptimizerPrefix.execution_of_run ran
  obtain ⟨checks⟩ := checked execution
  obtain ⟨history, stage⟩ :=
    ProductionOptStage.ofOptimizeProgramExecutionWithHistory (contract := contract) execution before after outside checks
  exact ⟨execution, history,
    .of_static valid (.withStats ran) before after frontend stage linked callValid sourceEntry targetEntry⟩

/-- Recover the Fold and finish milestones from the complete recorded pipeline. -/
theorem VerifiedOptimizerRun.of_optimize_program_fold_cleanup_static {World : Type} {runtime : Runtime World}
    {contract : ProgramPassContract} (valid : contract runtime)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    {source input target : FullSsa.Program} {external : Exports} {start : State World}
    {call : ExportedCall} {sourcePoint targetPoint : Point} {process : Process World}
    (ran : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
    (before : CoreToFullSsa.program (funIndex := none) p external = some input)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : ∀ execution : OptimizerPrefix.Execution p plan q stats,
      Nonempty (OptimizerPrefix.StaticInput contract execution external))
    (frontend : ForwardRewrite.Refines runtime source input start (State.initial sourcePoint process call.args))
    (linked : input.RuntimeLinked runtime)
    (callValid : call.ValidFor input) (sourceEntry : call.entry input = some sourcePoint)
    (targetEntry : call.entry target = some targetPoint) :
    ∃ (execution : OptimizerPrefix.Execution p plan q stats) (facts : opt.facts.Facts) (i : Usize)
      (history : OptFold.History execution.begun.p execution.begun.fx execution.folded.p facts i)
      (last : opt.OptRun), OptFold.CleanupHistory history ∧
      ScalarRounds.ReachedFinish execution.prepared last ∧ opt.opt_finish last p plan = ok (q, stats) ∧
      VerifiedOptimizerRun runtime p plan q source target start (State.initial targetPoint process call.args) := by
  obtain ⟨execution, stages, verified⟩ :=
    of_optimize_program_execution_static valid ran before after outside
      (fun execution => (checked execution).map OptimizerPrefix.StaticInput.withRecordedFinish)
      frontend linked callValid sourceEntry targetEntry
  exact ⟨execution, stages.foldFacts, stages.foldIndex, stages.fold, stages.last, stages.foldStages,
    stages.reached, stages.finish, verified⟩

theorem VerifiedOptimizerRun.of_optimize_program_plain_static {World : Type} {runtime : Runtime World}
    {contract : ProgramPassContract} (valid : contract runtime)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {source input target : FullSsa.Program} {external : Exports} {start : State World}
    {call : ExportedCall} {sourcePoint targetPoint : Point} {process : Process World}
    (ran : opt.optimize_program p plan = ok (.Ok q))
    (before : CoreToFullSsa.program (funIndex := none) p external = some input)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : ∀ {stats : opt.OptStats},
      opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
      ∀ execution : OptimizerPrefix.Execution p plan q stats,
        Nonempty (OptimizerPrefix.StaticInput contract execution external))
    (frontend : ForwardRewrite.Refines runtime source input start (State.initial sourcePoint process call.args))
    (linked : input.RuntimeLinked runtime)
    (callValid : call.ValidFor input) (sourceEntry : call.entry input = some sourcePoint)
    (targetEntry : call.entry target = some targetPoint) :
    VerifiedOptimizerRun runtime p plan q source target start (State.initial targetPoint process call.args) :=
  .of_static valid (.plain ran) before after frontend
    (.ofOptimizeProgramPlainStatic ran before after outside checked) linked callValid sourceEntry targetEntry

/-- Recover the same history from the public optimizer entry, which erases
the statistics of its successful invocation. -/
theorem VerifiedOptimizerRun.of_optimize_program_plain_with_history {World : Type} {runtime : Runtime World}
    {contract : ProgramPassContract} (valid : contract runtime)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {source input target : FullSsa.Program} {external : Exports} {start : State World}
    {call : ExportedCall} {sourcePoint targetPoint : Point} {process : Process World}
    (ran : opt.optimize_program p plan = ok (.Ok q))
    (before : CoreToFullSsa.program (funIndex := none) p external = some input)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : ∀ {stats : opt.OptStats},
      opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
      ∀ execution : OptimizerPrefix.Execution p plan q stats,
        Nonempty (OptimizerPrefix.RecordedInput contract execution external))
    (frontend : ForwardRewrite.Refines runtime source input start (State.initial sourcePoint process call.args))
    (linked : input.RuntimeLinked runtime)
    (callValid : call.ValidFor input) (sourceEntry : call.entry input = some sourcePoint)
    (targetEntry : call.entry target = some targetPoint) :
    ∃ (stats : opt.OptStats) (execution : OptimizerPrefix.Execution p plan q stats),
      ∃ _ : OptimizerPrefix.StageHistory execution,
        VerifiedOptimizerRun runtime p plan q source target start (State.initial targetPoint process call.args) := by
  obtain ⟨stats, executed⟩ := OptimizerPrefix.with_stats_of_plain ran
  obtain ⟨execution, history, verified⟩ :=
    of_optimize_program_execution_static valid executed before after outside (checked executed) frontend linked
      callValid sourceEntry targetEntry
  exact ⟨stats, execution, history, verified⟩

end BeamcProofs.Sim.EndToEnd
