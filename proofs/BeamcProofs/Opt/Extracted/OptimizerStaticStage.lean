import BeamcProofs.Opt.Extracted.FinishStaticStage
import BeamcProofs.Opt.Extracted.OptimizerMiddleStage

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.OptimizerPrefix

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Ssa (bind_eq_ok)

/-- Static checks are indexed by a single extracted execution. Every
intermediate program is taken from that execution. -/
structure StaticInput {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} (execution : Execution p plan output stats) (external : Exports) where
  foldedCode : Program
  inlinedCode : Program
  preparedCode : Program
  foldLowered : CoreToFullSsa.program execution.foldChecked.p external = some foldedCode
  inlineLowered : CoreToFullSsa.program execution.inlineChecked.p external = some inlinedCode
  prepareLowered : CoreToFullSsa.program execution.prepared.p external = some preparedCode
  inlineKeys : InlineTco.CheckedKeys execution.foldChecked
  fold : OptFold.StaticInput execution.begun external
  inlineTco : InlineTco.StaticInput execution.foldChecked external
  specialize : Sroa.DriverChecks execution.inlineChecked execution.specialized plan external
  rounds : ScalarRounds.StaticInput execution.prepared external
  finish : ∀ {last}, ScalarRounds.ReachedFinish execution.prepared last → Finish.StaticInput last external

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

/-- Forwarding and rematerialization run during finish. The scalar-round
history records its own pre, speculation, post and end-round stages. -/
def FinishRowStages (f g : ssa.SsaFunction) : Prop :=
  ∃ cleaned rewritten count forwarded unrolled n u r intermediate,
    opt.rewrite.cleanup f = ok cleaned ∧
    opt.rewrite.forward_single_pred_params cleaned = ok (count, rewritten) ∧
    Nonempty (ForwardRewrite.Forwarding cleaned forwarded n) ∧
    opt.spec.unroll_counted forwarded = ok (u, unrolled) ∧
    opt.rewrite.remat_consts unrolled = ok (r, rewritten) ∧
    n + u = ok intermediate ∧ intermediate + r = ok count ∧
    opt.rewrite.cleanup rewritten = ok g

inductive FinishSweepHistory {initial : ssa.SsaProgram} :
    {p : ssa.SsaProgram} → {i : Usize} → Finish.Sweep initial p i → Prop where
  | start : FinishSweepHistory Finish.Sweep.start
  | step {p i j f g} {prior : Finish.Sweep initial p i}
      {selected : p.functions.val[i.val]? = some f} {ran : opt.finish_one f = ok g}
      {advance : i + 1#usize = ok j} (earlier : FinishSweepHistory prior)
      (stages : FinishRowStages f g) : FinishSweepHistory (Finish.Sweep.step prior selected ran advance)

private theorem finish_sweep_history {initial p : ssa.SsaProgram} {i : Usize}
    (sweep : Finish.Sweep initial p i) : FinishSweepHistory sweep := by
  induction sweep with
  | start => exact .start
  | step _ selected ran advance ih =>
    obtain ⟨cleaned, rewritten, count, first, forward, last⟩ := Pipeline.finish_one_stages ran
    obtain ⟨forwarded, unrolled, n, u, r, intermediate, edit, unroll, remat, added, total⟩ :=
      ForwardRewrite.production_stages forward
    exact .step (selected := selected) (ran := ran) (advance := advance) ih
      ⟨cleaned, rewritten, count, forwarded, unrolled, n, u, r, intermediate,
        first, forward, edit, unroll, remat, added, total, last⟩

/-- Record finish whether the final decision selects the optimized candidate
or falls back to the original program. -/
def FinishHistory (last : opt.OptRun) (original : ssa.SsaProgram)
    (plan : witness.ProgramWitness) (output : ssa.SsaProgram) (stats : opt.OptStats) : Prop :=
  (opt.skip last = ok true ∧ opt.opt_result last original true = ok (output, stats)) ∨
    ∃ (rows : Pipeline.RunResult) (flagged : opt.OptRun) (valid : Bool) (i : Usize)
      (sweep : Finish.Sweep last.p (Pipeline.resultProgram rows) i),
      opt.skip last = ok false ∧ opt.opt_finish_loop last 0#usize = ok rows ∧ FinishSweepHistory sweep ∧
      opt.opt_finish_flags (Pipeline.finishLoopRun rows) plan = ok flagged ∧
      opt.opt_verify_final flagged = ok valid ∧ opt.opt_result flagged original valid = ok (output, stats)

theorem finish_history_of_run {last : opt.OptRun} {original output : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.opt_finish last original plan = ok (output, stats)) :
    FinishHistory last original plan output stats := by
  unfold opt.opt_finish at ran
  obtain ⟨skip, tested, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases skip
  · simp only [Bool.false_eq_true, ite_false] at ran
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, swept, ran⟩ :=
      (bind_eq_ok _ _ _).mp ran
    obtain ⟨flagged, flags, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨valid, verified, result⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨i, history⟩ := Finish.sweep_of_run swept
    exact .inr ⟨_, flagged, valid, i, history, tested, swept, finish_sweep_history history,
      flags, verified, result⟩
  · simp only [ite_true] at ran
    exact .inl ⟨tested, ran⟩

/-- The proof-relevant milestones recovered from one optimizer invocation. -/
structure StageHistory {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (execution : Execution p plan output stats) where
  foldFacts : opt.facts.Facts
  foldIndex : Usize
  fold : OptFold.History execution.begun.p execution.begun.fx execution.folded.p foldFacts foldIndex
  foldStages : OptFold.CleanupHistory fold
  inlineTco : InlineTco.Execution execution.foldChecked execution.inlined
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
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program output external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : OptimizerPrefix.StaticInput execution external) :
    ∃ _ : OptimizerPrefix.StageHistory execution, ProductionOptStage contract source target := by
  have begun := (OptimizerPrefix.begin_preserves_lowering execution.beginRun external).trans before
  obtain ⟨facts, i, history, phases⟩ := OptFold.cleanup_history_of_run execution.foldRun
  obtain ⟨foldedCode, foldedLowered, folded⟩ := OptFold.cleanup_history_stage (contract := contract)
    phases begun outside checked.fold
  have foldCode : CoreToFullSsa.program execution.folded.p external = some checked.foldedCode := by
    simpa only [Pipeline.checkpoint_preserves_program execution.foldCheck] using checked.foldLowered
  have sameFolded := Option.some.inj (foldedLowered.symm.trans foldCode)
  have inlineCode : CoreToFullSsa.program execution.inlined.p external = some checked.inlinedCode := by
    simpa only [Pipeline.checkpoint_preserves_program execution.inlineCheck] using checked.inlineLowered
  obtain ⟨inlineRun⟩ := InlineTco.execution_of_run checked.inlineKeys execution.inlineRun
  have inlined : ProductionOptStage contract checked.foldedCode checked.inlinedCode :=
    .ofInlineTcoExecution inlineRun checked.foldLowered inlineCode outside checked.inlineTco
  have afterSroa : CoreToFullSsa.program execution.specialized.p external = some checked.preparedCode := by
    simpa only [execution.prepared_program] using checked.prepareLowered
  obtain ⟨sroa, specs⟩ := ofOptSroaDualAbiStatic (contract := contract) execution.specializeRun
    checked.inlineLowered afterSroa outside checked.specialize
  have preparedSpecs : execution.prepared.specs.val = [] := execution.prepared_specs.symm ▸ specs
  obtain ⟨last, reached, finished⟩ := ScalarRounds.finish_input execution
  have roundStages := ScalarRounds.finish_history_of_reached reached
  obtain ⟨finishCode, atFinish, rounds⟩ := ScalarRounds.finish_history_sound (contract := contract)
    roundStages checked.prepareLowered outside checked.rounds preparedSpecs
  have foldedToCheckpoint : ProductionOptStage contract source checked.foldedCode := sameFolded ▸ folded
  have earlier : ProductionOptStage contract source finishCode :=
    ⟨fun runtime valid => (foldedToCheckpoint.sound runtime valid).trans
      ((inlined.sound runtime valid).trans ((sroa.sound runtime valid).trans (rounds.sound runtime valid)))⟩
  exact ⟨⟨facts, i, history, phases, inlineRun, last, reached, roundStages, finished,
    OptimizerPrefix.finish_history_of_run finished⟩,
    Finish.stage finished before atFinish after earlier outside (checked.finish reached)⟩

/-- Recover the Fold and finish milestones from the checked execution. -/
theorem ProductionOptStage.ofOptimizeProgramExecutionStatic {contract : ProgramPassContract}
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (execution : OptimizerPrefix.Execution p plan output stats)
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program output external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : OptimizerPrefix.StaticInput execution external) :
    ∃ (facts : opt.facts.Facts) (i : Usize)
      (history : OptFold.History execution.begun.p execution.begun.fx execution.folded.p facts i)
      (last : opt.OptRun), OptFold.CleanupHistory history ∧
      ScalarRounds.ReachedFinish execution.prepared last ∧
      opt.opt_finish last p plan = ok (output, stats) ∧ ProductionOptStage contract source target := by
  obtain ⟨stages, stage⟩ :=
    ofOptimizeProgramExecutionWithHistory (contract := contract) execution before after outside checked
  exact ⟨stages.foldFacts, stages.foldIndex, stages.fold, stages.last, stages.foldStages,
    stages.reached, stages.finish, stage⟩

/-- A certificate for the actual optimizer result, including the branch
that discards a rejected candidate and returns the original program. -/
theorem ProductionOptStage.ofOptimizeProgramStatic {contract : ProgramPassContract}
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (.Ok (output, stats)))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program output external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : ∀ execution : OptimizerPrefix.Execution p plan output stats,
      Nonempty (OptimizerPrefix.StaticInput execution external)) :
    ProductionOptStage contract source target := by
  obtain ⟨execution⟩ := OptimizerPrefix.execution_of_run ran
  obtain ⟨checks⟩ := checked execution
  obtain ⟨_, stage⟩ :=
    ofOptimizeProgramExecutionWithHistory (contract := contract) execution before after outside checks
  exact stage

/-- The plain entry point projects the output of the same checked run. -/
theorem ProductionOptStage.ofOptimizeProgramPlainStatic {contract : ProgramPassContract}
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (.Ok output))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program output external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : ∀ {stats : opt.OptStats},
      opt.optimize_program_with_stats p plan = ok (.Ok (output, stats)) →
      ∀ execution : OptimizerPrefix.Execution p plan output stats,
        Nonempty (OptimizerPrefix.StaticInput execution external)) :
    ProductionOptStage contract source target := by
  obtain ⟨_, executed⟩ := OptimizerPrefix.with_stats_of_plain ran
  exact .ofOptimizeProgramStatic executed before after outside (checked executed)

end BeamcProofs.Opt.FullPassSound
