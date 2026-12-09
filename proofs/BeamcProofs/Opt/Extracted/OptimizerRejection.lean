import BeamcProofs.Opt.Extracted.ScalarRoundsExecution

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.OptimizerPrefix

open Aeneas.Std Result BeamcCore.Opt

/-- Finish restores the original after a checkpoint failure or a rejected
final verification when the empty-program fast path is disabled. -/
inductive FinishRejection (input : opt.OptRun) (plan : witness.ProgramWitness) : Prop where
  | checkpoint (nonempty : input.empty = false) (failed : input.fell_back = true)
  | final {rows : Pipeline.RunResult} {prepared : opt.OptRun}
      (active : opt.skip input = ok false)
      (cleanup : opt.opt_finish_loop input 0#usize = ok rows)
      (flags : opt.opt_finish_flags (Pipeline.finishLoopRun rows) plan = ok prepared)
      (nonempty : prepared.empty = false) (rejected : opt.opt_verify_final prepared = ok false)

theorem FinishRejection.output_eq {input : opt.OptRun} {plan : witness.ProgramWitness}
    {p q : ssa.SsaProgram} {stats : opt.OptStats}
    (rejection : FinishRejection input plan)
    (finished : opt.opt_finish input p plan = ok (q, stats)) : q = p := by
  cases rejection with
  | checkpoint nonempty failed =>
    exact congrArg Prod.fst (ok_injective (finished.symm.trans
      (Pipeline.finish_fallback input p plan nonempty failed)))
  | final active cleanup flags nonempty rejected =>
    exact congrArg Prod.fst (ok_injective (finished.symm.trans
      (Pipeline.finish_final_rejection active cleanup flags nonempty rejected)))

/-- Check the finish input reached by the actual prepared state. -/
def Rejected {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} (execution : Execution p plan q stats) : Prop :=
  ∀ {input}, ScalarRounds.ReachedFinish execution.prepared input → FinishRejection input plan

theorem output_of_rejection {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} (ran : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
    (checked : ∀ execution : Execution p plan q stats, Rejected execution) : q = p := by
  obtain ⟨execution⟩ := execution_of_run ran
  obtain ⟨_, reached, finished⟩ := ScalarRounds.finish_input execution
  exact (checked execution reached).output_eq finished

end BeamcProofs.Opt.Extracted.OptimizerPrefix
