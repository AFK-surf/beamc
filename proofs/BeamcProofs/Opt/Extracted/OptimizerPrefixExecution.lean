import BeamcProofs.Opt.Extracted.PipelineDriverBoundary

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.OptimizerPrefix

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

/-- The initial states observed by one successful optimizer invocation. The
remaining rounds and finish are tied to the same output and counters. -/
structure Execution (p : ssa.SsaProgram) (plan : witness.ProgramWitness)
    (output : ssa.SsaProgram) (stats : opt.OptStats) where
  begun : opt.OptRun
  folded : opt.OptRun
  foldChecked : opt.OptRun
  inlined : opt.OptRun
  inlineChecked : opt.OptRun
  specialized : opt.OptRun
  specializationChecked : opt.OptRun
  prepared : opt.OptRun
  /-- The run `opt_begin` returned; the optimizer folds it with validation off
  (`optimize_program_with_stats` is `optimize_program_with_verify … false`). -/
  started : opt.OptRun
  beginRun : opt.opt_begin p plan = ok (.Ok started)
  startFold : begun = { started with st := { started.st with opt_verify_on := false } }
  foldRun : opt.opt_fold begun = ok folded
  foldCheck : opt.opt_checkpoint folded = ok foldChecked
  inlineRun : opt.opt_inline_tco foldChecked = ok inlined
  inlineCheck : opt.opt_checkpoint inlined = ok inlineChecked
  specializeRun : opt.opt_sroa_dualabi inlineChecked plan = ok specialized
  specializeCheck : opt.opt_checkpoint specialized = ok specializationChecked
  prepareRun : opt.opt_prepare_rounds specializationChecked = ok prepared
  remaining :
    (show Result (core.result.Result (ssa.SsaProgram × opt.OptStats) CompileError) from do
      let enabled ← opt.rounds_enabled prepared
      if enabled then
        let run ← opt.optimize_program_with_verify_loop prepared 0#u32
        let result ← opt.opt_finish run p plan
        ok (core.result.Result.Ok result)
      else
        let result ← opt.opt_finish prepared p plan
        ok (core.result.Result.Ok result)) = ok (core.result.Result.Ok (output, stats))

theorem execution_of_run {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats}
    (run : opt.optimize_program_with_stats p plan = ok (.Ok (output, stats))) :
    Nonempty (Execution p plan output stats) := by
  unfold opt.optimize_program_with_stats opt.optimize_program_with_verify at run
  obtain ⟨started, beginRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases started with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok started =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨folded, foldRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨foldChecked, foldCheck, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inlined, inlineRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inlineChecked, inlineCheck, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨specialized, specializeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨specializationChecked, specializeCheck, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨prepared, prepareRun, run⟩ := (bind_eq_ok _ _ _).mp run
    exact ⟨⟨_, folded, foldChecked, inlined, inlineChecked, specialized,
      specializationChecked, prepared, started, beginRun, rfl, foldRun, foldCheck, inlineRun, inlineCheck,
      specializeRun, specializeCheck, prepareRun, run⟩⟩

/-- Checkpointing and round preparation preserve the actual specialization result. -/
theorem Execution.prepared_program {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} (execution : Execution p plan output stats) :
    execution.prepared.p = execution.specialized.p :=
  (Pipeline.prepare_rounds_preserves_program execution.prepareRun).trans
    (Pipeline.checkpoint_preserves_program execution.specializeCheck)

end BeamcProofs.Opt.Extracted.OptimizerPrefix
