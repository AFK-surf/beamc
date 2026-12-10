import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval
import BeamcProofs.Opt.Extracted.KernelEvalHelpers
import BeamcProofs.Opt.Extracted.PipelineDriverBoundary

namespace BeamcProofs.Opt.FullPassSound.OptimizerFixture

open Aeneas Aeneas.Std Result BeamcCore.Opt

/-! Compose the production optimizer driver from checked stage equations. -/

theorem threeRounds {start first second last : opt.OptRun}
    (h₀ : opt.scalar_round start 0#u32 = ok first)
    (h₁ : opt.scalar_round first 1#u32 = ok second)
    (h₂ : opt.scalar_round second 2#u32 = ok last) :
    opt.optimize_program_with_verify_loop start 0#u32 = ok last := by
  have count : opt.SCALAR_ROUNDS = 3#u32 := by rw [opt.SCALAR_ROUNDS]
  have inside₀ : (0#u32 : U32) < 3#u32 := by scalar_tac
  have inside₁ : (1#u32 : U32) < 3#u32 := by scalar_tac
  have inside₂ : (2#u32 : U32) < 3#u32 := by scalar_tac
  have outside : ¬ (3#u32 : U32) < 3#u32 := by scalar_tac
  have add₀ : (0#u32 : U32) + 1#u32 = ok 1#u32 := rfl
  have add₁ : (1#u32 : U32) + 1#u32 = ok 2#u32 := rfl
  have add₂ : (2#u32 : U32) + 1#u32 = ok 3#u32 := rfl
  unfold opt.optimize_program_with_verify_loop
  rw [loop.eq_1]
  simp only [opt.optimize_program_with_verify_loop.body, count, ite_eq_left inside₀, h₀, add₀, bind_ok]
  rw [loop.eq_1]
  simp only [ite_eq_left inside₁, h₁, add₁, bind_ok]
  rw [loop.eq_1]
  simp only [ite_eq_left inside₂, h₂, add₂, bind_ok]
  rw [loop.eq_1]
  simp only [ite_eq_right outside, bind_ok]

theorem optimizeProgramOfStages {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {started folded inlined replaced ready last : opt.OptRun} {stats : opt.OptStats}
    (checkInput : opt.wf.check_program p = ok (.Ok ()))
    (begin : opt.opt_begin_checked p plan = ok started)
    (fold : opt.opt_fold started = ok folded)
    (firstCheck : opt.opt_checkpoint folded = ok folded)
    (inlineTco : opt.opt_inline_tco folded = ok inlined)
    (secondCheck : opt.opt_checkpoint inlined = ok inlined)
    (sroaDualAbi : opt.opt_sroa_dualabi inlined plan = ok replaced)
    (thirdCheck : opt.opt_checkpoint replaced = ok replaced)
    (prepare : opt.opt_prepare_rounds replaced = ok ready)
    (enabled : opt.rounds_enabled ready = ok true)
    (rounds : opt.optimize_program_with_verify_loop ready 0#u32 = ok last)
    (finish : opt.opt_finish last p plan = ok (q, stats))
    (off : started.st.opt_verify_on = false := by rfl) :
    opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) := by
  have same : ({ started with st := { started.st with opt_verify_on := false } } : opt.OptRun) =
      started := by
    rw [← off]
  simp only [opt.optimize_program_with_stats, opt.optimize_program_with_verify, opt.opt_begin,
    checkInput, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, begin, same, fold, firstCheck,
    inlineTco, secondCheck, sroaDualAbi, thirdCheck, prepare, enabled, ite_true, rounds, finish]

theorem checkpointOfCheck {run : opt.OptRun}
    (accepted : opt.wf.check_program run.p = ok (.Ok ())) :
    opt.opt_checkpoint run = ok run := by
  simp only [opt.opt_checkpoint, opt.skip]
  split <;> simp only [bind_ok, accepted, ite_self]

theorem singleStableRound (run : opt.OptRun) (round : U32)
    (one : run.p.functions.length = 1)
    (pre : opt.scalar_pre run.p run.fx 0#usize run.st = ok (run.p, run.fx, run.st))
    (spec : round = 1#u32 → opt.scalar_spec run 0#usize = ok run)
    (post : opt.scalar_post run.p run.fx 0#usize run.st = ok (run.p, run.fx, run.st))
    (epilogue : opt.opt_end_round run round = ok run) :
    opt.scalar_round run round = ok run := by
  have inside : (0#usize : Usize) < run.p.functions.len := by scalar_tac
  have outside : ¬(1#usize : Usize) < run.p.functions.len := by scalar_tac
  have advance : (0#usize : Usize) + 1#usize = ok 1#usize :=
    BeamcProofs.Opt.Extracted.KernelEval.k_add_usize _ _ _ rfl
  have middle : (if round = 1#u32 then opt.scalar_spec run 0#usize else ok run) = ok run := by
    split
    · exact spec (by assumption)
    · rfl
  have step : opt.scalar_round_loop.body round run 0#usize = ok (.cont (run, 1#usize)) := by
    simp only [opt.scalar_round_loop.body, ite_eq_left inside, pre, bind_ok]
    change (do
      let mid ← (if round = 1#u32 then opt.scalar_spec run 0#usize else ok run)
      let (q, facts, stats) ← opt.scalar_post mid.p mid.fx 0#usize mid.st
      let next ← (0#usize : Usize) + 1#usize
      ok (ControlFlow.cont ({ mid with p := q, fx := facts, st := stats }, next))) = _
    simp only [middle, bind_tc_eq, bind_ok, post, advance]
  unfold opt.scalar_round opt.scalar_round_loop
  let body := fun (state : opt.OptRun × Usize) =>
    opt.scalar_round_loop.body round state.1 state.2
  have first : Aeneas.Std.loop body (run, 0#usize) = Aeneas.Std.loop body (run, 1#usize) := by
    rw [loop.eq_1]
    change Aeneas.Std.bind (opt.scalar_round_loop.body round run 0#usize) _ = _
    rw [step, bind_ok]
  rw [first, loop.eq_1]
  dsimp only [body]
  simp only [opt.scalar_round_loop.body, ite_eq_right outside, bind_ok]
  exact epilogue

namespace Evaluation

@[scoped cbv_eval] private theorem evalScalarRounds : opt.SCALAR_ROUNDS = 3#u32 := by
  unfold opt.SCALAR_ROUNDS; rfl
attribute [scoped cbv_eval] BeamcProofs.Opt.Extracted.Pipeline.clone_program

end Evaluation

end BeamcProofs.Opt.FullPassSound.OptimizerFixture
