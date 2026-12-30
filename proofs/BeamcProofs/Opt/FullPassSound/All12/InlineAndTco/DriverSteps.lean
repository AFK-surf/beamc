import BeamcProofs.Opt.FullPassSound.All12.OptimizerFixture
import BeamcProofs.Opt.Extracted.PipelineResult

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco

open Aeneas Aeneas.Std Result BeamcCore.Opt

/-- Advance the extracted scalar loop by one function using its checked stage equations. -/
theorem scalarStep {before pre middle after : opt.OptRun} {round : U32} {index next : Usize}
    (inside : index < before.p.functions.len)
    (preEval : opt.scalar_pre before.p before.fx index before.st = ok (pre.p, pre.fx, pre.st))
    (preState : { before with p := pre.p, fx := pre.fx, st := pre.st } = pre)
    (specEval : (if round = 1#u32 then opt.scalar_spec pre index else ok pre) = ok middle)
    (postEval : opt.scalar_post middle.p middle.fx index middle.st = ok (after.p, after.fx, after.st))
    (postState : { middle with p := after.p, fx := after.fx, st := after.st } = after)
    (advance : index + 1#usize = ok next) :
    opt.scalar_round_loop.body round before index = ok (.cont (after, next)) := by
  simp only [opt.scalar_round_loop.body, ite_eq_left inside, preEval, bind_ok]
  change (do
    let mid ← (if round = 1#u32 then opt.scalar_spec
      { before with p := pre.p, fx := pre.fx, st := pre.st } index else
      ok { before with p := pre.p, fx := pre.fx, st := pre.st })
    let (p, facts, stats) ← opt.scalar_post mid.p mid.fx index mid.st
    let i ← index + 1#usize
    ok (ControlFlow.cont ({ mid with p := p, fx := facts, st := stats }, i))) = _
  simp only [preState, specEval, postEval, postState, advance, bind_tc_eq, bind_ok]

theorem scalarLoopNext {before after : opt.OptRun} {round : U32} {index next : Usize}
    (step : opt.scalar_round_loop.body round before index = ok (.cont (after, next))) :
    opt.scalar_round_loop before round index = opt.scalar_round_loop after round next := by
  unfold opt.scalar_round_loop
  conv_lhs => rw [loop.eq_1]
  change Aeneas.Std.bind (opt.scalar_round_loop.body round before index) _ = _
  rw [step, bind_ok]

theorem scalarRoundFromEnd {start last out : opt.OptRun} {round : U32} {index : Usize}
    (reach : opt.scalar_round_loop start round 0#usize = opt.scalar_round_loop last round index)
    (outside : ¬index < last.p.functions.len)
    (epilogue : opt.opt_end_round last round = ok out) :
    opt.scalar_round start round = ok out := by
  rw [opt.scalar_round, reach]
  unfold opt.scalar_round_loop
  rw [loop.eq_1]
  simp only [opt.scalar_round_loop.body, ite_eq_right outside, bind_ok]
  exact epilogue

theorem scalarNextZero : (0#usize : Usize) + 1#usize = ok 1#usize :=
  BeamcProofs.Opt.Extracted.KernelEval.k_add_usize _ _ _ rfl

theorem scalarNextOne : (1#usize : Usize) + 1#usize = ok 2#usize :=
  BeamcProofs.Opt.Extracted.KernelEval.k_add_usize _ _ _ rfl


theorem finishLoopNext {run : opt.OptRun} {index next : Usize}
    (step : opt.opt_finish_loop.body run index = ok (.cont (run, next))) :
    opt.opt_finish_loop run index = opt.opt_finish_loop run next := by
  unfold opt.opt_finish_loop
  conv_lhs => rw [loop.eq_1]
  change Aeneas.Std.bind (opt.opt_finish_loop.body run index) _ = _
  rw [step, bind_ok]

/-- Complete the extracted driver once all function cleanups and final checks have succeeded. -/
theorem finishFromEnd {run : opt.OptRun} {input : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {index : Usize}
    (reach : opt.opt_finish_loop run 0#usize = opt.opt_finish_loop run index)
    (outside : ¬index < run.p.functions.len)
    (skip : opt.skip run = ok false)
    (flags : opt.opt_finish_flags run plan = ok run)
    (valid : opt.opt_verify_final run = ok true)
    (adopted : run.fell_back = false) :
    opt.opt_finish run input plan = ok (run.p, run.st) := by
  simp only [opt.opt_finish, skip, bind_ok, Bool.false_eq_true, ite_false, reach]
  unfold opt.opt_finish_loop
  rw [loop.eq_1]
  simp only [opt.opt_finish_loop.body, ite_eq_right outside, bind_ok]
  change (do
    let finished ← opt.opt_finish_flags run plan
    let accepted ← opt.opt_verify_final finished
    opt.opt_result finished input accepted) = _
  simp only [bind_tc_eq, flags, bind_ok, valid]
  exact BeamcProofs.Opt.Extracted.Pipeline.result_valid _ _ adopted

end BeamcProofs.Opt.FullPassSound.InlineAndTco
