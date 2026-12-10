import BeamcProofs.Opt.FullPassSound.All12.ArithmeticRunChecks
import BeamcProofs.Opt.Extracted.ValidatedSteps

namespace BeamcProofs.Opt.FullPassSound.RealOptimizeProgram

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.ProductionDriverStages
open BeamcProofs.Opt.FullPassSound.OptimizerFixture

namespace ArithmeticRun

open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

attribute [local cbv_opaque] arithAtomTable

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

private theorem verifyEval :
    opt.verify_all arithFoldAfterProg = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem rtEval :
    opt.soft_rt_preserved readyRun.input_bad arithFoldAfterProg readyRun.origin.deref = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem cleanupCoreEval : opt.rewrite.cleanup arithFoldAfterFn = ok arithFoldAfterFn := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem scheduleEval :
    opt.rewrite.schedule_coalesce_adjacent_arith arithFoldAfterFn = ok (0#u32, arithFoldAfterFn) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem forwardOffEval : opt.rewrite.forward_single_pred_params arithFoldAfterFn
    BeamcProofs.Opt.Extracted.ValidatedSteps.offStats =
      ok (0#u32, arithFoldAfterFn, BeamcProofs.Opt.Extracted.ValidatedSteps.offStats) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem finishOneEval {st : opt.OptStats} (off : st.opt_verify_on = false) :
    opt.finish_one arithFoldAfterFn st = ok (arithFoldAfterFn, st) := by
  have cleaned := BeamcProofs.Opt.Extracted.ValidatedSteps.cleanup_then_schedule_off off
    cleanupCoreEval scheduleEval
  unfold opt.finish_one
  refine (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨_, cleaned, ?_⟩
  refine (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr
    ⟨_, BeamcProofs.Opt.Extracted.ValidatedSteps.forward_transfer rfl off forwardOffEval, ?_⟩
  exact cleaned

private theorem flagsEval : opt.opt_finish_flags readyRun emptyProgramWitness = ok readyRun := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem finishEval :
    opt.opt_finish readyRun arithFoldBeforeProg emptyProgramWitness =
      ok (arithFoldAfterProg, initialStats) := by
  have one : readyRun.p.functions.length = 1 := rfl
  have inside : (0#usize : Usize) < readyRun.p.functions.len := by scalar_tac
  have outside : ¬(1#usize : Usize) < readyRun.p.functions.len := by scalar_tac
  have advance : (0#usize : Usize) + 1#usize = ok 1#usize :=
    BeamcProofs.Opt.Extracted.KernelEval.k_add_usize _ _ _ rfl
  have valid : opt.opt_verify_final readyRun = ok true :=
    (BeamcProofs.Opt.Extracted.Pipeline.verify_final_iff _).2
      ⟨realWfCheck_accepts_arithFoldAfter, verifyEval, rtEval⟩
  have step : opt.opt_finish_loop.body readyRun 0#usize =
      ok (.cont (readyRun, 1#usize)) := by
    rw [opt.opt_finish_loop.body, ite_eq_left inside]
    simp only [readyRun, foldedRun,
      arithFoldAfterProg, mkArithCoreProg,
      BeamcProofs.Opt.Extracted.KernelEval.k_vec_idx_mut0, bind_ok]
    change Aeneas.Std.bind (opt.finish_one arithFoldAfterFn _) _ = _
    rw [finishOneEval]
    · refine (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨_, rfl, ?_⟩
      refine (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨_, advance, ?_⟩
      rfl
    · rfl
  have skip : opt.skip readyRun = ok false := rfl
  simp only [opt.opt_finish, skip, bind_ok, Bool.false_eq_true, ite_false]
  unfold opt.opt_finish_loop
  let body := fun (state : opt.OptRun × Usize) => opt.opt_finish_loop.body state.1 state.2
  have first : Aeneas.Std.loop body (readyRun, 0#usize) =
      Aeneas.Std.loop body (readyRun, 1#usize) := by
    rw [loop.eq_1]
    change Aeneas.Std.bind (opt.opt_finish_loop.body readyRun 0#usize) _ = _
    rw [step, bind_ok]
  rw [first, loop.eq_1]
  dsimp only [body]
  simp only [opt.opt_finish_loop.body, ite_eq_right outside, bind_ok]
  change (do
    let finished ← opt.opt_finish_flags readyRun emptyProgramWitness
    let accepted ← opt.opt_verify_final finished
    opt.opt_result finished arithFoldBeforeProg accepted) = _
  simp only [bind_tc_eq, flagsEval, bind_ok, valid]
  exact BeamcProofs.Opt.Extracted.Pipeline.result_valid _ _ rfl

end ArithmeticRun

end BeamcProofs.Opt.FullPassSound.RealOptimizeProgram
