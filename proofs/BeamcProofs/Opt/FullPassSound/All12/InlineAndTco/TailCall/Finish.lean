import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.DriverSteps
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.FinalCheck
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.PostLoop

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted.KernelEval (k_prod_cases)
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram (emptyProgramWitness)
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] tcoAtomTable

theorem forwardOffStable : opt.rewrite.forward_single_pred_params tcoAfterFn
    BeamcProofs.Opt.Extracted.ValidatedSteps.offStats =
      ok (0#u32, tcoAfterFn, BeamcProofs.Opt.Extracted.ValidatedSteps.offStats) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem rematStable : opt.rewrite.remat_consts tcoAfterFn = ok (0#u32, tcoAfterFn) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem finishOneStable {st : opt.OptStats} (off : st.opt_verify_on = false) :
    opt.finish_one tcoAfterFn st = ok (tcoAfterFn, st) := by
  unfold opt.finish_one
  refine (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨_, cleanupStable off, ?_⟩
  refine (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr
    ⟨_, BeamcProofs.Opt.Extracted.ValidatedSteps.forward_transfer rfl off forwardOffStable, ?_⟩
  exact cleanupStable off

private theorem finishStep0 : opt.opt_finish_loop.body stable 0#usize = ok (.cont (stable, 1#usize)) := by
  have within : (0#usize : Usize) < stable.p.functions.len := by
    change (0#usize : Usize) < 1#usize
    scalar_tac
  have selected : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
      stable.p.functions 0#usize = ok (tcoAfterFn, stable.p.functions.set 0#usize) := by
    have read : alloc.vec.Vec.index_usize stable.p.functions 0#usize = ok tcoAfterFn := rfl
    simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, read, bind_tc_eq, bind_ok]
  simp only [opt.opt_finish_loop.body, ite_eq_left within, selected, bind_ok, k_prod_cases,
    finishOneStable (st := stable.st) rfl, scalarNextZero]
  rfl

private theorem flagsEval : opt.opt_finish_flags stable emptyProgramWitness = ok stable := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem finishEval : opt.opt_finish stable tcoBeforeProg emptyProgramWitness =
    ok (tcoAfterProg, tcoExpectedStats) := by
  have length : stable.p.functions.length = 1 := rfl
  have outside : ¬(1#usize : Usize) < stable.p.functions.len := by scalar_tac
  exact finishFromEnd (finishLoopNext finishStep0) outside rfl flagsEval verifyFinal rfl

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
