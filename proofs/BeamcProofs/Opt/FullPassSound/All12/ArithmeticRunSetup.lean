import BeamcProofs.Opt.FullPassSound.All12.ArithmeticRun
import BeamcProofs.Opt.FullPassSound.All12.OptimizerFixture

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

theorem beginEval :
    opt.opt_begin_checked arithFoldBeforeProg emptyProgramWitness = ok begunRun := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem foldEval : opt.opt_fold begunRun = ok foldedRun := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem inlineEval : opt.opt_inline_tco foldedRun = ok foldedRun := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem sroaEval : opt.opt_sroa_dualabi foldedRun emptyProgramWitness = ok foldedRun := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem prepareEval : opt.opt_prepare_rounds foldedRun = ok readyRun := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private def emptyKeepSet : opt.util.BitSet := ⟨alloc.vec.Vec.new _⟩

theorem roundEpilogueEval (round : U32) : opt.opt_end_round readyRun round = ok readyRun := by
  have emptyKeep : opt.util.BitSet.new 0#usize = ok emptyKeepSet := by
    rcases System.Platform.numBits_eq with h | h <;> cbv
  have redirected :
      opt.dualabi.redirect_all readyRun.p readyRun.fx readyRun.specs.deref =
        ok (readyRun.p, readyRun.fx) := by
    rcases System.Platform.numBits_eq with h | h <;> cbv
  have noSpecs :
      opt.opt_end_round_skipping_loop readyRun.p readyRun.fx readyRun.st readyRun.origin
          readyRun.specs readyRun.no_spec emptyKeepSet (alloc.vec.Vec.new _) 0#usize =
        ok (readyRun.p, readyRun.fx, readyRun.st, readyRun.origin, readyRun.no_spec,
          alloc.vec.Vec.new _) := by
    rcases System.Platform.numBits_eq with h | h <;> cbv
  have got : opt.opt_end_round_skipping readyRun round emptyKeepSet =
      ok (alloc.vec.Vec.new _, readyRun) := by
    simp only [opt.opt_end_round_skipping, redirected, bind_ok]
    change (if round = 0#u32 then
      Aeneas.Std.bind
        (opt.opt_end_round_skipping_loop readyRun.p readyRun.fx readyRun.st readyRun.origin
          readyRun.specs readyRun.no_spec emptyKeepSet (alloc.vec.Vec.new _) 0#usize)
        (fun (p, facts, stats, origin, noSpec, given) =>
          ok (given, { readyRun with
            p := p
            fx := facts
            st := stats
            origin := origin
            no_spec := noSpec }))
      else ok (alloc.vec.Vec.new _, readyRun)) = _
    rw [noSpecs, bind_ok]
    split <;> rfl
  simp only [opt.opt_end_round, emptyKeep, bind_ok, got]
  rfl

end ArithmeticRun

end BeamcProofs.Opt.FullPassSound.RealOptimizeProgram
