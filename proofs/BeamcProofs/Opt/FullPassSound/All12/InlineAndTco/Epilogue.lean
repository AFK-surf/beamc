import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

private def emptyKeep : opt.util.BitSet := ⟨alloc.vec.Vec.new _⟩

private theorem createEmptyKeep : opt.util.BitSet.new 0#usize = ok emptyKeep := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem endRoundWithoutSpecs (run : opt.OptRun) (round : U32)
    (noSpecs : run.specs.length = 0)
    (redirect : opt.dualabi.redirect_all run.p run.fx run.specs.deref = ok (run.p, run.fx)) :
    opt.opt_end_round run round = ok run := by
  have outside : ¬(0#usize : Usize) < run.specs.len := by scalar_tac
  have emptyLoop :
      opt.opt_end_round_skipping_loop run.p run.fx run.st run.origin run.specs run.no_spec
          emptyKeep (alloc.vec.Vec.new _) 0#usize =
        ok (run.p, run.fx, run.st, run.origin, run.no_spec, alloc.vec.Vec.new _) := by
    unfold opt.opt_end_round_skipping_loop
    rw [loop.eq_1]
    simp only [opt.opt_end_round_skipping_loop.body, ite_eq_right outside, bind_ok]
  have skipped : opt.opt_end_round_skipping run round emptyKeep =
      ok (alloc.vec.Vec.new _, run) := by
    simp only [opt.opt_end_round_skipping, redirect, bind_ok]
    change (if round = 0#u32 then
      Aeneas.Std.bind
        (opt.opt_end_round_skipping_loop run.p run.fx run.st run.origin run.specs run.no_spec
          emptyKeep (alloc.vec.Vec.new _) 0#usize)
        (fun (p, facts, stats, origin, noSpec, given) =>
          ok (given, { run with
            p := p
            fx := facts
            st := stats
            origin := origin
            no_spec := noSpec }))
      else ok (alloc.vec.Vec.new _, run)) = _
    rw [emptyLoop, bind_ok]
    split <;> rfl
  simp only [opt.opt_end_round, createEmptyKeep, bind_ok, skipped]
  rfl

attribute [local cbv_opaque] inlineAtomTable tcoAtomTable

theorem Inline.endFirst : opt.opt_end_round Inline.collapsed 0#u32 = ok Inline.collapsed := by
  apply endRoundWithoutSpecs _ _ rfl
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem Inline.endStable (round : U32) : opt.opt_end_round Inline.stable round = ok Inline.stable := by
  apply endRoundWithoutSpecs _ _ rfl
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem TailCall.endStable (round : U32) : opt.opt_end_round TailCall.stable round = ok TailCall.stable := by
  apply endRoundWithoutSpecs _ _ rfl
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco
