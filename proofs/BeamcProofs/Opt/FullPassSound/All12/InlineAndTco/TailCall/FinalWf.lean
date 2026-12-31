import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] tcoAtomTable

theorem wellFormedFinal : opt.wf.check_program stable.p = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem unrollScanStable :
    (do
      let graph ← opt.cfg.build tcoAfterFn
      let loops ← opt.cfg.natural_loops tcoAfterFn graph
      let defs ← opt.cfg.def_sites tcoAfterFn
      opt.spec.unroll_counted_loop0 tcoAfterFn loops defs (alloc.vec.Vec.new _) 0#usize) =
        ok (alloc.vec.Vec.new _) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
