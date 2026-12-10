import BeamcProofs.Opt.FullPassSound.All12.SroaPlanReplay
import BeamcProofs.Opt.FullPassSound.All12.SroaPlanVerifyOutput

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample

open scoped BeamcProofs.Opt.FullPassSound.SroaPlanExample
open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted

theorem cleanup_wrapper : opt.rewrite.cleanup_then_schedule wrapper = ok wrapper := by
  replay_sroa_example

theorem forward_wrapper : opt.rewrite.forward_single_pred_params wrapper = ok (0#u32, wrapper) := by
  replay_sroa_example

theorem unroll_scan_wrapper : (do
    let graph ← opt.cfg.build wrapper
    let loops ← opt.cfg.natural_loops wrapper graph
    let defs ← opt.cfg.def_sites wrapper
    opt.spec.unroll_counted_loop0 wrapper loops defs (alloc.vec.Vec.new _) 0#usize) =
      ok (alloc.vec.Vec.new _) := by
  replay_sroa_example

theorem cleanup_worker : opt.rewrite.cleanup_then_schedule worker = ok worker := by
  replay_sroa_example

theorem forward_worker : opt.rewrite.forward_single_pred_params worker = ok (0#u32, worker) := by
  replay_sroa_example

theorem unroll_scan_worker : (do
    let graph ← opt.cfg.build worker
    let loops ← opt.cfg.natural_loops worker graph
    let defs ← opt.cfg.def_sites worker
    opt.spec.unroll_counted_loop0 worker loops defs (alloc.vec.Vec.new _) 0#usize) =
      ok (alloc.vec.Vec.new _) := by
  replay_sroa_example

theorem finish_run : opt.opt_finish prepared input plan = ok (output, effects) := by
  have cleanWrapper := cleanup_wrapper
  have cleanWorker := cleanup_worker
  have forwardWrapper := forward_wrapper
  have forwardWorker := forward_worker
  have wellFormed := checked_output
  have verified := verify_output
  replay_sroa_example

end BeamcProofs.Opt.FullPassSound.SroaPlanExample
