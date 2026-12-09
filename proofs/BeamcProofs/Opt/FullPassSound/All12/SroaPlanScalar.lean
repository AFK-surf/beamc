import BeamcProofs.Opt.FullPassSound.All12.SroaPlanReplay

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample
open scoped BeamcProofs.Opt.FullPassSound.SroaPlanExample
open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted

theorem spec_scan_wrapper : opt.spec.spec_loops output 0#usize prepared.fx prepared.no_spec = ok (alloc.vec.Vec.new Usize, output, prepared.fx) := by
  replay_sroa_example

theorem spec_scan_worker : opt.spec.spec_loops output 1#usize prepared.fx prepared.no_spec = ok (alloc.vec.Vec.new Usize, output, prepared.fx) := by
  replay_sroa_example

theorem spec_wrapper : opt.scalar_spec prepared 0#usize = ok prepared := by
  replay_sroa_example

theorem spec_worker : opt.scalar_spec prepared 1#usize = ok prepared := by
  replay_sroa_example

theorem end_first : opt.opt_end_round prepared 0#u32 = ok prepared := by
  replay_sroa_example


theorem end_round_stable (round : U32) : opt.opt_end_round prepared round = ok prepared := by
  by_cases zero : round = 0#u32
  · subst round
    exact end_first
  · have redirect : opt.dualabi.redirect_all prepared.p prepared.fx prepared.specs.deref =
        ok (prepared.p, prepared.fx) := by
      replay_sroa_example
    have empty : opt.util.BitSet.new 0#usize = ok (bitSet []) := by
      replay_sroa_example
    simp only [opt.opt_end_round, opt.opt_end_round_skipping, empty, redirect, bind_ok,
      ite_eq_right zero]
    change Std.bind (ok (alloc.vec.Vec.new Usize, prepared)) (fun (_, run) => ok run) = ok prepared
    rw [bind_ok]

end BeamcProofs.Opt.FullPassSound.SroaPlanExample
