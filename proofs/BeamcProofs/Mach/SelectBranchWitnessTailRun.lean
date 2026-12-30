import BeamcProofs.Mach.SelectFixtureEval
import BeamcProofs.Mach.SelectBranchWitnessCode

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 2500000

private theorem tailsClean :
    mach.peephole.merge_tails clean.deref tables 6#u32 .LinuxX86_64 =
      ok ((clean, false), 6#u32) := by
  selector_eval

theorem tailsDone :
    mach.peephole.merge_tail_fixpoint clean tables 6#u32 .LinuxX86_64 =
      ok ((clean, 6#u32), tables) := by
  let body := fun (state : alloc.vec.Vec mach.MachOp × Slice mach.JumpTable × U32 × I32) =>
    mach.peephole.merge_tail_fixpoint_loop.body Target.LinuxX86_64
      state.1 state.2.1 state.2.2.1 state.2.2.2
  have round : body (clean, tables, 6#u32, 0#i32) = ok (done (clean, tables, 6#u32)) := by
    change mach.peephole.merge_tail_fixpoint_loop.body .LinuxX86_64 clean tables 6#u32 0#i32 = _
    have bound : (0#i32 : I32) < 6#i32 := by scalar_tac
    rw [mach.peephole.merge_tail_fixpoint_loop.body, ite_eq_left bound]
    have merged : mach.peephole.merge_tail_round clean tables 6#u32 .LinuxX86_64 =
        ok ((clean, 6#u32, false), tables) := by
      unfold mach.peephole.merge_tail_round
      change Std.bind (mach.peephole.merge_tails clean.deref tables 6#u32 .LinuxX86_64) _ = _
      rw [tailsClean, bind_ok]
      rfl
    rw [merged, bind_ok]
    rfl
  change Std.bind (loop body (clean, tables, 6#u32, 0#i32)) _ = _
  rw [loop.eq_1, round, bind_ok, bind_ok]
  rfl

end BeamcProofs.Mach.SelectRefinement.BranchWitness
