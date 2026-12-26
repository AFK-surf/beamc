import BeamcProofs.Top.Rt.Run

/-!
# The lift hop's witness: `f/1`, the effects

Each equation is one stage of the extracted lifter, evaluated on each host word width.
-/

namespace BeamcProofs.Top.Rt.F0

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture (vec)
open BeamcProofs.Top.Rt BeamcProofs.Top.Rt.Data BeamcProofs.Top.Rt.States BeamcProofs.Top.Rt.Run
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

/-- The effects of the first `k` instructions. -/
def effs (k : Nat) : alloc.vec.Vec ssa.lift.Eff :=
  vec (f0.effects.effs.val.take k) (by have := f0.effects.effs.property; rw [List.length_take]; omega)

private theorem f0_part632 (bits : System.Platform.numBits = 32) :
    runPrefix (effectsBody f0.layout) 6 (effs 0, 0#usize) = ok (.cont (effs 6, 6#usize)) := by
  check_fixture_stage

private theorem f0_part664 (bits : System.Platform.numBits = 64) :
    runPrefix (effectsBody f0.layout) 6 (effs 0, 0#usize) = ok (.cont (effs 6, 6#usize)) := by
  check_fixture_stage

theorem f0_part6 :
    runPrefix (effectsBody f0.layout) 6 (effs 0, 0#usize) = ok (.cont (effs 6, 6#usize)) :=
  System.Platform.numBits_eq.elim f0_part632 f0_part664

private theorem f0_part1232 (bits : System.Platform.numBits = 32) :
    runPrefix (effectsBody f0.layout) 6 (effs 6, 6#usize) = ok (.cont (effs 12, 12#usize)) := by
  check_fixture_stage

private theorem f0_part1264 (bits : System.Platform.numBits = 64) :
    runPrefix (effectsBody f0.layout) 6 (effs 6, 6#usize) = ok (.cont (effs 12, 12#usize)) := by
  check_fixture_stage

theorem f0_part12 :
    runPrefix (effectsBody f0.layout) 6 (effs 6, 6#usize) = ok (.cont (effs 12, 12#usize)) :=
  System.Platform.numBits_eq.elim f0_part1232 f0_part1264

private theorem f0_part1832 (bits : System.Platform.numBits = 32) :
    runPrefix (effectsBody f0.layout) 6 (effs 12, 12#usize) = ok (.cont (effs 18, 18#usize)) := by
  check_fixture_stage

private theorem f0_part1864 (bits : System.Platform.numBits = 64) :
    runPrefix (effectsBody f0.layout) 6 (effs 12, 12#usize) = ok (.cont (effs 18, 18#usize)) := by
  check_fixture_stage

theorem f0_part18 :
    runPrefix (effectsBody f0.layout) 6 (effs 12, 12#usize) = ok (.cont (effs 18, 18#usize)) :=
  System.Platform.numBits_eq.elim f0_part1832 f0_part1864

private theorem f0_rest32 (bits : System.Platform.numBits = 32) :
    loop (effectsBody f0.layout) (effs 18, 18#usize) = ok (.Ok (), f0.effects.effs) := by
  check_fixture_stage

private theorem f0_rest64 (bits : System.Platform.numBits = 64) :
    loop (effectsBody f0.layout) (effs 18, 18#usize) = ok (.Ok (), f0.effects.effs) := by
  check_fixture_stage

theorem f0_rest :
    loop (effectsBody f0.layout) (effs 18, 18#usize) = ok (.Ok (), f0.effects.effs) :=
  System.Platform.numBits_eq.elim f0_rest32 f0_rest64

theorem f0_effects : FnLift.compute_effects f0.layout input = ok (.Ok (), f0.effects) := by
  have none_yet : f0.layout.effs = effs 0 := by with_unfolding_all rfl
  refine effects_of_loop (effs := f0.effects.effs) ?_
  change loop (effectsBody f0.layout) (f0.layout.effs, 0#usize) = _
  rw [none_yet, loop_after_prefix 6 f0_part6, loop_after_prefix 6 f0_part12, loop_after_prefix 6 f0_part18, f0_rest]

end BeamcProofs.Top.Rt.F0
