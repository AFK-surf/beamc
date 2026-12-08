import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopPrepare

/-! The loop example's function passes the production SSA verifier, and the
comparison pass leaves its program unchanged. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Loop

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open scoped Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem verify : ssa.verify.verify_function function = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv)

/-- The comparison pass examines the loop. There are no comparisons to
rewrite. -/
theorem canon (atoms : alloc.vec.Vec String) :
    opt.fold.canon_cmps (core atoms) 0#usize seedFacts = ok (0#u32, core atoms, seedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Loop
