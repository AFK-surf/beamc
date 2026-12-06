import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace NonTailSum

private noncomputable def prepared32 (bits : System.Platform.numBits = 32) : Prepared := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, by with_unfolding_all rfl, rfl⟩

private noncomputable def prepared64 (bits : System.Platform.numBits = 64) : Prepared := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, by with_unfolding_all rfl, rfl⟩

def Compiles : Prop :=
  ∃ prep : Prepared,
    lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])) ∧
    lift_planned prep.plan 1#usize = ok (.Ok (callee, vec [])) ∧
    lift_finish prep.plan functions pools = ok (.Ok (core prep.plan.ctx.atoms.names))

private theorem compiles32 (bits : System.Platform.numBits = 32) : Compiles := by
  let prep := prepared32 bits
  refine ⟨prep, ?_, ?_, ?_⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem compiles64 (bits : System.Platform.numBits = 64) : Compiles := by
  let prep := prepared64 bits
  refine ⟨prep, ?_, ?_, ?_⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

theorem compiles : Compiles :=
  System.Platform.numBits_eq.elim compiles32 compiles64

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
