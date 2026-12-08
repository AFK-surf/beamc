import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture

/-! The effects at the Branch example's select, by evaluation.

`LiftOptimizedBranchLanding.pendingLabel` derives the select destinations'
entry stacks through `LiftEdgeProduction.edge_label_production`. The
effects it reads at the select cursor are evaluated here, apart from the
landing proof, so the landing module does not pay for the evaluation. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift)
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Branch

open scoped LiftOptimizedEcho.Fixture.Evaluation in
/-- The source block's label instruction has the trivial effect. -/
theorem labelEffect (plan : ssa.program.LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.eff (Site.branch.frameState plan mc) 2#usize = ok echoEffect := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

open scoped LiftOptimizedEcho.Fixture.Evaluation in
/-- The select's effect names both destination labels. -/
theorem selectEffect (plan : ssa.program.LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.eff (Site.branch.frameState plan mc) Site.branch.index =
      ok { echoEffect with uses := vec [0#u32], edges := vec [4#u32, 3#u32], terminator := true } := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch
