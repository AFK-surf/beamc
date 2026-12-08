import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture

/-! The handler analysis at the Branch example's select, by evaluation.

`LiftOptimizedBranchLanding.pendingLabel` derives the select destinations'
entry stacks through `LiftHandlerEntry.edge_label_analysed`. Its analysis
premises are evaluated here, apart from the landing proof, so the landing
module does not pay for the evaluation. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift)
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Branch

open scoped LiftOptimizedEcho.Fixture.Evaluation in
/-- The handler analysis, run on the select cursor's tables with an empty
entry table, records the cursor's entry table. -/
theorem selectAnalysis (plan : ssa.program.LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.handler_analysis { Site.branch.frameState plan mc with entry_state := alloc.vec.Vec.new _ }
      ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc,
        alloc.vec.Vec.deref plan.literals⟩ =
      ok (.Ok (), Site.branch.frameState plan mc) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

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
