import BeamcProofs.Opt.Extracted.LiftReachability
import BeamcProofs.Sim.BeamToSsa.LiftBranchRows

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

namespace Branch

theorem compact :
    ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok function.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private def discoverySeed : alloc.vec.Vec U32 :=
  vec [0#u32, ssa.verify.NONE, ssa.verify.NONE, ssa.verify.NONE, ssa.verify.NONE]

def visited : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, 1#u32, 3#u32, 2#u32]

private theorem discover :
    ssa.verify.compact_and_mark_loops_core_loop0 blocks blocks.len discoverySeed (vec [0#u32]) 0#usize false =
      ok (visited, false) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem visitedRows (i : Nat) :
    BeamcProofs.Ssa.marked visited.val i ↔ LiftReachability.Reachable blocks i := by
  have onlyFirst : ∀ j, BeamcProofs.Ssa.marked discoverySeed.val j → j = 0 := by
    intro j seen
    cases j with
    | zero => rfl
    | succ j =>
      rcases j with _ | _ | _ | _ | j
      all_goals
        exact (seen (by with_unfolding_all rfl)).elim
  have fits : blocks.val.length < ssa.verify.NONE.val := by
    rw [BeamcProofs.Ssa.none_val]
    change 5 < U32.max
    scalar_tac
  exact (LiftReachability.visit_reachable fits rfl rfl onlyFirst rfl discover).2.2 i

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
