import BeamcProofs.Sim.BeamToSsa.LiftFixtureFacts
import BeamcProofs.Sim.BeamToSsa.LiftTailCallDriver
import BeamcProofs.Sim.BeamToSsa.LiftTailCallPrepare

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

namespace TailCall

def Compiles : Prop :=
  ∃ prep : Prepared,
    lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])) ∧
    lift_planned prep.plan 1#usize = ok (.Ok (callee, vec [])) ∧
    lift_finish prep.plan functions pools = ok (.Ok (core prep.plan.ctx.atoms.names))

theorem compiles32 (bits : System.Platform.numBits = 32) : Compiles := by
  let table := LiftFixtureAtoms.TailCallAtoms32.table bits
  have names : table.names = namesVec := by with_unfolding_all rfl
  have fin := finishFromAtoms table names
  rw [← names] at fin
  exact ⟨prepared32 bits, plannedCaller table, plannedCallee table, fin⟩

theorem compiles64 (bits : System.Platform.numBits = 64) : Compiles := by
  let table := LiftFixtureAtoms.TailCallAtoms64.table bits
  have names : table.names = namesVec := by with_unfolding_all rfl
  have fin := finishFromAtoms table names
  rw [← names] at fin
  exact ⟨prepared64 bits, plannedCaller table, plannedCallee table, fin⟩

theorem compiles : Compiles :=
  System.Platform.numBits_eq.elim compiles32 compiles64

def mergedCallee : ssa.SsaFunction := { echoMergedFn with id := 1#u32, fun_atom := 33#u32 }

def compactedCallee : ssa.SsaFunction :=
  { mergedCallee with blocks := vec [mergedCallee.blocks.val[0]] }

theorem merge_callee : opt.rewrite.merge_blocks callee = ok (1#u32, mergedCallee) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem compact_callee : opt.rewrite.remove_unreachable mergedCallee = ok compactedCallee := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end TailCall

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
