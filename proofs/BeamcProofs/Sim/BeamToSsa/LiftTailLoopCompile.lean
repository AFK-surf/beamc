import BeamcProofs.Sim.BeamToSsa.LiftFixtureFacts
import BeamcProofs.Sim.BeamToSsa.LiftTailLoopPlanned

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
open scoped Evaluation
open Evaluation (replicateValTypes)


set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace TailLoop

def Compiles : Prop :=
  ∃ prep : Prepared,
    lift_planned prep.plan 0#usize = ok (.Ok (fn, vec [])) ∧
    lift_finish prep.plan (vec [fn]) (vec [vec []]) = ok (.Ok (core prep.plan.ctx.atoms.names))

theorem compiles32 (bits : System.Platform.numBits = 32) : Compiles := by
  let prep := prepared32 bits
  refine ⟨prep, ?_, ?_⟩
  · exact planned32 bits
  · conv_lhs => cbv
    with_unfolding_all rfl

theorem compiles64 (bits : System.Platform.numBits = 64) : Compiles := by
  let prep := prepared64 bits
  refine ⟨prep, ?_, ?_⟩
  · exact planned64 bits
  · conv_lhs => cbv
    with_unfolding_all rfl

theorem compiles : Compiles :=
  System.Platform.numBits_eq.elim compiles32 compiles64

/-- The comparison pass examines the actual tail-recursive function.
There are no comparisons to rewrite. -/
theorem canon (atoms : alloc.vec.Vec String) :
    opt.fold.canon_cmps (core atoms) 0#usize seedFacts = ok (0#u32, core atoms, seedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end TailLoop

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
