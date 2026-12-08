import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSeed
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSortRuns

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def seeds : ssa.atoms.AtomCollector := ⟨vec (appearances.val.take 32) (by
  change 32 ≤ Usize.max
  scalar_tac)⟩

private def extraAppearances : Array U32 7#usize :=
  Array.make 7#usize [25#u32, 26#u32, 27#u32, 28#u32, 29#u32, 30#u32, 31#u32]

theorem seeded : seed_atom_names ⟨alloc.vec.Vec.new String⟩ = ok (extraAppearances, seeds) := by
  rcases System.Platform.numBits_eq with bits | bits
  · have equation := (LiftFixtureAtoms.seeded32 bits).2
    simp only [ssa.atoms.AtomCollector.new, bind_ok] at equation
    exact equation
  · have equation := (LiftFixtureAtoms.seeded64 bits).2
    simp only [ssa.atoms.AtomCollector.new, bind_ok] at equation
    exact equation

theorem collected : collect_input_modules beamProgram seeds =
    ok (.Ok (vec [32#u32], vec [vec []]), ⟨appearances⟩) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem extra_ready : lift_prepare_with_on_load_loop0 extraAppearances plan.ctx.atoms
    (Array.repeat 7#usize 0#u32) 0#usize = ok (plan.ctx.atoms, plan.ctx.extra) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
