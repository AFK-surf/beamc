import BeamcProofs.Sim.BeamToSsa.LiftBinaryUnpackAtoms
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSeed

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryUnpack

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program LiftFixtureAtoms
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def seedCollector : ssa.atoms.AtomCollector := ⟨vec (appearances.val.take 32) (by
  change 32 ≤ Usize.max
  scalar_tac)⟩

private def extraAppearances : Array U32 7#usize :=
  Array.make 7#usize [25#u32, 26#u32, 27#u32, 28#u32, 29#u32, 30#u32, 31#u32]

private theorem seeded : seed_atom_names ⟨alloc.vec.Vec.new String⟩ = ok (extraAppearances, seedCollector) := by
  rcases System.Platform.numBits_eq with bits | bits
  · have equation := (LiftFixtureAtoms.seeded32 bits).2
    simp only [ssa.atoms.AtomCollector.new, bind_ok] at equation
    exact equation
  · have equation := (LiftFixtureAtoms.seeded64 bits).2
    simp only [ssa.atoms.AtomCollector.new, bind_ok] at equation
    exact equation

private theorem collected : collect_input_modules beamProgram seedCollector =
    ok (.Ok (vec [32#u32], vec [vec []]), ⟨appearances⟩) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem extra_ready : lift_prepare_with_on_load_loop0 extraAppearances atomTable
    (Array.repeat 7#usize 0#u32) 0#usize = ok (atomTable, TryCall.extraAtoms) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

-- Keep the next preparation action at the head while reducing the tuple
-- patterns of the preceding successful bind.
open Lean Meta Elab Tactic in
local elab "expose_lift_bind" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, left, right) := (← goal.getType).eq? | throwError "expected an equation"
  let left ← withTransparency .all <| withCanUnfoldPred (fun _ info =>
    pure (info.name != ``Aeneas.Std.bind && info.name != ``Data.Coinductive.ITree.bind &&
      info.name != ``Aeneas.Std.Result.ok)) <| whnf left
  let goal ← goal.replaceTargetDefEq (← mkEq left right)
  replaceMainGoal [goal]

theorem prepare : lift_prepare beamProgram = ok (.Ok (planFromAtoms atomTable)) := by
  simp only [lift_prepare, lift_prepare_with_on_load, ssa.atoms.AtomCollector.new, bind_ok, seeded]
  change Std.bind (collect_input_modules beamProgram seedCollector) _ = _
  rw [collected, bind_ok]
  expose_lift_bind
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  expose_lift_bind
  rw [atoms_ready, bind_ok]
  change Std.bind (lift_prepare_with_on_load_loop0 extraAppearances atomTable
    (Array.repeat 7#usize 0#u32) 0#usize) _ = _
  rw [extra_ready, bind_ok]
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryUnpack
