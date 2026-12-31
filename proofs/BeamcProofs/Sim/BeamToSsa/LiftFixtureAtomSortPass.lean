import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift

/-- Evaluate one merge-sort pass of the extracted collector. Keeping each pass
as an equality lets the following pass start from the computed result. -/
macro "fixture_atom_sort_pass " names:term:arg count:term:arg state:term:arg : term =>
  `((⟨_, by conv_lhs => cbv⟩ :
    Σ' next, ssa.atoms.sort_by_name_loop0.body $names $count
      ($state).1 ($state).2.1 ($state).2.2 = ok (ControlFlow.cont next)))

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
