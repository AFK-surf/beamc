import BeamcProofs.Sim.BeamToSsa.LiftCfgSim

namespace BeamcProofs.Sim.BeamToSsa.LiftCfgSim

open Aeneas.Std
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

theorem EmissionSteps.append {l : LiftInput} {b : Usize} {first mid last : FnLift × Usize}
    (prefixRun : EmissionSteps l b first mid) (suffix : EmissionSteps l b mid last) :
    EmissionSteps l b first last := by
  induction suffix with
  | refl => exact prefixRun
  | next _ step dispatch width ih => exact .next ih step dispatch width

end BeamcProofs.Sim.BeamToSsa.LiftCfgSim
