import BeamcProofs.Sim.BeamToSsa.LiftEchoCompile
import BeamcProofs.Sim.BeamToSsa.LiftEchoFixtureEmission
import BeamcProofs.Sim.BeamToSsa.LiftBranchFixture
import BeamcProofs.Sim.BeamToSsa.LiftBranchCompile
import BeamcProofs.Sim.BeamToSsa.LiftBranchOptimize
import BeamcProofs.Sim.BeamToSsa.LiftTailCallCompile
import BeamcProofs.Sim.BeamToSsa.LiftTailCallReturnFixture
import BeamcProofs.Sim.BeamToSsa.LiftTailCursorFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Branch

open Aeneas.Std
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

theorem append_emission {l : LiftInput} {b : Usize} {first mid last : FnLift × Usize}
    (prefixRun : LiftCfgSim.EmissionSteps l b first mid) (suffix : LiftCfgSim.EmissionSteps l b mid last) :
    LiftCfgSim.EmissionSteps l b first last :=
  prefixRun.append suffix

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Branch
