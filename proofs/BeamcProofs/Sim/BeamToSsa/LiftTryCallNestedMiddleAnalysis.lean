import BeamcProofs.Sim.BeamToSsa.LiftFixtureCompilation
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt beamc_core
open BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace MiddleAnalysis

def leafInfo : ssa.program.FuncInfo := infos.val[1]

def leafInput : LiftInput :=
  ⟨atomVector.deref, extraAtoms, beamModule, moduleContext, plan.literals.deref⟩

noncomputable def analysis32 (bits : System.Platform.numBits = 32) :
    Σ' ready, LiftFunction.Prepared leafInput leafInfo ready :=
  ⟨_, by check_fixture_analysis⟩

noncomputable def analysis64 (bits : System.Platform.numBits = 64) :
    Σ' ready, LiftFunction.Prepared leafInput leafInfo ready :=
  ⟨_, by check_fixture_analysis⟩

end MiddleAnalysis

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
