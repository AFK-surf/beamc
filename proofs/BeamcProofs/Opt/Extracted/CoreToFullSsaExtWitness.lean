import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcProofs.Sim.BeamToSsa.LiftExceptionClassesFixture
import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveFixture

/-!
# `programExt` on production lift output

R10 witness: the full-form translation is defined on programs the production
lifter really emits. Each `compiledProgram` below is the output of
`lift_program` on a BEAM module: `ExceptionClasses.production_exception_classes`
and `MarkerReceive.compiles` state `lift_program beamProgram = ok (.Ok compiledProgram)`. The first has a try
with a class filter (landing, raw raise, rethrow); the second a selective
receive with a marker, a bounded wait and its timeout. The reference
translation `program` rejects both.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsaExtWitness

open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def external : Exports := fun _ _ _ => .undefined

theorem exceptionClasses_programExt :
    (programExt ExceptionClasses.compiledProgram external).isSome = true := by
  with_unfolding_all rfl

theorem exceptionClasses_program :
    (program ExceptionClasses.compiledProgram external).isSome = false := by
  with_unfolding_all rfl

theorem markerReceive_programExt :
    (programExt MarkerReceive.compiledProgram external).isSome = true := by
  with_unfolding_all rfl

theorem markerReceive_program :
    (program MarkerReceive.compiledProgram external).isSome = false := by
  with_unfolding_all rfl

end BeamcProofs.Opt.Extracted.CoreToFullSsaExtWitness
