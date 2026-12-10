import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcProofs.Sim.BeamToSsa.LiftCatchArityFixture
import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveFixture

/-!
# `programExt` on production lift output

R10 witness: the full-form translation is defined on programs the production
lifter really emits. Each `compiledProgram` below is the output of
`lift_program` on a BEAM module (`CatchArity.production_catch_tuple_arity` and `MarkerReceive.compiles`
state `lift_program beamProgram = ok (.Ok compiledProgram)`). The first has a catch
(a landing row and a raise); the second a selective receive with a marker, a
bounded wait and its timeout. The reference
translation `program` rejects both.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsaExtWitness

open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def external : Exports := fun _ _ _ => .undefined

theorem catchArity_programExt :
    (programExt CatchArity.compiledProgram external).isSome = true := by
  with_unfolding_all rfl

theorem catchArity_program :
    (program CatchArity.compiledProgram external).isSome = false := by
  with_unfolding_all rfl

theorem markerReceive_programExt :
    (programExt MarkerReceive.compiledProgram external).isSome = true := by
  with_unfolding_all rfl

theorem markerReceive_program :
    (program MarkerReceive.compiledProgram external).isSome = false := by
  with_unfolding_all rfl

end BeamcProofs.Opt.Extracted.CoreToFullSsaExtWitness
