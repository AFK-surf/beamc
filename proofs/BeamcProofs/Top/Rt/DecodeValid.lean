import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.FixtureDecode
import BeamcProofs.Top.Rt.Data

/-!
# The lift hop's witness: `rt.beam` passes the validator
-/

namespace BeamcProofs.Top.Rt.Decode

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Top.Rt.Data (decoded)
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
  BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures

set_option maxHeartbeats 3000000
set_option Elab.async false
set_option cbv.maxSteps 2400000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

private theorem valid32 (bits : System.Platform.numBits = 32) :
    beam.validate.validate_module decoded = ok (.Ok ()) := by cbv

private theorem valid64 (bits : System.Platform.numBits = 64) :
    beam.validate.validate_module decoded = ok (.Ok ()) := by cbv

theorem valid : beam.validate.validate_module decoded = ok (.Ok ()) :=
  System.Platform.numBits_eq.elim valid32 valid64

end BeamcProofs.Top.Rt.Decode
