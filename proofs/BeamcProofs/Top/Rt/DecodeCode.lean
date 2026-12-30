import BeamcProofs.Top.Rt.DecodeChunks

/-!
# The lift hop's witness: the code chunk of `rt.beam`
-/

namespace BeamcProofs.Top.Rt.Decode

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Top.Rt.Data (raw decoded)
open BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures (fixtureSlice)
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
  BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
  BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures.ReadByte

set_option maxHeartbeats 3000000
set_option Elab.async false
set_option cbv.maxSteps 2400000
set_option maxRecDepth 8192
set_option pp.maxSteps 500
attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

private theorem code32 (bits : System.Platform.numBits = 32) :
    beam.parse_code (fixtureSlice raw 80 125) true =
      ok (.Ok (decoded.code, decoded.max_opcode, decoded.label_count, decoded.function_count,
        decoded.code_format)) := by
  cbv

private theorem code64 (bits : System.Platform.numBits = 64) :
    beam.parse_code (fixtureSlice raw 80 125) true =
      ok (.Ok (decoded.code, decoded.max_opcode, decoded.label_count, decoded.function_count,
        decoded.code_format)) := by
  cbv

theorem parseCode :
    beam.parse_code (fixtureSlice raw 80 125) true =
      ok (.Ok (decoded.code, decoded.max_opcode, decoded.label_count, decoded.function_count,
        decoded.code_format)) :=
  System.Platform.numBits_eq.elim code32 code64

end BeamcProofs.Top.Rt.Decode
