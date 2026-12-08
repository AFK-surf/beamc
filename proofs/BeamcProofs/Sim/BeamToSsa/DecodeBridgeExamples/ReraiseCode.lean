import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.ReraiseChunks

namespace BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures

open Aeneas Aeneas.Std Result beamc_core
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
  BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
  BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures.ReadByte

set_option maxHeartbeats 3000000
set_option Elab.async false
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096
attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

private theorem reraiseParseCode32 (width : System.Platform.numBits = 32) :
    beam.parse_code (fixtureSlice reraiseBytes 84 84) false =
      ok (.Ok (reraiseModule.code, 181#u32, 8#u32, 2#u32, 0#u32)) := by
  cbv

private theorem reraiseParseCode64 (width : System.Platform.numBits = 64) :
    beam.parse_code (fixtureSlice reraiseBytes 84 84) false =
      ok (.Ok (reraiseModule.code, 181#u32, 8#u32, 2#u32, 0#u32)) := by
  cbv

theorem reraiseParseCode :
    beam.parse_code (fixtureSlice reraiseBytes 84 84) false =
      ok (.Ok (reraiseModule.code, 181#u32, 8#u32, 2#u32, 0#u32)) := by
  rcases System.Platform.numBits_eq with h | h
  · exact reraiseParseCode32 h
  · exact reraiseParseCode64 h

end BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
