import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.LocalCallsChunks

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

private theorem localCallsParseCode32 (width : System.Platform.numBits = 32) :
    beam.parse_code (fixtureSlice localCallsBytes 92 92) false =
      ok (.Ok (localCallsModule.code, 181#u32, 9#u32, 4#u32, 0#u32)) := by
  cbv

private theorem localCallsParseCode64 (width : System.Platform.numBits = 64) :
    beam.parse_code (fixtureSlice localCallsBytes 92 92) false =
      ok (.Ok (localCallsModule.code, 181#u32, 9#u32, 4#u32, 0#u32)) := by
  cbv

theorem localCallsParseCode :
    beam.parse_code (fixtureSlice localCallsBytes 92 92) false =
      ok (.Ok (localCallsModule.code, 181#u32, 9#u32, 4#u32, 0#u32)) := by
  rcases System.Platform.numBits_eq with h | h
  · exact localCallsParseCode32 h
  · exact localCallsParseCode64 h

end BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
