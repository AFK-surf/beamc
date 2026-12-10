import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.LocalCallsCode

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

private theorem validModule32 (width : System.Platform.numBits = 32) :
    beam.validate.validate_module localCallsModule = ok (.Ok ()) := by
  cbv

private theorem validModule64 (width : System.Platform.numBits = 64) :
    beam.validate.validate_module localCallsModule = ok (.Ok ()) := by
  cbv

private theorem validModule :
    beam.validate.validate_module localCallsModule = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h
  · exact validModule32 h
  · exact validModule64 h

open scoped BeamcProofs.Opt.FullPassSound.WitnessDecode.Validation in
theorem localCallsDecode :
    beam.decode_module localCallsBytes = ok (.Ok localCallsModule) := by
  have hasImports : core.option.Option.is_none localCallsChunks.impt = false := rfl
  have hasExports : core.option.Option.is_none localCallsChunks.expt = false := rfl
  have noLineTable : core.option.Option.is_some localCallsChunks.line = false := rfl
  have valid := validModule
  simp only [beam.decode_module, beam.decode_module_raw, localCallsSplitChunks, localCallsParseAtoms, localCallsReadCode, localCallsParseCode,
    hasImports, hasExports, noLineTable, Bool.false_eq_true, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
