import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.ReraiseCode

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
    beam.validate.validate_module reraiseModule = ok (.Ok ()) := by
  cbv

private theorem validModule64 (width : System.Platform.numBits = 64) :
    beam.validate.validate_module reraiseModule = ok (.Ok ()) := by
  cbv

private theorem validModule :
    beam.validate.validate_module reraiseModule = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h
  · exact validModule32 h
  · exact validModule64 h

open scoped BeamcProofs.Opt.FullPassSound.WitnessDecode.Validation in
private theorem reraiseDecode32 (width : System.Platform.numBits = 32) :
    beam.decode_module reraiseBytes = ok (.Ok reraiseModule) := by
  have hasImports : core.option.Option.is_none reraiseChunks.impt = false := rfl
  have hasExports : core.option.Option.is_none reraiseChunks.expt = false := rfl
  have noLineTable : core.option.Option.is_some reraiseChunks.line = false := rfl
  have valid := validModule
  simp only [beam.decode_module, beam.decode_module_raw, reraiseSplitChunks, reraiseParseAtoms, reraiseReadCode, reraiseParseCode,
    hasImports, hasExports, noLineTable, Bool.false_eq_true, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cbv

open scoped BeamcProofs.Opt.FullPassSound.WitnessDecode.Validation in
private theorem reraiseDecode64 (width : System.Platform.numBits = 64) :
    beam.decode_module reraiseBytes = ok (.Ok reraiseModule) := by
  have hasImports : core.option.Option.is_none reraiseChunks.impt = false := rfl
  have hasExports : core.option.Option.is_none reraiseChunks.expt = false := rfl
  have noLineTable : core.option.Option.is_some reraiseChunks.line = false := rfl
  have valid := validModule
  simp only [beam.decode_module, beam.decode_module_raw, reraiseSplitChunks, reraiseParseAtoms, reraiseReadCode, reraiseParseCode,
    hasImports, hasExports, noLineTable, Bool.false_eq_true, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cbv

theorem reraiseDecode :
    beam.decode_module reraiseBytes = ok (.Ok reraiseModule) := by
  rcases System.Platform.numBits_eq with h | h
  · exact reraiseDecode32 h
  · exact reraiseDecode64 h

end BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
