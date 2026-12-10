import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.RecvCode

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

private theorem splitChunks :
    beam.split_chunks recvBytes = ok (.Ok recvChunks) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem parseAtoms :
    beam.parse_atoms recvBytes recvChunks = ok (.Ok recvModule.atoms) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem validModule :
    beam.validate.validate_module recvModule = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

open scoped BeamcProofs.Opt.FullPassSound.WitnessDecode.Validation in
theorem recvDecode :
    beam.decode_module recvBytes = ok (.Ok recvModule) := by
  have hasImports : core.option.Option.is_none recvChunks.impt = false := rfl
  have hasExports : core.option.Option.is_none recvChunks.expt = false := rfl
  have noLineTable : core.option.Option.is_some recvChunks.line = false := rfl
  have valid := validModule
  simp only [beam.decode_module, beam.decode_module_raw, splitChunks, parseAtoms, recvReadCode, recvParseCode,
    hasImports, hasExports, noLineTable, Bool.false_eq_true, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
