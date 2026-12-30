import BeamcProofs.Opt.FullPassSound.All12.WitnessDecode.YieldFixtures

namespace BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Opt.FullPassSound.WitnessDecode (singleExportChunks)
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
  BeamcProofs.Opt.FullPassSound.WitnessDecode

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

private def identityChunks : beam.RawChunks :=
  singleExportChunks 30#usize 76#usize 88#usize

private def identityChunk (offset length : Nat) : Slice U8 :=
  Slice.from ((identityBeamBytes.val.drop offset).take length) (by scalar_tac)

private theorem identitySplit :
    beam.split_chunks identityBeamBytes = ok (.Ok identityChunks) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem identityAtoms :
    beam.parse_atoms identityBeamBytes identityChunks = ok (.Ok concreteIdentityBeamModule.atoms) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem identityReadCode :
    beam.chunk_data identityBeamBytes identityChunks.code =
      ok (some (identityChunk 36 30)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem identityCode :
    beam.parse_code (identityChunk 36 30) false =
      ok (.Ok (concreteIdentityBeamModule.code, concreteIdentityBeamModule.max_opcode,
        concreteIdentityBeamModule.label_count, concreteIdentityBeamModule.function_count, concreteIdentityBeamModule.code_format)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem identityReadExports :
    beam.chunk_data identityBeamBytes identityChunks.expt =
      ok (some (identityChunk 88 16)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem identityExports :
    beam.parse_exports (some (identityChunk 88 16)) (alloc.vec.Vec.deref concreteIdentityBeamModule.atoms) =
      ok (.Ok concreteIdentityBeamModule.exports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem identityReadImports :
    beam.chunk_data identityBeamBytes identityChunks.impt =
      ok (some (identityChunk 76 4)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem identityImports :
    beam.parse_imports (some (identityChunk 76 4)) (alloc.vec.Vec.deref concreteIdentityBeamModule.atoms) =
      ok (.Ok concreteIdentityBeamModule.imports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem identityValid : beam.validate.validate_module concreteIdentityBeamModule = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

section IdentityDecode

attribute [local cbv_opaque] identityBeamBytes

open scoped BeamcProofs.Opt.FullPassSound.WitnessDecode.Validation in
/-- Decode the fixture using the checked code, table and validator equations. -/
theorem identityBeamBytes_decode :
    beam.decode_module identityBeamBytes = ok (.Ok concreteIdentityBeamModule) := by
  have hasImports : core.option.Option.is_none identityChunks.impt = false := rfl
  have hasExports : core.option.Option.is_none identityChunks.expt = false := rfl
  have noLineTable : core.option.Option.is_some identityChunks.line = false := rfl
  have valid := identityValid
  simp only [beam.decode_module, beam.decode_module_raw, identitySplit, identityAtoms, identityReadCode,
    hasImports, hasExports, noLineTable, Bool.false_eq_true, ite_false, identityCode,
    identityReadExports, identityExports, identityReadImports, identityImports,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rcases System.Platform.numBits_eq with h | h <;> cbv

end IdentityDecode

end BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
