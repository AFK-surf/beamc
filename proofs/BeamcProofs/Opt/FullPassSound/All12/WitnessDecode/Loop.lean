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

private def loopChunks : beam.RawChunks :=
  singleExportChunks 31#usize 76#usize 88#usize

private def loopChunk (offset length : Nat) : Slice U8 :=
  Slice.from ((loopBeamBytes.val.drop offset).take length) (by scalar_tac)

private theorem loopSplit :
    beam.split_chunks loopBeamBytes = ok (.Ok loopChunks) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem loopAtoms :
    beam.parse_atoms loopBeamBytes loopChunks = ok (.Ok loopBeamModule.atoms) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem loopReadCode :
    beam.chunk_data loopBeamBytes loopChunks.code =
      ok (some (loopChunk 36 31)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem loopCode :
    beam.parse_code (loopChunk 36 31) false =
      ok (.Ok (loopBeamModule.code, loopBeamModule.max_opcode,
        loopBeamModule.label_count, loopBeamModule.function_count, loopBeamModule.code_format)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem loopReadExports :
    beam.chunk_data loopBeamBytes loopChunks.expt =
      ok (some (loopChunk 88 16)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem loopExports :
    beam.parse_exports (some (loopChunk 88 16)) (alloc.vec.Vec.deref loopBeamModule.atoms) =
      ok (.Ok loopBeamModule.exports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem loopReadImports :
    beam.chunk_data loopBeamBytes loopChunks.impt =
      ok (some (loopChunk 76 4)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem loopImports :
    beam.parse_imports (some (loopChunk 76 4)) (alloc.vec.Vec.deref loopBeamModule.atoms) =
      ok (.Ok loopBeamModule.imports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem loopValid : beam.validate.validate_module loopBeamModule = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

section LoopDecode

attribute [local cbv_opaque] loopBeamBytes

open scoped BeamcProofs.Opt.FullPassSound.WitnessDecode.Validation in
/-- Decode the fixture using the checked code, table and validator equations. -/
theorem loopBeamBytes_decode :
    beam.decode_module loopBeamBytes = ok (.Ok loopBeamModule) := by
  have hasImports : core.option.Option.is_none loopChunks.impt = false := rfl
  have hasExports : core.option.Option.is_none loopChunks.expt = false := rfl
  have noLineTable : core.option.Option.is_some loopChunks.line = false := rfl
  have valid := loopValid
  simp only [beam.decode_module, beam.decode_module_raw, loopSplit, loopAtoms, loopReadCode,
    hasImports, hasExports, noLineTable, Bool.false_eq_true, ite_false, loopCode,
    loopReadExports, loopExports, loopReadImports, loopImports,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rcases System.Platform.numBits_eq with h | h <;> cbv

end LoopDecode

end BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
