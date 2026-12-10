import BeamcProofs.Opt.FullPassSound.All12.WitnessDecode.BranchCode

namespace BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Opt.FullPassSound.WitnessDecode (singleExportChunks)
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
  BeamcProofs.Opt.FullPassSound.WitnessDecode

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

private def branchChunks : beam.RawChunks :=
  singleExportChunks 43#usize 88#usize 100#usize

private theorem branchSplit :
    beam.split_chunks branchBeamBytes = ok (.Ok branchChunks) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem branchAtoms :
    beam.parse_atoms branchBeamBytes branchChunks = ok (.Ok branchBeamModule.atoms) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem branchReadCode :
    beam.chunk_data branchBeamBytes branchChunks.code =
      ok (some (branchChunk 36 43)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem branchReadExports :
    beam.chunk_data branchBeamBytes branchChunks.expt =
      ok (some (branchChunk 100 16)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem branchExports :
    beam.parse_exports (some (branchChunk 100 16)) (alloc.vec.Vec.deref branchBeamModule.atoms) =
      ok (.Ok branchBeamModule.exports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem branchReadImports :
    beam.chunk_data branchBeamBytes branchChunks.impt =
      ok (some (branchChunk 88 4)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem branchImports :
    beam.parse_imports (some (branchChunk 88 4)) (alloc.vec.Vec.deref branchBeamModule.atoms) =
      ok (.Ok branchBeamModule.imports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem branchValid : beam.validate.validate_module branchBeamModule = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

section BranchDecode

attribute [local cbv_opaque] branchBeamBytes

open scoped BeamcProofs.Opt.FullPassSound.WitnessDecode.Validation in
/-- Decode the fixture using the checked code, table and validator equations. -/
theorem branchBeamBytes_decode :
    beam.decode_module branchBeamBytes = ok (.Ok branchBeamModule) := by
  have hasImports : core.option.Option.is_none branchChunks.impt = false := rfl
  have hasExports : core.option.Option.is_none branchChunks.expt = false := rfl
  have noLineTable : core.option.Option.is_some branchChunks.line = false := rfl
  have valid := branchValid
  simp only [beam.decode_module, beam.decode_module_raw, branchSplit, branchAtoms, branchReadCode,
    hasImports, hasExports, noLineTable, Bool.false_eq_true, ite_false, branchCode,
    branchReadExports, branchExports, branchReadImports, branchImports,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BranchDecode

end BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses
