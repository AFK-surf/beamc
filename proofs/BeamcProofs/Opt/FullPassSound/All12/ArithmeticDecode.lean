import BeamcProofs.Opt.FullPassSound.All12.ArithmeticDecodeCode

namespace BeamcProofs.Opt.FullPassSound.ProductionDriverStages

open Aeneas Aeneas.Std Result beamc_core
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

private def exportChunk : Slice U8 :=
  Slice.from ((arithConstBytes.val.drop 132).take 16) (by scalar_tac)

private def importChunk : Slice U8 :=
  Slice.from ((arithConstBytes.val.drop 108).take 16) (by scalar_tac)

private theorem readExports :
    beam.chunk_data arithConstBytes arithConstChunks.expt = ok (some exportChunk) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem readImports :
    beam.chunk_data arithConstBytes arithConstChunks.impt = ok (some importChunk) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem parseExports :
    beam.parse_exports (some exportChunk) (alloc.vec.Vec.deref arithConstBeamModule.atoms) =
      ok (.Ok arithConstBeamModule.exports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem parseImports :
    beam.parse_imports (some importChunk) (alloc.vec.Vec.deref arithConstBeamModule.atoms) =
      ok (.Ok arithConstBeamModule.imports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem readLocalEmpty :
    beam.chunk_data arithConstBytes arithConstChunks.loct = ok none := rfl

private theorem parseLocalEmpty :
    beam.parse_exports none (alloc.vec.Vec.deref arithConstBeamModule.atoms) =
      ok (.Ok arithConstBeamModule.locals) := rfl

private theorem readEmptyStrings :
    beam.chunk_data arithConstBytes arithConstChunks.strt =
      ok (some (Slice.from [] (by scalar_tac))) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

attribute [local cbv_opaque] arithConstBytes

open scoped BeamcProofs.Opt.FullPassSound.WitnessDecode.Validation in
/-- Decode the chunks and use the checked arithmetic code and validator equations. -/
theorem arithConstBytes_decode :
    beam.decode_module arithConstBytes = ok (.Ok arithConstBeamModule) := by
  have valid : beam.validate.validate_module arithConstBeamModule = ok (.Ok ()) := arithConstModuleValid
  have hasImports : core.option.Option.is_none arithConstChunks.impt = false := rfl
  have hasExports : core.option.Option.is_none arithConstChunks.expt = false := rfl
  have noLineTable : core.option.Option.is_some arithConstChunks.line = false := rfl
  simp only [beam.decode_module, beam.decode_module_raw, arithConstChunksEval, arithConstAtomsEval,
    arithConstReadCode, hasImports, hasExports, noLineTable, Bool.false_eq_true, ite_false,
    arithConstCodeEval, readExports, parseExports, readLocalEmpty, parseLocalEmpty,
    readImports, parseImports, readEmptyStrings,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.ProductionDriverStages
