import BeamcProofs.Top.Pipeline
import BeamcProofs.Top.Rt.DecodeCode
import BeamcProofs.Top.Rt.DecodeTerms
import BeamcProofs.Top.Rt.DecodeValid

/-!
# The lift hop's witness: `decode_module` on the bytes of `rt.beam`
-/

namespace BeamcProofs.Top.Rt.Decode

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Top.Rt.Data (raw decoded beamModule)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- **`decode_module` on `tests/fixtures/rt/rt.beam`.** -/
theorem decodes : beam.decode_module raw = ok (.Ok decoded) := by
  have hasImports : core.option.Option.is_none chunks.impt = false := rfl
  have hasExports : core.option.Option.is_none chunks.expt = false := rfl
  have hasLines : core.option.Option.is_some chunks.line = true := rfl
  obtain ⟨metaValue, metaRun⟩ := metaTerm
  obtain ⟨cinfValue, cinfRun⟩ := cinfTerm
  have rawRun : beam.decode_module_raw raw = ok (.Ok decoded) := by
    simp only [beam.decode_module_raw, split, atoms, readCode, hasImports, hasExports, hasLines, Bool.false_eq_true,
      ite_false, parseCode, readExports, parseExports, readLocals, parseLocals, readImports, parseImports,
      readFuns, parseFuns, readLiterals, parseLiterals, readLines, nameAt, nameText, parseLines, readRecords,
      parseRecords, readMeta, metaBytes, readAttr, attrBytes, readCinf, cinfBytes, metaSome, cinfSome, metaRun,
      cinfRun, attributes, nameCopy, readTypes, typeBytes, readStrings, stringBytes,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    change Std.bind (beam.code_on_load decoded.code.deref) (fun found =>
      (ok (.Ok { decoded with on_load := found }) : Result (core.result.Result beam.BeamModule CompileError))) = _
    rw [noOnLoad, bind_ok] <;> rfl
  simp only [beam.decode_module, rawRun, valid, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

/-- The lifter gets the module without the two chunks the reflection table keeps. -/
theorem stripped : beamModule = stripReflection decoded := rfl

end BeamcProofs.Top.Rt.Decode
