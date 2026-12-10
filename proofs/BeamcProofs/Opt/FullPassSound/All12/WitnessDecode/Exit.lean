import BeamcProofs.Opt.FullPassSound.All12.ArithmeticDecodeChunks
import BeamcProofs.Opt.FullPassSound.All12.WitnessDecode

namespace BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Opt.FullPassSound.ProductionDriverStages (arithConstBeamModule arithConstChunks)
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
  BeamcProofs.Opt.FullPassSound.WitnessDecode

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

/-- Concrete 148-byte `.beam` file exporting `arith:sum/2` whose bytecode
executes `gc_bif2 {f, 0} 2 (ImpT[0] = erlang:'+'/2) {atom, arith} {integer, 12} {x, 0}; return`,
genuinely raising BEAM `badarith` (`Event.evExit ⟨.error, .atom 6, .nil⟩`). -/
def exitBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x8C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x17#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8, 0xFC#u8,
    0x50#u8, 0x61#u8, 0x72#u8, 0x69#u8, 0x74#u8, 0x68#u8, 0x30#u8, 0x73#u8, 0x75#u8, 0x6D#u8, 0x60#u8, 0x65#u8,
    0x72#u8, 0x6C#u8, 0x61#u8, 0x6E#u8, 0x67#u8, 0x10#u8, 0x2B#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x25#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0xBF#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x20#u8, 0x01#u8, 0x20#u8, 0x7D#u8, 0x05#u8, 0x20#u8, 0x00#u8,
    0x12#u8, 0xC1#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x53#u8, 0x74#u8, 0x72#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

/-- Concrete decoded `BeamModule` for `exitBeamBytes`. -/
def exitBeamModule : beam.BeamModule :=
  { arithConstBeamModule with
    code := alloc.vec.Vec.from
      [⟨1#u16, alloc.vec.Vec.from [.Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 1#u32, .Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨125#u16, alloc.vec.Vec.from
         [.Label 0#u32, .Unsigned 2#u64, .Unsigned 0#u64, .Atom 0#u32, .LiteralInt 12#i64, .XReg 0#u32]
         (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac) }

private def exitChunks : beam.RawChunks :=
  arithConstChunks

private def exitChunk (offset length : Nat) : Slice U8 :=
  Slice.from ((exitBeamBytes.val.drop offset).take length) (by scalar_tac)

private theorem exitSplit :
    beam.split_chunks exitBeamBytes = ok (.Ok exitChunks) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem exitAtoms :
    beam.parse_atoms exitBeamBytes exitChunks = ok (.Ok exitBeamModule.atoms) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem exitReadCode :
    beam.chunk_data exitBeamBytes exitChunks.code =
      ok (some (exitChunk 52 37)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem exitCode :
    beam.parse_code (exitChunk 52 37) false =
      ok (.Ok (exitBeamModule.code, exitBeamModule.max_opcode,
        exitBeamModule.label_count, exitBeamModule.function_count, exitBeamModule.code_format)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem exitReadExports :
    beam.chunk_data exitBeamBytes exitChunks.expt =
      ok (some (exitChunk 132 16)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem exitExports :
    beam.parse_exports (some (exitChunk 132 16)) (alloc.vec.Vec.deref exitBeamModule.atoms) =
      ok (.Ok exitBeamModule.exports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem exitReadImports :
    beam.chunk_data exitBeamBytes exitChunks.impt =
      ok (some (exitChunk 108 16)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem exitImports :
    beam.parse_imports (some (exitChunk 108 16)) (alloc.vec.Vec.deref exitBeamModule.atoms) =
      ok (.Ok exitBeamModule.imports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem exitReadStrings :
    beam.chunk_data exitBeamBytes exitChunks.strt = ok (some (Slice.from [] (by scalar_tac))) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem exitValid : beam.validate.validate_module exitBeamModule = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

section ExitDecode

attribute [local cbv_opaque] exitBeamBytes

open scoped BeamcProofs.Opt.FullPassSound.WitnessDecode.Validation in
/-- Decode the fixture using the checked code, table and validator equations. -/
theorem exitBeamBytes_decode :
    beam.decode_module exitBeamBytes = ok (.Ok exitBeamModule) := by
  have hasImports : core.option.Option.is_none exitChunks.impt = false := rfl
  have hasExports : core.option.Option.is_none exitChunks.expt = false := rfl
  have noLineTable : core.option.Option.is_some exitChunks.line = false := rfl
  have valid := exitValid
  simp only [beam.decode_module, beam.decode_module_raw, exitSplit, exitAtoms, exitReadCode,
    hasImports, hasExports, noLineTable, Bool.false_eq_true, ite_false, exitCode,
    exitReadExports, exitExports, exitReadImports, exitImports, exitReadStrings,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rcases System.Platform.numBits_eq with h | h <;> cbv

end ExitDecode

end BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses
