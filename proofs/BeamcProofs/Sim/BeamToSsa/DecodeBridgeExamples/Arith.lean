import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.FixtureDecode

namespace BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures

open Aeneas Aeneas.Std Result beamc_core
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures

set_option maxHeartbeats 3000000
set_option Elab.async false
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096
attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

def arithBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x8C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x17#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8, 0xFC#u8,
    0x50#u8, 0x61#u8, 0x72#u8, 0x69#u8, 0x74#u8, 0x68#u8, 0x30#u8, 0x73#u8, 0x75#u8, 0x6D#u8, 0x60#u8, 0x65#u8,
    0x72#u8, 0x6C#u8, 0x61#u8, 0x6E#u8, 0x67#u8, 0x10#u8, 0x2B#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x25#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0xBF#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x20#u8, 0x01#u8, 0x20#u8, 0x7D#u8, 0x05#u8, 0x20#u8, 0x00#u8,
    0x03#u8, 0x13#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x53#u8, 0x74#u8, 0x72#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

def arithModule : beam.BeamModule :=
  { «name» := "arith"
    atoms := alloc.vec.Vec.from ["arith", "sum", "erlang", "+"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨1#u32, 2#u32, 2#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.from [⟨2#u32, 3#u32, 2#u32⟩] (by scalar_tac)
    funs := alloc.vec.Vec.new _
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    lines := alloc.vec.Vec.from [⟨0#u32, 0#u32⟩] (by scalar_tac)
    type_chunk := alloc.vec.Vec.new _
    code := alloc.vec.Vec.from
      [instr 1#u16 [.Unsigned 1#u64],
       instr 2#u16 [.Atom 0#u32, .Atom 1#u32, .Unsigned 2#u64],
       instr 1#u16 [.Unsigned 2#u64],
       instr 125#u16 [.Label 0#u32, .Unsigned 2#u64, .Unsigned 0#u64, .XReg 0#u32, .XReg 1#u32, .XReg 0#u32],
       instr 19#u16 [],
       instr 3#u16 []] (by scalar_tac)
    max_opcode := 191#u32
    label_count := 3#u32
    function_count := 1#u32
    locals := alloc.vec.Vec.new _
    strings := alloc.vec.Vec.new _
    line_files := alloc.vec.Vec.from ["arith.erl"] (by scalar_tac)
    meta_chunk := alloc.vec.Vec.new _
    attr_chunk := alloc.vec.Vec.new _
    cinf_chunk := alloc.vec.Vec.new _
    on_load := none
    nifs := alloc.vec.Vec.new _
    code_format := 0#u32 }

private def chunks : beam.RawChunks where
  atu8 := some (20#usize, 23#usize)
  atom := none
  code := some (52#usize, 37#usize)
  impt := some (108#usize, 16#usize)
  expt := some (132#usize, 16#usize)
  loct := none
  funt := none
  strt := some (100#usize, 0#usize)
  litt := none
  line := none
  recs := none
  «meta» := none
  attr := none
  cinf := none
  type_ := none

private theorem splitChunks :
    beam.split_chunks arithBytes = ok (.Ok chunks) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem parseAtoms :
    beam.parse_atoms arithBytes chunks = ok (.Ok arithModule.atoms) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem readCode :
    beam.chunk_data arithBytes chunks.code =
      ok (some (fixtureSlice arithBytes 52 37)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem parseCode :
    beam.parse_code (fixtureSlice arithBytes 52 37) false =
      ok (.Ok (arithModule.code, 191#u32, 3#u32, 1#u32, 0#u32)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem validModule :
    beam.validate.validate_module arithModule = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

open scoped BeamcProofs.Opt.FullPassSound.WitnessDecode.Validation in
theorem arithDecode :
    beam.decode_module arithBytes = ok (.Ok arithModule) := by
  have hasImports : core.option.Option.is_none chunks.impt = false := rfl
  have hasExports : core.option.Option.is_none chunks.expt = false := rfl
  have noLineTable : core.option.Option.is_some chunks.line = false := rfl
  have valid := validModule
  simp only [beam.decode_module, beam.decode_module_raw, splitChunks, parseAtoms, readCode, parseCode,
    hasImports, hasExports, noLineTable, Bool.false_eq_true, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
