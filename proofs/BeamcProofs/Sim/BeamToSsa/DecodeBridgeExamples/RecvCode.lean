import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.FixtureDecode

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

def recvBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x8C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x14#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8, 0xFD#u8,
    0x40#u8, 0x72#u8, 0x65#u8, 0x63#u8, 0x76#u8, 0x40#u8, 0x74#u8, 0x61#u8, 0x6B#u8, 0x65#u8, 0x50#u8, 0x72#u8,
    0x65#u8, 0x61#u8, 0x64#u8, 0x79#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x38#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xBF#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x06#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8,
    0x22#u8, 0x00#u8, 0x01#u8, 0x20#u8, 0x0C#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x30#u8, 0x17#u8, 0x55#u8, 0x03#u8,
    0x2B#u8, 0x45#u8, 0x03#u8, 0x32#u8, 0x15#u8, 0x40#u8, 0x32#u8, 0x03#u8, 0x12#u8, 0x00#u8, 0x13#u8, 0x01#u8,
    0x40#u8, 0x18#u8, 0x35#u8, 0x01#u8, 0x50#u8, 0x19#u8, 0x35#u8, 0x03#u8, 0x53#u8, 0x74#u8, 0x72#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

def recvModule : beam.BeamModule :=
  { «name» := "recv"
    atoms := alloc.vec.Vec.from ["recv", "take", "ready"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨1#u32, 0#u32, 2#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.new _
    funs := alloc.vec.Vec.new _
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    lines := alloc.vec.Vec.from [⟨0#u32, 0#u32⟩] (by scalar_tac)
    type_chunk := alloc.vec.Vec.new _
    code := alloc.vec.Vec.from
      [instr 1#u16 [.Unsigned 1#u64],
       instr 2#u16 [.Atom 0#u32, .Atom 1#u32, .Unsigned 0#u64],
       instr 1#u16 [.Unsigned 2#u64],
       instr 12#u16 [.Unsigned 0#u64, .Unsigned 0#u64],
       instr 1#u16 [.Unsigned 3#u64],
       instr 23#u16 [.Label 5#u32, .XReg 0#u32],
       instr 43#u16 [.Label 4#u32, .XReg 0#u32, .Atom 2#u32],
       instr 21#u16 [],
       instr 64#u16 [.Atom 2#u32, .XReg 0#u32],
       instr 18#u16 [.Unsigned 0#u64],
       instr 19#u16 [],
       instr 1#u16 [.Unsigned 4#u64],
       instr 24#u16 [.Label 3#u32],
       instr 1#u16 [.Unsigned 5#u64],
       instr 25#u16 [.Label 3#u32],
       instr 3#u16 []] (by scalar_tac)
    max_opcode := 191#u32
    label_count := 6#u32
    function_count := 1#u32
    locals := alloc.vec.Vec.new _
    strings := alloc.vec.Vec.new _
    line_files := alloc.vec.Vec.from ["recv.erl"] (by scalar_tac)
    meta_chunk := alloc.vec.Vec.new _
    attr_chunk := alloc.vec.Vec.new _
    cinf_chunk := alloc.vec.Vec.new _
    on_load := none
    nifs := alloc.vec.Vec.new _
    code_format := 0#u32 }

def recvChunks : beam.RawChunks where
  atu8 := some (20#usize, 20#usize)
  atom := none
  code := some (48#usize, 56#usize)
  impt := some (120#usize, 4#usize)
  expt := some (132#usize, 16#usize)
  loct := none
  funt := none
  strt := some (112#usize, 0#usize)
  litt := none
  line := none
  recs := none
  «meta» := none
  attr := none
  cinf := none
  type_ := none

theorem recvReadCode :
    beam.chunk_data recvBytes recvChunks.code =
      ok (some (fixtureSlice recvBytes 48 56)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem recvParseCode :
    beam.parse_code (fixtureSlice recvBytes 48 56) false =
      ok (.Ok (recvModule.code, 191#u32, 6#u32, 1#u32, 0#u32)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
