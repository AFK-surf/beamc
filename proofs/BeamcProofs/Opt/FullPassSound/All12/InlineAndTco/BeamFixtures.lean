import BeamcCore.Beam.Types

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco

open Aeneas Aeneas.Std beamc_core

/-- Real 132-byte `.beam` binary for module `m` with two functions:
- `m:main/1` (exported at label 2): `call 1 {f, 4}; return`
- `m:helper/1` (local at label 4): `move {integer, 15} {x, 0}; return` -/
def inlineBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x7C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x12#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8,
    0x01#u8, 0x6D#u8, 0x04#u8, 0x6D#u8, 0x61#u8, 0x69#u8, 0x6E#u8, 0x06#u8, 0x68#u8, 0x65#u8, 0x6C#u8, 0x70#u8,
    0x65#u8, 0x72#u8, 0x00#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x2D#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x40#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x05#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8,
    0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8, 0x04#u8, 0x10#u8, 0x45#u8, 0x13#u8, 0x01#u8, 0x30#u8, 0x02#u8, 0x12#u8,
    0x32#u8, 0x10#u8, 0x01#u8, 0x40#u8, 0x40#u8, 0xF1#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8]
    (by scalar_tac)

/-- Decoded `BeamModule` for `inlineBeamBytes`. -/
def inlineBeamModule : beam.BeamModule :=
  { «name» := "m"
    atoms := alloc.vec.Vec.from ["m", "main", "helper"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨1#u32, 1#u32, 2#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.new _
    funs := alloc.vec.Vec.new _
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    lines := alloc.vec.Vec.from [⟨0#u32, 0#u32⟩] (by scalar_tac)
    type_chunk := alloc.vec.Vec.new _
    code := alloc.vec.Vec.from
      [⟨1#u16, alloc.vec.Vec.from [.Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨4#u16, alloc.vec.Vec.from [.Unsigned 1#u64, .Label 4#u32] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 3#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 2#u32, .Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 4#u64] (by scalar_tac)⟩,
       ⟨64#u16, alloc.vec.Vec.from [.LiteralInt 15#i64, .XReg 0#u32] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
    max_opcode := 64#u32
    label_count := 5#u32
    function_count := 2#u32
    locals := alloc.vec.Vec.new _
    strings := alloc.vec.Vec.new _
    line_files := alloc.vec.Vec.from ["m.erl"] (by scalar_tac)
    meta_chunk := alloc.vec.Vec.new _
    attr_chunk := alloc.vec.Vec.new _
    cinf_chunk := alloc.vec.Vec.new _
    on_load := none
    nifs := alloc.vec.Vec.new _
    code_format := 0#u32 }

/-- Real 108-byte `.beam` binary for module `m` exporting `m:loop/1` at label 2
with BEAM self-tail-call `call_only 1 {f, 2}`. -/
def tcoBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x64#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x0B#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x01#u8, 0x6D#u8, 0x04#u8, 0x6C#u8, 0x6F#u8, 0x6F#u8, 0x70#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x20#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x06#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8, 0x06#u8, 0x10#u8, 0x25#u8, 0x03#u8,
    0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8]
    (by scalar_tac)

/-- Decoded `BeamModule` for `tcoBeamBytes`. -/
def tcoBeamModule : beam.BeamModule :=
  { «name» := "m"
    atoms := alloc.vec.Vec.from ["m", "loop"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨1#u32, 1#u32, 2#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.new _
    funs := alloc.vec.Vec.new _
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    lines := alloc.vec.Vec.from [⟨0#u32, 0#u32⟩] (by scalar_tac)
    type_chunk := alloc.vec.Vec.new _
    code := alloc.vec.Vec.from
      [⟨1#u16, alloc.vec.Vec.from [.Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨6#u16, alloc.vec.Vec.from [.Unsigned 1#u64, .Label 2#u32] (by scalar_tac)⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
    max_opcode := 6#u32
    label_count := 3#u32
    function_count := 1#u32
    locals := alloc.vec.Vec.new _
    strings := alloc.vec.Vec.new _
    line_files := alloc.vec.Vec.from ["m.erl"] (by scalar_tac)
    meta_chunk := alloc.vec.Vec.new _
    attr_chunk := alloc.vec.Vec.new _
    cinf_chunk := alloc.vec.Vec.new _
    on_load := none
    nifs := alloc.vec.Vec.new _
    code_format := 0#u32 }

/-- Both fixtures contain AtU8, Code, ImpT and ExpT chunks. -/
private def fixtureLayout (atoms code imports exports : Usize × Usize) : beam.RawChunks where
  atu8 := some atoms
  atom := none
  code := some code
  impt := some imports
  expt := some exports
  loct := none
  funt := none
  strt := none
  litt := none
  line := none
  recs := none
  «meta» := none
  attr := none
  cinf := none
  type_ := none

namespace Inline

def chunks : beam.RawChunks :=
  fixtureLayout (20#usize, 18#usize) (48#usize, 45#usize) (104#usize, 4#usize) (116#usize, 16#usize)

def codeChunk : Slice U8 :=
  Slice.from ((inlineBeamBytes.val.drop 48).take 45) (by scalar_tac)

def importChunk : Slice U8 :=
  Slice.from ((inlineBeamBytes.val.drop 104).take 4) (by scalar_tac)

def exportChunk : Slice U8 :=
  Slice.from ((inlineBeamBytes.val.drop 116).take 16) (by scalar_tac)

end Inline

namespace TailCall

def chunks : beam.RawChunks :=
  fixtureLayout (20#usize, 11#usize) (40#usize, 32#usize) (80#usize, 4#usize) (92#usize, 16#usize)

def codeChunk : Slice U8 :=
  Slice.from ((tcoBeamBytes.val.drop 40).take 32) (by scalar_tac)

def importChunk : Slice U8 :=
  Slice.from ((tcoBeamBytes.val.drop 80).take 4) (by scalar_tac)

def exportChunk : Slice U8 :=
  Slice.from ((tcoBeamBytes.val.drop 92).take 16) (by scalar_tac)

end TailCall

end BeamcProofs.Opt.FullPassSound.InlineAndTco
