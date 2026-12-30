import BeamcProofs.Opt.FullPassSound.All12.WitnessDecode

namespace BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses

open Aeneas Aeneas.Std Result beamc_core
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
  BeamcProofs.Opt.FullPassSound.WitnessDecode

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

/-- Concrete 116-byte `.beam` file exporting `m:f/1` with real conditional
branch bytecode:
```
label 1
func_info m f 1
label 2
is_eq_exact {f, 3} {x, 0} {integer, 0}
move {integer, 10} {x, 0}
return
label 3
move {integer, 15} {x, 0}
return
int_code_end
```
Decoded directly inside Lean via `cbv` by Aeneas-extracted `beam.decode_module`
(zero `decodeOk` hypotheses). -/
def branchBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x6C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x08#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x01#u8, 0x6D#u8, 0x01#u8, 0x66#u8,
    0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x2B#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x40#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8,
    0x2B#u8, 0x35#u8, 0x03#u8, 0x01#u8, 0x40#u8, 0xA1#u8, 0x03#u8, 0x13#u8,
    0x01#u8, 0x30#u8, 0x40#u8, 0xF1#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x00#u8,
    0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

/-- Concrete decoded `BeamModule` for `branchBeamBytes`. -/
def branchBeamModule : beam.BeamModule :=
  { «name» := "m"
    atoms := alloc.vec.Vec.from ["m", "f"] (by scalar_tac)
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
       ⟨43#u16, alloc.vec.Vec.from [.Label 3#u32, .XReg 0#u32, .LiteralInt 0#i64] (by scalar_tac)⟩,
       ⟨64#u16, alloc.vec.Vec.from [.LiteralInt 10#i64, .XReg 0#u32] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 3#u64] (by scalar_tac)⟩,
       ⟨64#u16, alloc.vec.Vec.from [.LiteralInt 15#i64, .XReg 0#u32] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
    max_opcode := 64#u32
    label_count := 4#u32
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

def branchChunk (offset length : Nat) : Slice U8 :=
  Slice.from ((branchBeamBytes.val.drop offset).take length) (by scalar_tac)

theorem branchCode :
    beam.parse_code (branchChunk 36 43) false =
      ok (.Ok (branchBeamModule.code, branchBeamModule.max_opcode,
        branchBeamModule.label_count, branchBeamModule.function_count, branchBeamModule.code_format)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses
