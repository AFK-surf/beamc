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

/--
OTP 29.1.2, assembled and stripped as documented in `localCallsBytes`.

```erlang
-module(reraise).
-export([dynamic/1, raw/1]).

dynamic(X) ->
    try throw(X)
    catch
        error:_ -> impossible
    end.
raw(X) ->
    try throw(X)
    catch
        C:R:S -> erlang:raise(C, R, S)
    end.
```
-/
def reraiseBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x04#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x36#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8, 0xF9#u8,
    0x70#u8, 0x72#u8, 0x65#u8, 0x72#u8, 0x61#u8, 0x69#u8, 0x73#u8, 0x65#u8, 0x70#u8, 0x64#u8, 0x79#u8, 0x6E#u8,
    0x61#u8, 0x6D#u8, 0x69#u8, 0x63#u8, 0x60#u8, 0x65#u8, 0x72#u8, 0x6C#u8, 0x61#u8, 0x6E#u8, 0x67#u8, 0x50#u8,
    0x74#u8, 0x68#u8, 0x72#u8, 0x6F#u8, 0x77#u8, 0x50#u8, 0x65#u8, 0x72#u8, 0x72#u8, 0x6F#u8, 0x72#u8, 0xA0#u8,
    0x69#u8, 0x6D#u8, 0x70#u8, 0x6F#u8, 0x73#u8, 0x73#u8, 0x69#u8, 0x62#u8, 0x6C#u8, 0x65#u8, 0x30#u8, 0x72#u8,
    0x61#u8, 0x77#u8, 0x00#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB5#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x08#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8,
    0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8, 0x0C#u8, 0x10#u8, 0x10#u8, 0x68#u8, 0x04#u8, 0x35#u8, 0x07#u8, 0x10#u8,
    0x00#u8, 0x01#u8, 0x30#u8, 0x6A#u8, 0x04#u8, 0x2B#u8, 0x45#u8, 0x57#u8, 0x03#u8, 0x10#u8, 0x52#u8, 0x40#u8,
    0x62#u8, 0x03#u8, 0x12#u8, 0x10#u8, 0x13#u8, 0x01#u8, 0x40#u8, 0x6C#u8, 0x23#u8, 0x13#u8, 0x01#u8, 0x50#u8,
    0x02#u8, 0x12#u8, 0x72#u8, 0x10#u8, 0x01#u8, 0x60#u8, 0x0C#u8, 0x10#u8, 0x10#u8, 0x68#u8, 0x04#u8, 0x75#u8,
    0x07#u8, 0x10#u8, 0x00#u8, 0x01#u8, 0x70#u8, 0x6A#u8, 0x04#u8, 0xA1#u8, 0x12#u8, 0x10#u8, 0x13#u8, 0x03#u8,
    0x53#u8, 0x74#u8, 0x72#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x1C#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x07#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x06#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x4C#u8, 0x6F#u8, 0x63#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x54#u8, 0x79#u8, 0x70#u8, 0x65#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x0C#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x1F#u8, 0xFF#u8, 0x00#u8, 0x01#u8] (by scalar_tac)

def reraiseModule : beam.BeamModule :=
  { «name» := "reraise"
    atoms := alloc.vec.Vec.from ["reraise", "dynamic", "erlang", "throw", "error", "impossible", "raw"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨6#u32, 1#u32, 6#u32⟩, ⟨1#u32, 1#u32, 2#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.from [⟨2#u32, 3#u32, 1#u32⟩] (by scalar_tac)
    funs := alloc.vec.Vec.new _
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    lines := alloc.vec.Vec.from [⟨0#u32, 0#u32⟩] (by scalar_tac)
    type_chunk := alloc.vec.Vec.from [0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x1f#u8, 0xff#u8, 0x00#u8, 0x01#u8] (by scalar_tac)
    code := alloc.vec.Vec.from
      [instr 1#u16 [.Unsigned 1#u64],
       instr 2#u16 [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64],
       instr 1#u16 [.Unsigned 2#u64],
       instr 12#u16 [.Unsigned 1#u64, .Unsigned 1#u64],
       instr 104#u16 [.YReg 0#u32, .Label 3#u32],
       instr 7#u16 [.Unsigned 1#u64, .Unsigned 0#u64],
       instr 1#u16 [.Unsigned 3#u64],
       instr 106#u16 [.YReg 0#u32],
       instr 43#u16 [.Label 4#u32, .TypedReg 0#u32 false 1#u32, .Atom 4#u32],
       instr 64#u16 [.Atom 5#u32, .XReg 0#u32],
       instr 18#u16 [.Unsigned 1#u64],
       instr 19#u16 [],
       instr 1#u16 [.Unsigned 4#u64],
       instr 108#u16 [.XReg 2#u32, .XReg 1#u32],
       instr 1#u16 [.Unsigned 5#u64],
       instr 2#u16 [.Atom 0#u32, .Atom 6#u32, .Unsigned 1#u64],
       instr 1#u16 [.Unsigned 6#u64],
       instr 12#u16 [.Unsigned 1#u64, .Unsigned 1#u64],
       instr 104#u16 [.YReg 0#u32, .Label 7#u32],
       instr 7#u16 [.Unsigned 1#u64, .Unsigned 0#u64],
       instr 1#u16 [.Unsigned 7#u64],
       instr 106#u16 [.YReg 0#u32],
       instr 161#u16 [],
       instr 18#u16 [.Unsigned 1#u64],
       instr 19#u16 [],
       instr 3#u16 []] (by scalar_tac)
    max_opcode := 181#u32
    label_count := 8#u32
    function_count := 2#u32
    locals := alloc.vec.Vec.new _
    strings := alloc.vec.Vec.new _
    line_files := alloc.vec.Vec.from ["reraise.erl"] (by scalar_tac)
    meta_chunk := alloc.vec.Vec.new _
    attr_chunk := alloc.vec.Vec.new _
    cinf_chunk := alloc.vec.Vec.new _
    on_load := none
    nifs := alloc.vec.Vec.new _
    code_format := 0#u32 }

def reraiseChunks : beam.RawChunks where
  atu8 := some (20#usize, 54#usize)
  atom := none
  code := some (84#usize, 84#usize)
  impt := some (184#usize, 16#usize)
  expt := some (208#usize, 28#usize)
  loct := some (244#usize, 4#usize)
  funt := none
  strt := some (176#usize, 0#usize)
  litt := none
  line := none
  recs := none
  «meta» := none
  attr := none
  cinf := none
  type_ := some (256#usize, 12#usize)

theorem reraiseReadCode :
    beam.chunk_data reraiseBytes reraiseChunks.code =
      ok (some (fixtureSlice reraiseBytes 84 84)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem reraiseSplitChunks :
    beam.split_chunks reraiseBytes = ok (.Ok reraiseChunks) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem reraiseParseAtoms :
    beam.parse_atoms reraiseBytes reraiseChunks = ok (.Ok reraiseModule.atoms) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
