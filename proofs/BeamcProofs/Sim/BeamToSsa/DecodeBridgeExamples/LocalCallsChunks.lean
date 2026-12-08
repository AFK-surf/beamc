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
OTP 29.1.2: compile with `erlc +deterministic +no_line_info -S`, remove the
generated `module_info` exports and functions, and assemble with `erlc
+deterministic +no_line_info`. Retain the AtU8, Code, StrT, ImpT, ExpT, LocT
and Type chunks in file order.

```erlang
-module(local_calls).
-export([ordinary/1, tail/1, tail_with_frame/1]).
-compile({no_inline, [{hidden,1}]}).

ordinary(X) -> hidden(X) + 2.
tail(X) -> hidden(X).
tail_with_frame(X) -> hidden(hidden(X)).
hidden(X) -> X + 1.
```
-/
def localCallsBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x2C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x3E#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8, 0xF9#u8,
    0xB0#u8, 0x6C#u8, 0x6F#u8, 0x63#u8, 0x61#u8, 0x6C#u8, 0x5F#u8, 0x63#u8, 0x61#u8, 0x6C#u8, 0x6C#u8, 0x73#u8,
    0x80#u8, 0x6F#u8, 0x72#u8, 0x64#u8, 0x69#u8, 0x6E#u8, 0x61#u8, 0x72#u8, 0x79#u8, 0x60#u8, 0x65#u8, 0x72#u8,
    0x6C#u8, 0x61#u8, 0x6E#u8, 0x67#u8, 0x10#u8, 0x2B#u8, 0x40#u8, 0x74#u8, 0x61#u8, 0x69#u8, 0x6C#u8, 0xF0#u8,
    0x74#u8, 0x61#u8, 0x69#u8, 0x6C#u8, 0x5F#u8, 0x77#u8, 0x69#u8, 0x74#u8, 0x68#u8, 0x5F#u8, 0x66#u8, 0x72#u8,
    0x61#u8, 0x6D#u8, 0x65#u8, 0x60#u8, 0x68#u8, 0x69#u8, 0x64#u8, 0x64#u8, 0x65#u8, 0x6E#u8, 0x00#u8, 0x00#u8,
    0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x5C#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB5#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x09#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8,
    0x0C#u8, 0x00#u8, 0x10#u8, 0x04#u8, 0x10#u8, 0x85#u8, 0x7D#u8, 0x05#u8, 0x10#u8, 0x00#u8, 0x57#u8, 0x03#u8,
    0x10#u8, 0x21#u8, 0x03#u8, 0x12#u8, 0x00#u8, 0x13#u8, 0x01#u8, 0x30#u8, 0x02#u8, 0x12#u8, 0x52#u8, 0x10#u8,
    0x01#u8, 0x40#u8, 0x06#u8, 0x10#u8, 0x85#u8, 0x01#u8, 0x50#u8, 0x02#u8, 0x12#u8, 0x62#u8, 0x10#u8, 0x01#u8,
    0x60#u8, 0x0C#u8, 0x00#u8, 0x10#u8, 0x04#u8, 0x10#u8, 0x85#u8, 0x05#u8, 0x10#u8, 0x85#u8, 0x00#u8, 0x01#u8,
    0x70#u8, 0x02#u8, 0x12#u8, 0x72#u8, 0x10#u8, 0x01#u8, 0x80#u8, 0x7D#u8, 0x05#u8, 0x10#u8, 0x00#u8, 0x03#u8,
    0x11#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x53#u8, 0x74#u8, 0x72#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x28#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x06#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x06#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x05#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x4C#u8, 0x6F#u8, 0x63#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x07#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x08#u8,
    0x54#u8, 0x79#u8, 0x70#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x0C#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x1F#u8, 0xFF#u8, 0x00#u8, 0x28#u8] (by scalar_tac)

def localCallsModule : beam.BeamModule :=
  { «name» := "local_calls"
    atoms := alloc.vec.Vec.from ["local_calls", "ordinary", "erlang", "+", "tail", "tail_with_frame", "hidden"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨5#u32, 1#u32, 6#u32⟩, ⟨4#u32, 1#u32, 4#u32⟩, ⟨1#u32, 1#u32, 2#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.from [⟨2#u32, 3#u32, 2#u32⟩] (by scalar_tac)
    funs := alloc.vec.Vec.new _
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    lines := alloc.vec.Vec.from [⟨0#u32, 0#u32⟩] (by scalar_tac)
    type_chunk := alloc.vec.Vec.from [0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x1f#u8, 0xff#u8, 0x00#u8, 0x28#u8] (by scalar_tac)
    code := alloc.vec.Vec.from
      [instr 1#u16 [.Unsigned 1#u64],
       instr 2#u16 [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64],
       instr 1#u16 [.Unsigned 2#u64],
       instr 12#u16 [.Unsigned 0#u64, .Unsigned 1#u64],
       instr 4#u16 [.Unsigned 1#u64, .Label 8#u32],
       instr 125#u16 [.Label 0#u32, .Unsigned 1#u64, .Unsigned 0#u64, .TypedReg 0#u32 false 1#u32, .LiteralInt 2#i64, .XReg 0#u32],
       instr 18#u16 [.Unsigned 0#u64],
       instr 19#u16 [],
       instr 1#u16 [.Unsigned 3#u64],
       instr 2#u16 [.Atom 0#u32, .Atom 4#u32, .Unsigned 1#u64],
       instr 1#u16 [.Unsigned 4#u64],
       instr 6#u16 [.Unsigned 1#u64, .Label 8#u32],
       instr 1#u16 [.Unsigned 5#u64],
       instr 2#u16 [.Atom 0#u32, .Atom 5#u32, .Unsigned 1#u64],
       instr 1#u16 [.Unsigned 6#u64],
       instr 12#u16 [.Unsigned 0#u64, .Unsigned 1#u64],
       instr 4#u16 [.Unsigned 1#u64, .Label 8#u32],
       instr 5#u16 [.Unsigned 1#u64, .Label 8#u32, .Unsigned 0#u64],
       instr 1#u16 [.Unsigned 7#u64],
       instr 2#u16 [.Atom 0#u32, .Atom 6#u32, .Unsigned 1#u64],
       instr 1#u16 [.Unsigned 8#u64],
       instr 125#u16 [.Label 0#u32, .Unsigned 1#u64, .Unsigned 0#u64, .XReg 0#u32, .LiteralInt 1#i64, .XReg 0#u32],
       instr 19#u16 [],
       instr 3#u16 []] (by scalar_tac)
    max_opcode := 181#u32
    label_count := 9#u32
    function_count := 4#u32
    locals := alloc.vec.Vec.from [⟨6#u32, 1#u32, 8#u32⟩] (by scalar_tac)
    strings := alloc.vec.Vec.new _
    line_files := alloc.vec.Vec.from ["local_calls.erl"] (by scalar_tac)
    meta_chunk := alloc.vec.Vec.new _
    attr_chunk := alloc.vec.Vec.new _
    cinf_chunk := alloc.vec.Vec.new _
    on_load := none
    nifs := alloc.vec.Vec.new _
    code_format := 0#u32 }

def localCallsChunks : beam.RawChunks where
  atu8 := some (20#usize, 62#usize)
  atom := none
  code := some (92#usize, 92#usize)
  impt := some (200#usize, 16#usize)
  expt := some (224#usize, 40#usize)
  loct := some (272#usize, 16#usize)
  funt := none
  strt := some (192#usize, 0#usize)
  litt := none
  line := none
  recs := none
  «meta» := none
  attr := none
  cinf := none
  type_ := some (296#usize, 12#usize)

theorem localCallsReadCode :
    beam.chunk_data localCallsBytes localCallsChunks.code =
      ok (some (fixtureSlice localCallsBytes 92 92)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem localCallsSplitChunks :
    beam.split_chunks localCallsBytes = ok (.Ok localCallsChunks) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem localCallsParseAtoms :
    beam.parse_atoms localCallsBytes localCallsChunks = ok (.Ok localCallsModule.atoms) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
