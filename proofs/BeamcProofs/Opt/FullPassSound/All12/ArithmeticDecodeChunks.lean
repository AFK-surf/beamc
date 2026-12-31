import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval
import BeamcCore.Beam.Funs

namespace BeamcProofs.Opt.FullPassSound.ProductionDriverStages

open Aeneas Aeneas.Std Result beamc_core
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

/-- Concrete 148-byte `.beam` module exporting `arith:sum/2`, whose bytecode
executes `gc_bif2 {f, 0} 2 (ImpT[0] = erlang:'+'/2) {integer, 15} {integer, 12} {x, 0}; return`.
Decoded directly inside Lean by real Aeneas-extracted `beam.decode_module` with
zero decode hypotheses. -/
def arithConstBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x8C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x17#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8, 0xFC#u8,
    0x50#u8, 0x61#u8, 0x72#u8, 0x69#u8, 0x74#u8, 0x68#u8, 0x30#u8, 0x73#u8, 0x75#u8, 0x6D#u8, 0x60#u8, 0x65#u8,
    0x72#u8, 0x6C#u8, 0x61#u8, 0x6E#u8, 0x67#u8, 0x10#u8, 0x2B#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x25#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0xBF#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x20#u8, 0x01#u8, 0x20#u8, 0x7D#u8, 0x05#u8, 0x20#u8, 0x00#u8,
    0xF1#u8, 0xC1#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x53#u8, 0x74#u8, 0x72#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

/-- Concrete decoded `BeamModule` for `arithConstBytes` (`arith:sum/2`,
`gc_bif2 {f, 0} 2 (ImpT[0] = erlang:'+'/2) {integer, 15} {integer, 12} {x, 0}; return`). -/
def arithConstBeamModule : beam.BeamModule :=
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
      [⟨1#u16, alloc.vec.Vec.from [.Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 1#u32, .Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨125#u16, alloc.vec.Vec.from
         [.Label 0#u32, .Unsigned 2#u64, .Unsigned 0#u64, .LiteralInt 15#i64, .LiteralInt 12#i64, .XReg 0#u32]
         (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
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

def arithConstChunks : beam.RawChunks where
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

def arithConstCodeChunk : Slice U8 :=
  Slice.from ((arithConstBytes.val.drop 52).take 37) (by scalar_tac)

theorem arithConstChunksEval :
    beam.split_chunks arithConstBytes = ok (.Ok arithConstChunks) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem arithConstAtomsEval :
    beam.parse_atoms arithConstBytes arithConstChunks = ok (.Ok arithConstBeamModule.atoms) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem arithConstReadCode :
    beam.chunk_data arithConstBytes arithConstChunks.code = ok (some arithConstCodeChunk) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.ProductionDriverStages
