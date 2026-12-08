import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval
import BeamcCore.Encode.Funs

namespace BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass

open Aeneas Aeneas.Std Result beamc_core

open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

/-- Real 4-op AArch64 reduction-checking loop:
`Label 0; SUBS x27, x27, #1; B.LE label 0; B label 0`. -/
def loopA64Ops : Slice mach.MachOp :=
  Slice.from [.Label 0#u32, .AluRI .Sub 27#u8 1#i32, .Jcc .Le 0#u32, .Jmp 0#u32] (by scalar_tac)

/-- Real 4-op x86-64 reduction-checking loop:
`Label 0; SUB r14, 1; JLE label 0; JMP label 0`. -/
def loopX86Ops : Slice mach.MachOp :=
  Slice.from [.Label 0#u32, .AluRI .Sub 14#u8 1#i32, .Jcc .Le 0#u32, .Jmp 0#u32] (by scalar_tac)

/-- Exact 12-byte AArch64 machine code emitted for `loopA64Ops`:
`subs x27, x27, #1` (`0xF100077B`), `b.le -4` (`0x54FFFFED`), `b -8` (`0x17FFFFFE`). -/
def loopA64Bytes : List U8 :=
  [0x7B#u8, 0x07#u8, 0x00#u8, 0xF1#u8,
   0xED#u8, 0xFF#u8, 0xFF#u8, 0x54#u8,
   0xFE#u8, 0xFF#u8, 0xFF#u8, 0x17#u8]

/-- Exact 15-byte x86-64 machine code emitted for `loopX86Ops`:
`sub r14, 1` (`49 83 EE 01`), `jle -10` (`0F 8E F6 FF FF FF`), `jmp -15` (`E9 F1 FF FF FF`). -/
def loopX86Bytes : List U8 :=
  [0x49#u8, 0x83#u8, 0xEE#u8, 0x01#u8,
   0x0F#u8, 0x8E#u8, 0xF6#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8,
   0xE9#u8, 0xF1#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8]

/-- Real Aeneas-extracted `encode.aarch64.emit_ops` evaluated in Lean via `cbv`
on `loopA64Ops`, proving the emitted buffer is literally `loopA64Bytes`. -/
theorem loopA64_emit_eval :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ loopA64Ops 1#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, loopA64Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `encode.x86_64.emit_ops` evaluated in Lean via `cbv`
on `loopX86Ops`, proving the emitted buffer is literally `loopX86Bytes`. -/
theorem loopX86_emit_eval :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ loopX86Ops 1#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, loopX86Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
