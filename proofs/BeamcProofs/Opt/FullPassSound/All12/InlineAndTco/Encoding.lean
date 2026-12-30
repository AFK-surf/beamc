import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval
import BeamcCore.Encode.Funs

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco

open Aeneas Aeneas.Std Result beamc_core
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

/-- Real 1-op machine code for the inlined `m:main/1`: `MovRI 0 15`. -/
def inlineMachOps : Slice mach.MachOp :=
  Slice.from [.MovRI 0#u8 15#u64] (by scalar_tac)

/-- Exact 4-byte AArch64 machine code emitted for `inlineMachOps` (`mov x0, #15`). -/
def inlineA64Bytes : List U8 := [0xE0#u8, 0x01#u8, 0x80#u8, 0xD2#u8]

/-- Exact 5-byte x86-64 machine code emitted for `inlineMachOps` (`mov eax, 15`). -/
def inlineX86Bytes : List U8 := [0xB8#u8, 0x0F#u8, 0x00#u8, 0x00#u8, 0x00#u8]

/-- Real Aeneas-extracted `encode.aarch64.emit_ops` evaluated via `cbv` on `inlineMachOps`. -/
theorem inlineA64_emit_eval :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ inlineMachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, inlineA64Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `encode.x86_64.emit_ops` evaluated via `cbv` on `inlineMachOps`. -/
theorem inlineX86_emit_eval :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ inlineMachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, inlineX86Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco
