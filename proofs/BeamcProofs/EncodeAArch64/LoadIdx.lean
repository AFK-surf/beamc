/- `ldr_reg_sized`: `LDRB`/`LDRH`/`LDR Wt`/`LDR Xt` with a register offset `[Xn|SP, Xm]`. -/
import BeamcProofs.EncodeAArch64.Emitter

open Aeneas Aeneas.Std Result

namespace BeamcProofs.A64

open beamc_core BeamcProofs

/-- The instruction `ldr_reg_sized t, [n, m]` decodes to: the narrow zero-extending loads for
sizes 1, 2 and 4 (`size` field 0, 1, 2), the 64-bit `LDR Xt` otherwise. -/
def ldrIdxInst (t n m size : Std.U8) : Inst :=
  if size = 1#u8 then .ldrRegNarrow 0 (t.bv.setWidth 5) (n.bv.setWidth 5) (m.bv.setWidth 5)
  else if size = 2#u8 then .ldrRegNarrow 1 (t.bv.setWidth 5) (n.bv.setWidth 5) (m.bv.setWidth 5)
  else if size = 4#u8 then .ldrRegNarrow 2 (t.bv.setWidth 5) (n.bv.setWidth 5) (m.bv.setWidth 5)
  else .ldStReg true false (t.bv.setWidth 5) (n.bv.setWidth 5) (m.bv.setWidth 5)

theorem ldr_reg_sized_spec (t n m size : Std.U8) :
    ∃ w, encode.aarch64.ldr_reg_sized t n m size = ok w ∧
      decodeA64 w.bv = some (ldrIdxInst t n m size) := by
  unfold encode.aarch64.ldr_reg_sized
  split
  · show ∃ w : Std.U32, _ = ok w ∧ decodeA64 w.bv = some
      (.ldrRegNarrow 0 (t.bv.setWidth 5) (n.bv.setWidth 5) (m.bv.setWidth 5))
    word_spec 0xFFE0FC00#32, 0x38606800#32
  · show ∃ w : Std.U32, _ = ok w ∧ decodeA64 w.bv = some
      (.ldrRegNarrow 1 (t.bv.setWidth 5) (n.bv.setWidth 5) (m.bv.setWidth 5))
    word_spec 0xFFE0FC00#32, 0x78606800#32
  · show ∃ w : Std.U32, _ = ok w ∧ decodeA64 w.bv = some
      (.ldrRegNarrow 2 (t.bv.setWidth 5) (n.bv.setWidth 5) (m.bv.setWidth 5))
    word_spec 0xFFE0FC00#32, 0xB8606800#32
  · rename_i h1 h2 h4
    simp only [ldrIdxInst, show ¬ size = 1#u8 from h1, show ¬ size = 2#u8 from h2,
      show ¬ size = 4#u8 from h4, ite_false]
    word_spec 0xFFE0FC00#32, 0xF8606800#32

end BeamcProofs.A64
