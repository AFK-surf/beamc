/- Register-direct 0F opcodes with optional REX and no mandatory prefix. -/
import BeamcProofs.EncodeX86.Emitter

open Aeneas Aeneas.Std Result

namespace BeamcProofs.X86

open beamc_core BeamcProofs

def rr2Bytes (w : Bool) (op reg rm : Std.U8) (force : Bool) : List Std.U8 :=
  rexBytes w reg 0#u8 rm force ++ [15#u8, op, ⟨modrmRR reg rm⟩]

theorem rr2Bytes_bound (w : Bool) (op reg rm : Std.U8) (force : Bool) :
    (rr2Bytes w op reg rm force).length ≤ 4 := by
  have := rexBytes_length w reg 0#u8 rm force
  simp [rr2Bytes]
  omega

theorem rr2Bytes_force (w : Bool) (op reg rm : Std.U8) :
    (rr2Bytes w op reg rm true).length = 4 := by
  simp [rr2Bytes, rexBytes]

private theorem decode_rr2_rex (rx op m : BitVec 8)
    (hR : rx &&& 0xF0#8 = 0x40#8) (hM : m &&& 0xC0#8 = 0xC0#8)
    (hk : ∀ w, kind w [0x0F#8, op] = some (.modrm 0)) :
    decodeX86 [rx, 0x0F#8, op, m] = some ⟨0, (rx.setWidth 4).getLsbD 3, [0x0F#8, op],
      (rx.setWidth 4).extractLsb' 2 1 ++ m.extractLsb' 3 3,
      some (.reg ((rx.setWidth 4).extractLsb' 0 1 ++ m.extractLsb' 0 3)), []⟩ := by
  have hp : ¬ (rx &&& 0xFF#8 = 0x66#8 ∨ rx &&& 0xFF#8 = 0xF2#8 ∨ rx &&& 0xFF#8 = 0xF3#8) := by
    intro hbad
    simp only [show (0xFF#8 : BitVec 8) = BitVec.allOnes 8 from rfl, BitVec.and_allOnes] at hbad
    rcases hbad with rfl | rfl | rfl <;> exact absurd hR (by decide)
  simp (config := {decide := true}) only [decodeX86, hp, ite_true, ite_false, hR, hk, modrm, hM]
  simp

private theorem decode_rr2_norex (op m : BitVec 8) (hM : m &&& 0xC0#8 = 0xC0#8)
    (hk : ∀ w, kind w [0x0F#8, op] = some (.modrm 0)) :
    decodeX86 [0x0F#8, op, m] = some ⟨0, false, [0x0F#8, op],
      0#1 ++ m.extractLsb' 3 3, some (.reg (0#1 ++ m.extractLsb' 0 3)), []⟩ := by
  simp (config := {decide := true}) only [decodeX86, ite_true, ite_false, hk, modrm, hM]
  simp

theorem rr2_bytes_decode (w : Bool) (op reg rm : Std.U8) (force : Bool)
    (hk : ∀ w, kind w [0x0F#8, op.bv] = some (.modrm 0)) :
    decodeX86 ((rr2Bytes w op reg rm force).map (·.bv)) =
      some ⟨0, w, [0x0F, op.bv], reg.bv.setWidth 4, some (.reg (rm.bv.setWidth 4)), []⟩ := by
  unfold rr2Bytes rexBytes
  split
  · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, U8.ofNat_bv,
      UScalarTy.U8_numBits_eq]
    rw [decode_rr2_rex _ _ _ (by simp only [rexByte]; cases w <;> bitblast)
      (by simp only [modrmRR]; bitblast) hk]
    cases w <;> x86_fields
  · rename_i hr
    have h := not_or.mp hr
    have heq := Decidable.not_not.mp h.1
    have b3 := congrArg (·.getLsbD 3) heq
    have b2 := congrArg (·.getLsbD 2) heq
    have b0 := congrArg (·.getLsbD 0) heq
    simp only [rexByte] at b3 b2 b0
    have hw : w = false := by cases w <;> simp_all [BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    subst w
    simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight] at b2 b0
    simp only [List.map_cons, List.map_nil, List.nil_append, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
    rw [decode_rr2_norex _ _ (by simp only [modrmRR]; bitblast) hk]
    x86_fields

end BeamcProofs.X86
