/- Byte swap and rotate encodings of the x86-64 emitter. -/
import BeamcProofs.EncodeX86.Emitter

open Aeneas Aeneas.Std Result

namespace BeamcProofs.X86

open beamc_core BeamcProofs

/-- `ROR r/m64, imm8` (`REX.W C1 /1 ib`), with the 64-bit count mask. -/
theorem ror_ri_spec (e : Em) (d amt : Std.U8) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.ror_ri e d amt) e bs ∧ bs.length = 4 ∧
      decodeX86 (bs.map (·.bv)) = some
        ⟨0, true, [0xC1], 1, some (.reg (d.bv.setWidth 4)), [(amt &&& 63#u8).bv]⟩ := by
  have hl := rexBytes_length true 1#u8 0#u8 d false
  unfold encode.x86_64.X86Emitter.ror_ri
  simp only [lift, bind_ok]
  refine ⟨_, emits_bind (op_rr1_emits e true 193#u8 1#u8 d false (by omega))
    (fun e' hp => b_emits e' (amt &&& 63#u8) (by rw [hp]; simp; omega)), ?_, ?_⟩
  · rw [rexBytes_w]; rfl
  · rw [rexBytes_w]
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, U8.ofNat_bv,
      UScalarTy.U8_numBits_eq]
    rw [show ∀ a b c v : BitVec 8, [a, b, c, v] = [a, b, c] ++ [v] from fun _ _ _ _ => rfl]
    rw [decode_rex_op_rr _ _ _ _ (by simp only [rexByte]; bitblast)
      (by simp only [modrmRR]; bitblast) (by decide) (by rw [List.length_singleton]; decide)]
    x86_fields

/-- `REX 0F C8+r` (`bswap` with a REX prefix). -/
theorem decode_rex_0f_plusR (rx c : BitVec 8) (hR : rx &&& 0xF0#8 = 0x40#8)
    (hC : c &&& 0xF8#8 = 0xC8#8) :
    decodeX86 [rx, 0x0F#8, c] = some ⟨0#8, (rx.setWidth 4).getLsbD 3, [0x0F#8, 0xC8#8],
      (rx.setWidth 4).extractLsb' 0 1 ++ c.extractLsb' 0 3, none, []⟩ := by
  simp only [decodeX86, kind]
  decode_with2 hR, hC
  simp [hC]

/-- `0F C8+r` (`bswap r32` of a low register, no REX). -/
theorem decode_0f_plusR (c : BitVec 8) (hC : c &&& 0xF8#8 = 0xC8#8) :
    decodeX86 [0x0F#8, c] = some ⟨0#8, false, [0x0F#8, 0xC8#8],
      0#1 ++ c.extractLsb' 0 3, none, []⟩ := by
  simp only [decodeX86, kind]
  decode_with hC
  simp [hC]

theorem rexByte_high (wide : Bool) (d : Std.U8) :
    rexByte wide 0#u8 0#u8 d &&& 0xF0#8 = 0x40#8 := by
  cases wide <;> simp only [rexByte, ↓reduceIte, Bool.false_eq_true] <;> bitblast

/-- `BSWAP r64` (`REX.W 0F C8+r`) or `BSWAP r32` (`[REX] 0F C8+r`). -/
theorem bswap_spec (e : Em) (d : Std.U8) (wide : Bool) (hd : d.val < 16)
    (h : e.buf.val.length + 3 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.bswap e d wide) e bs ∧ bs.length ≤ 3 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, wide, [0x0F, 0xC8], d.bv.setWidth 4, none, []⟩ := by
  have hl := rexBytes_length wide 0#u8 0#u8 d false
  have hlow : (d &&& 7#u8).val ≤ 7 := by
    rw [UScalar.val_and]; exact Nat.and_le_right
  obtain ⟨c, hc, hcv⟩ := uadd_ok (200#u8 : Std.U8) (d &&& 7#u8) (by scalar_tac)
  have hcb : U8.bv c = 0xC8#8 + (d.bv &&& 7#8) := by
    apply BitVec.eq_of_toNat_eq
    have e1 : (U8.bv c).toNat = 200 + (d &&& 7#u8).val := hcv
    have e2 : (d.bv &&& 7#8).toNat = (d &&& 7#u8).val := rfl
    rw [BitVec.toNat_add, e1, e2, show (0xC8#8 : BitVec 8).toNat = 200 from rfl]
    omega
  have hlo : d.bv &&& 7#8 = (d.bv.extractLsb' 0 3).setWidth 8 := by bitblast
  have hcx : U8.bv c = 0xC8#8 ||| (d.bv.extractLsb' 0 3).setWidth 8 := by
    rw [hcb, hlo]
    generalize d.bv.extractLsb' 0 3 = x
    revert x; decide
  have hC : U8.bv c &&& 0xF8#8 = 0xC8#8 := by rw [hcx]; bitblast
  have hd16 : d.bv = (d.bv.extractLsb' 0 4).setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    have : d.bv.toNat = d.val := rfl
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, this]
    omega
  refine ⟨rexBytes wide 0#u8 0#u8 d false ++ [15#u8, c], ?_, by simp; omega, ?_⟩
  · unfold encode.x86_64.X86Emitter.bswap
    simp only [lift, bind_ok, hc]
    exact emits_bind (rex_emits e wide 0#u8 0#u8 d false (by omega))
      (fun e1 he1 => opcode2_emits e1 15#u8 c (by rw [he1]; simp; omega))
  · unfold rexBytes
    split
    · rename_i hr
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, U8.ofNat_bv,
        UScalarTy.U8_numBits_eq]
      rw [decode_rex_0f_plusR _ _ (rexByte_high wide d) hC]
      simp only [Option.some.injEq, Inst.mk.injEq]
      refine ⟨rfl, ?_, rfl, ?_, trivial, trivial⟩
      · cases wide <;> simp [rexByte]
      · rw [hcx]
        simp only [rexByte]
        rw [hd16]
        generalize d.bv.extractLsb' 0 4 = x
        cases wide <;> revert x <;> decide
    · rename_i hr
      simp only [not_or, not_not, Bool.not_eq_true] at hr
      obtain ⟨hr, -⟩ := hr
      simp only [List.nil_append, List.map_cons, List.map_nil]
      show decodeX86 [0x0F#8, U8.bv c] = _
      rw [decode_0f_plusR _ hC]
      have hw : wide = false := by
        cases wide
        · rfl
        · exfalso
          have := congrArg (·.getLsbD 3) hr
          simp [rexByte] at this
      have h3 : d.bv.getLsbD 3 = false := by
        have := congrArg (·.getLsbD 0) hr
        simp [rexByte] at this
        simpa [BitVec.getLsbD_eq_getElem] using this.2
      have h8 : d.val < 8 := by
        have e : d.bv.getLsbD 3 = decide (d.val / 2 ^ 3 % 2 = 1) := by
          rw [← Nat.testBit_eq_decide_div_mod_eq]; rfl
        rw [e] at h3
        simp only [decide_eq_false_iff_not] at h3
        omega
      have hd8 : d.bv = (d.bv.extractLsb' 0 3).setWidth 8 := by
        apply BitVec.eq_of_toNat_eq
        have : d.bv.toNat = d.val := rfl
        simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, this]
        omega
      subst hw
      simp only [Option.some.injEq, Inst.mk.injEq]
      refine ⟨rfl, trivial, rfl, ?_, trivial, trivial⟩
      rw [hcx]
      conv_rhs => rw [hd8]
      generalize d.bv.extractLsb' 0 3 = x
      revert x; decide

end BeamcProofs.X86
