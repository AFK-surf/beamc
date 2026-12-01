/- The mandatory F2 prefix and ModR/M address decoding for scalar MOVSD. -/
import BeamcProofs.EncodeX86.Memory

open Aeneas Aeneas.Std Result

namespace BeamcProofs.X86

open beamc_core BeamcProofs
open encode.x86_64 (X86Emitter)

private theorem decode_sse_mem (op : BitVec 8) (x b : Std.U8) (tail : List (BitVec 8))
    (hk : kind false [0x0F#8, op] = some (.modrm 0))
    (hm : modrm ((rexByte false x 0#u8 b).setWidth 4) tail =
      some (x.bv.setWidth 4, .mem (b.bv.setWidth 4) (d : BitVec 32), [])) :
    decodeX86 ([0xF2#8] ++ (rexBytes false x 0#u8 b false).map (·.bv) ++ [0x0F#8, op] ++ tail) =
      some ⟨0xF2#8, false, [0x0F#8, op], x.bv.setWidth 4, some (.mem (b.bv.setWidth 4) d), []⟩ := by
  unfold rexBytes
  by_cases hrex : rexByte false x 0#u8 b ≠ 0x40#8
  · have hhead : rexByte false x 0#u8 b &&& 0xF0#8 = 0x40#8 := by simp only [rexByte]; bitblast
    have hwide : ((rexByte false x 0#u8 b).setWidth 4).getLsbD 3 = false := by
      simp [rexByte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
    simp only [Bool.false_eq_true, or_false, ite_eq_left hrex, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    simp (config := {decide := true}) only [decodeX86, hhead, hwide, hk, hm, ↓reduceIte]
  · have heq := Decidable.not_not.mp hrex
    have hm0 : modrm 0#4 tail =
        some (x.bv.setWidth 4, .mem (b.bv.setWidth 4) d, []) := by
      rw [heq] at hm
      exact hm
    simp only [hrex, Bool.false_eq_true, or_false, ite_false, List.map_nil, List.cons_append, List.nil_append]
    have hz : (0#4).getLsbD 3 = false := rfl
    simp (config := {decide := true}) only [decodeX86, ↓reduceIte, hz, hk, hm0]

private theorem modrm_mem_suffix (rex : BitVec 4) (m : BitVec 8) (sib disp : List (BitVec 8))
    (hX : rex.getLsbD 1 = false)
    (hsib : (m &&& 0x07#8 = 0x04#8 ∧ sib = [0x24#8]) ∨
      (¬ (m &&& 0x07#8 = 0x04#8) ∧ sib = []))
    (hM : (m &&& 0xC0#8 = 0x00#8 ∧ ¬ (m &&& 0x07#8 = 0x05#8) ∧ disp = []) ∨
      (m &&& 0xC0#8 = 0x40#8 ∧ ∃ d, disp = [d]) ∨
      (m &&& 0xC0#8 = 0x80#8 ∧ ∃ d0 d1 d2 d3, disp = [d0, d1, d2, d3])) :
    modrm rex (m :: (sib ++ disp)) =
      some (rex.extractLsb' 2 1 ++ m.extractLsb' 3 3,
        .mem (rex.extractLsb' 0 1 ++ m.extractLsb' 0 3) (dispVal disp), []) := by
  have h4 (h : m &&& 0x07#8 = 0x04#8) : m.extractLsb' 0 3 = 4#3 := by
    rw [show m.extractLsb' 0 3 = (m &&& 0x07#8).extractLsb' 0 3 by bitblast, h]; rfl
  have h5ne (h : ¬ (m &&& 0x07#8 = 0x05#8)) : m.extractLsb' 0 3 ≠ 5#3 := by
    intro heq; apply h
    have h0 : m[0] = true := by simpa [BitVec.getLsbD_extractLsb', BitVec.getLsbD_eq_getElem] using congrArg (·.getLsbD 0) heq
    have h1 : m[1] = false := by simpa [BitVec.getLsbD_extractLsb', BitVec.getLsbD_eq_getElem] using congrArg (·.getLsbD 1) heq
    have h2 : m[2] = true := by simpa [BitVec.getLsbD_extractLsb', BitVec.getLsbD_eq_getElem] using congrArg (·.getLsbD 2) heq
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    interval_cases j <;> simp [BitVec.getLsbD_eq_getElem, h0, h1, h2]
  rcases hsib with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;>
  rcases hM with ⟨hM, h5, rfl⟩ | ⟨hM, d, rfl⟩ | ⟨hM, d0, d1, d2, d3, rfl⟩
  all_goals
    simp only [modrm, hX, Bool.not_false, List.cons_append, List.nil_append, List.append_nil]
    decode_with hM
    try simp only [maskRest, h5, ite_false]
    (simp (config := {decide := true}) [dispVal, maskRest, hs, h4]; try exact h5ne h5)

private theorem rex_fields (x b : Std.U8) :
    ((rexByte false x 0#u8 b).setWidth 4).extractLsb' 2 1 =
      ((rexByte true x 0#u8 b).setWidth 4).extractLsb' 2 1 ∧
    ((rexByte false x 0#u8 b).setWidth 4).extractLsb' 0 1 =
      ((rexByte true x 0#u8 b).setWidth 4).extractLsb' 0 1 := by
  constructor <;> simp only [rexByte] <;> bitblast

private theorem mem_fields (x b : Std.U8) (md : BitVec 8) (h : md &&& 0x3F#8 = 0) :
    ((rexByte false x 0#u8 b).setWidth 4).extractLsb' 2 1 ++ (modrmMem md x b).extractLsb' 3 3 =
      x.bv.setWidth 4 ∧
    ((rexByte false x 0#u8 b).setWidth 4).extractLsb' 0 1 ++ (modrmMem md x b).extractLsb' 0 3 =
      b.bv.setWidth 4 := by
  obtain ⟨h1, h2⟩ := rex_fields x b
  rw [h1, h2]
  exact ⟨modrmMem_reg x b md h, modrmMem_base x b md h⟩

def sseMemHead (a x b : Std.U8) : List Std.U8 :=
  [242#u8] ++ rexBytes false x 0#u8 b false ++ [15#u8, a]

def sseMemSib (b : Std.U8) : List Std.U8 :=
  if b &&& 7#u8 = 4#u8 then [36#u8] else []

theorem decode_sse_mem_tail (a x b : Std.U8) (off : Std.I32)
    (hk : kind false [0x0F#8, a.bv] = some (.modrm 0)) (md : BitVec 8) (ds : List Std.U8) (hmd : md &&& 0x3F#8 = 0)
    (hmode : (modrmMem md x b &&& 0xC0#8 = 0x00#8 ∧
        ¬ (modrmMem md x b &&& 0x07#8 = 0x05#8) ∧ ds = []) ∨
      (modrmMem md x b &&& 0xC0#8 = 0x40#8 ∧ ∃ d, ds = [d]) ∨
      (modrmMem md x b &&& 0xC0#8 = 0x80#8 ∧ ∃ d0 d1 d2 d3, ds = [d0, d1, d2, d3]))
    (hdisp : dispVal (ds.map (·.bv)) = off.bv) :
    decodeX86 ((sseMemHead a x b ++ ([⟨modrmMem md x b⟩] ++ sseMemSib b) ++ ds : List Std.U8).map (·.bv)) =
      some ⟨0xF2#8, false, [0x0F#8, a.bv], x.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩ := by
  have hbits (k : Std.U8) : (b &&& 7#u8 = k) ↔ b.bv &&& 7#8 = k.bv := by
    rw [u8_eq_bv]; simp only [UScalar.bv_and, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
  have hsib : (modrmMem md x b &&& 7#8 = 4#8 ∧ (sseMemSib b).map (·.bv) = [36#8]) ∨
      (¬ (modrmMem md x b &&& 7#8 = 4#8) ∧ (sseMemSib b).map (·.bv) = []) := by
    have h4 : (b &&& 7#u8 = 4#u8) ↔ b.bv &&& 7#8 = 4#8 := hbits _
    rw [modrmMem_low _ _ _ hmd, ← h4]
    by_cases hs : b &&& 7#u8 = 4#u8
    · left; simp [sseMemSib, hs]
    · right; simp [sseMemSib, hs]
  have hm : (modrmMem md x b &&& 0xC0#8 = 0x00#8 ∧
        ¬ (modrmMem md x b &&& 0x07#8 = 0x05#8) ∧ ds.map (·.bv) = []) ∨
      (modrmMem md x b &&& 0xC0#8 = 0x40#8 ∧ ∃ d, ds.map (·.bv) = [d]) ∨
      (modrmMem md x b &&& 0xC0#8 = 0x80#8 ∧ ∃ d0 d1 d2 d3, ds.map (·.bv) = [d0, d1, d2, d3]) := by
    rcases hmode with ⟨h, h5, rfl⟩ | ⟨h, d, rfl⟩ | ⟨h, d0, d1, d2, d3, rfl⟩
    · exact Or.inl ⟨h, h5, rfl⟩
    · exact Or.inr (Or.inl ⟨h, d.bv, rfl⟩)
    · exact Or.inr (Or.inr ⟨h, d0.bv, d1.bv, d2.bv, d3.bv, rfl⟩)
  obtain ⟨hreg, hbase⟩ := mem_fields x b md hmd
  have hX : ((rexByte false x 0#u8 b).setWidth 4).getLsbD 1 = false := by
    simp [rexByte]
  have htail := modrm_mem_suffix ((rexByte false x 0#u8 b).setWidth 4) _ _ _ hX hsib hm
  rw [hreg, hbase, hdisp] at htail
  have hbyte : (⟨modrmMem md x b⟩ : Std.U8).bv = modrmMem md x b := rfl
  simpa only [sseMemHead, hbyte, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    U8.ofNat_bv, UScalarTy.U8_numBits_eq, List.append_assoc] using
    decode_sse_mem a.bv x b (modrmMem md x b :: ((sseMemSib b).map (·.bv) ++ ds.map (·.bv))) hk htail

end BeamcProofs.X86
