/- The mandatory F2 prefix and all address forms of the scalar MOVSD encoders. -/
import BeamcProofs.EncodeX86.FloatMemoryDecode

open Aeneas Aeneas.Std Result

namespace BeamcProofs.X86

open beamc_core BeamcProofs
open encode.x86_64 (X86Emitter)

private theorem sse_mem_emits (e : Em) (a x b : Std.U8) (off : Std.I32)
    (hk : kind false [0x0F#8, a.bv] = some (.modrm 0)) (h : e.buf.val.length + 10 ≤ U32.max) :
    ∃ bs, Emits (do
      let e' ← e.b 242#u8
      e'.op_mem false (Array.to_slice (Array.make 2#usize [15#u8, a])) x b off) e bs ∧
      bs.length ≤ 10 ∧
      decodeX86 (bs.map (·.bv)) =
        some ⟨0xF2#8, false, [0x0F#8, a.bv], x.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩ := by
  let headBytes := sseMemHead a x b
  have hrex := rexBytes_length false x 0#u8 b false
  have hpre : headBytes.length ≤ 4 := by simp [headBytes, sseMemHead]; omega
  let sib := sseMemSib b
  have hslen : sib.length ≤ 1 := by dsimp only [sib, sseMemSib]; split <;> simp
  have sb (e' : Em) (hm : e'.buf.val.length + 2 ≤ U32.max) (md : BitVec 8) :
      Emits (do
        let e'' ← e'.b ⟨modrmMem md x b⟩
        if b &&& 7#u8 = 4#u8 then e''.b 36#u8 else ok e'') e'
        ([⟨modrmMem md x b⟩] ++ sib) := by
    exact emits_bind (b_emits e' _ (by omega)) (fun e'' hb =>
      sib_emits e'' (b &&& 7#u8 = 4#u8) (by rw [hb]; simp; omega))
  have pre (k : Em → Result Em) (tail : List Std.U8)
      (ht : ∀ e' : Em, e'.buf.val.length ≤ e.buf.val.length + 4 → Emits (k e') e' tail) :
      Emits (do
        let e1 ← e.b 242#u8
        let e2 ← e1.rex false x 0#u8 b false
        let e3 ← e2.opcode (Array.to_slice (Array.make 2#usize [15#u8, a]))
        k e3) e (headBytes ++ tail) := by
    refine emits_congr (emits_bind (b_emits e _ (by omega)) (fun e1 h1 =>
      emits_bind (rex_emits e1 false x 0#u8 b false (by rw [h1]; simp; omega)) (fun e2 h2 =>
        emits_bind (opcode2_emits e2 15#u8 a (by rw [h2, h1]; simp; omega)) (fun e3 h3 =>
          ht e3 (by rw [h3, h2, h1]; simp; omega))))) ?_
    simp [headBytes, sseMemHead, List.append_assoc]
  have hbits (k : Std.U8) : (b &&& 7#u8 = k) ↔ b.bv &&& 7#8 = k.bv := by
    rw [u8_eq_bv]; simp only [UScalar.bv_and, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
  let decode_tail := decode_sse_mem_tail a x b off hk
  have m0 : ((⟨(x &&& 7#u8).bv <<< 3⟩ : Std.U8) ||| b &&& 7#u8) = ⟨modrmMem 0#8 x b⟩ := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val, UScalar.bv_or, UScalar.bv_and, modrmMem, BitVec.zero_or, U8.ofNat_bv,
      UScalarTy.U8_numBits_eq]
  have m1 : (64#u8 ||| (⟨(x &&& 7#u8).bv <<< 3⟩ : Std.U8) ||| b &&& 7#u8) =
      ⟨modrmMem 0x40#8 x b⟩ := by apply UScalar.eq_of_val_eq; rfl
  have m2 : (128#u8 ||| (⟨(x &&& 7#u8).bv <<< 3⟩ : Std.U8) ||| b &&& 7#u8) =
      ⟨modrmMem 0x80#8 x b⟩ := by apply UScalar.eq_of_val_eq; rfl
  have hz : (IScalar.cast .I64 off = 0#i64) ↔ off.val = 0 := by
    rw [← cast_i64_val off]
    constructor
    · intro he; rw [he]; rfl
    · intro hv; apply IScalar.eq_of_val_eq; exact hv
  have h8 (hf : fitsI8 off) : ∃ bs, Emits (do
      let e1 ← e.b 242#u8
      let e2 ← e1.rex false x 0#u8 b false
      let e3 ← e2.opcode (Array.to_slice (Array.make 2#usize [15#u8, a]))
      let e4 ← e3.b ⟨modrmMem 0x40#8 x b⟩
      let e5 ← if b &&& 7#u8 = 4#u8 then e4.b 36#u8 else ok e4
      e5.b (IScalar.hcast .U8 off)) e bs ∧ bs.length ≤ 10 ∧
      decodeX86 (bs.map (·.bv)) =
        some ⟨0xF2#8, false, [0x0F#8, a.bv], x.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩ := by
    let ds := [IScalar.hcast .U8 off]
    refine ⟨headBytes ++ ([⟨modrmMem 0x40#8 x b⟩] ++ sib) ++ ds, ?_, ?_, ?_⟩
    · rw [List.append_assoc]
      apply pre
      intro e3 he3
      rw [← Aeneas.Std.bind_assoc]
      exact emits_bind (sb e3 (by omega) 0x40#8) (fun e5 he5 =>
        b_emits e5 _ (by rw [he5]; simp only [List.length_append, List.length_singleton]; omega))
    · simp only [List.length_append, List.length_singleton, ds]; omega
    · exact decode_tail 0x40#8 ds (by decide)
        (Or.inr (Or.inl ⟨by rw [modrmMem_mod]; decide, _, rfl⟩)) (disp8_sext off hf)
  change ∃ bs, Emits (Aeneas.Std.bind (e.b 242#u8) (fun e' =>
    e'.op_mem false (Array.to_slice (Array.make 2#usize [15#u8, a])) x b off)) e bs ∧ _ ∧ _
  unfold X86Emitter.op_mem
  simp (disch := decide) only [ushl_lit, lift, bind_ok, fits_i8_spec, hz, m0, m1, m2]
  by_cases hzero : off.val = 0
  · simp only [hzero, ite_true]
    by_cases h5 : b &&& 7#u8 = 5#u8
    · have hn : (b &&& 7#u8 != 5#u8) = false := by rw [h5]; rfl
      have hf : fitsI8 off := by unfold fitsI8; omega
      simp only [hn, Bool.false_eq_true, ↓reduceIte, hf, decide_true]
      exact h8 hf
    · have hn : (b &&& 7#u8 != 5#u8) = true := bne_iff_ne.mpr h5
      simp only [hn, ↓reduceIte]
      refine ⟨headBytes ++ ([⟨modrmMem 0#8 x b⟩] ++ sib),
        pre _ _ (fun e' he' => sb e' (by omega) 0#8), ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · have h0 : off.bv = 0#32 := by
          apply BitVec.eq_of_toInt_eq
          exact hzero
        have hb5 : (b &&& 7#u8 = 5#u8) ↔ b.bv &&& 7#8 = 5#8 := hbits _
        have hno5 : ¬ (modrmMem 0#8 x b &&& 7#8 = 5#8) := by
          rw [modrmMem_low _ _ _ (by decide), ← hb5]
          exact h5
        have hd := decode_tail 0#8 [] (by decide)
          (Or.inl ⟨by rw [modrmMem_mod]; decide, hno5, rfl⟩) h0.symm
        simpa using hd
  · simp only [hzero, ite_false]
    by_cases hf : fitsI8 off
    · simp only [hf, decide_true, ↓reduceIte]
      exact h8 hf
    · simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte]
      let ds := le32 (IScalar.hcast .U32 off).bv
      refine ⟨headBytes ++ ([⟨modrmMem 0x80#8 x b⟩] ++ sib) ++ ds, ?_, ?_, ?_⟩
      · rw [List.append_assoc]
        apply pre
        intro e3 he3
        rw [← Aeneas.Std.bind_assoc]
        exact emits_bind (sb e3 (by omega) 0x80#8) (fun e5 he5 =>
          put_u32_emits e5 _ (by rw [he5]; simp only [List.length_append, List.length_singleton]; omega))
      · simp only [List.length_append, List.length_singleton, ds, le32, List.length_cons, List.length_nil]
        omega
      · apply decode_tail 0x80#8 ds (by decide) (Or.inr (Or.inr ⟨by rw [modrmMem_mod]; decide, _, _, _, _, rfl⟩))
        rw [show ds = le32 off.bv by simp only [ds, hcast_u32_bv]]
        exact le32val_le32 off.bv

theorem movsd_load_spec (e : Em) (x b : Std.U8) (off : Std.I32) (h : e.buf.val.length + 10 ≤ U32.max) :
    ∃ bs, Emits (X86Emitter.movsd_load e x b off) e bs ∧ bs.length ≤ 10 ∧
      decodeX86 (bs.map (·.bv)) =
        some ⟨0xF2, false, [0x0F, 0x10], x.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩ :=
  by
    obtain ⟨bs, hem, hlen, hdec⟩ := sse_mem_emits e 16#u8 x b off (by decide) h
    exact ⟨bs, by simpa only [X86Emitter.movsd_load, lift, bind_ok] using hem, hlen, hdec⟩

theorem movsd_store_spec (e : Em) (x b : Std.U8) (off : Std.I32) (h : e.buf.val.length + 10 ≤ U32.max) :
    ∃ bs, Emits (X86Emitter.movsd_store e x b off) e bs ∧ bs.length ≤ 10 ∧
      decodeX86 (bs.map (·.bv)) =
        some ⟨0xF2, false, [0x0F, 0x11], x.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩ :=
  by
    obtain ⟨bs, hem, hlen, hdec⟩ := sse_mem_emits e 17#u8 x b off (by decide) h
    exact ⟨bs, by simpa only [X86Emitter.movsd_store, lift, bind_ok] using hem, hlen, hdec⟩

end BeamcProofs.X86
