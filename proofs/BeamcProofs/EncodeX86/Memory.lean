/- All ModR/M and SIB forms of the x86-64 memory emitter. -/
import BeamcProofs.EncodeX86.ModRM
import BeamcProofs.EncodeX86.DecodeWords

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.X86

open beamc_core BeamcProofs

theorem sib_emits (e : Em) (c : Prop) [Decidable c] (h : e.buf.val.length + 1 ≤ U32.max) :
    Emits (if c then encode.x86_64.X86Emitter.b e 36#u8 else ok e) e (if c then [36#u8] else []) := by
  split
  · exact b_emits e _ h
  · exact emits_ok e

theorem u8_eq_bv {x y : Std.U8} : x = y ↔ x.bv = y.bv := UScalar.eq_equiv_bv_eq x y

theorem op_mem_spec (e : Em) (a reg base : Std.U8) (disp : Std.I32)
    (hop : a.bv &&& 0xFF#8 ≠ 0x0F#8) (hk : kind true [a.bv] = some (.modrm 0))
    (h : e.buf.val.length + 11 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.op_mem e true (Array.to_slice (Array.make 1#usize [a]))
      reg base disp) e bs ∧ bs.length ≤ 8 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [a.bv], reg.bv.setWidth 4,
        some (.mem (base.bv.setWidth 4) disp.bv), []⟩ := by
  have hl := rexBytes_length true reg 0#u8 base false
  unfold encode.x86_64.X86Emitter.op_mem
  simp (disch := decide) only [ushl_lit, lift, bind_ok, fits_i8_spec]
  have hrex : ∀ e1 : Em, e1.buf.val = e.buf.val ++ rexBytes true reg 0#u8 base false →
      e1.buf.val.length ≤ e.buf.val.length + 1 := by
    intro e1 he1; rw [he1]; simp; omega
  -- facts about the low base bits
  have b4 : (base &&& 7#u8 = 4#u8) ↔ base.bv &&& 7#8 = 4#8 := by
    rw [u8_eq_bv]; simp only [UScalar.bv_and, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
  have b5 : (base &&& 7#u8 = 5#u8) ↔ base.bv &&& 7#8 = 5#8 := by
    rw [u8_eq_bv]; simp only [UScalar.bv_and, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
  have m0 : ((⟨(reg &&& 7#u8).bv <<< 3⟩ : Std.U8) ||| base &&& 7#u8) = ⟨modrmMem 0#8 reg base⟩ := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val, UScalar.bv_or, UScalar.bv_and, modrmMem, BitVec.zero_or, U8.ofNat_bv,
      UScalarTy.U8_numBits_eq]
  have m1 : (64#u8 ||| (⟨(reg &&& 7#u8).bv <<< 3⟩ : Std.U8) ||| base &&& 7#u8) =
      ⟨modrmMem 0x40#8 reg base⟩ := by
    apply UScalar.eq_of_val_eq; rfl
  have m2 : (128#u8 ||| (⟨(reg &&& 7#u8).bv <<< 3⟩ : Std.U8) ||| base &&& 7#u8) =
      ⟨modrmMem 0x80#8 reg base⟩ := by
    apply UScalar.eq_of_val_eq; rfl
  have l0 := modrmMem_low 0#8 reg base (by decide)
  have l1 := modrmMem_low 0x40#8 reg base (by decide)
  have l2 := modrmMem_low 0x80#8 reg base (by decide)
  have d0 := modrmMem_mod 0#8 reg base
  have d1 := modrmMem_mod 0x40#8 reg base
  have d2 := modrmMem_mod 0x80#8 reg base
  simp only [BitVec.reduceAnd] at d0 d1 d2
  have hbase := modrmMem_base reg base
  have hreg := modrmMem_reg reg base
  have hR : rexByte true reg 0#u8 base &&& 0xF8#8 = 0x48#8 := by simp only [rexByte]; bitblast
  have hrexw := rexBytes_w reg 0#u8 base false
  -- generic emission of `rex; opcode; tail`
  have pre : ∀ (k : Em → Result Em) (tail : List Std.U8),
      (∀ e2 : Em, e2.buf.val.length ≤ e.buf.val.length + 2 → Emits (k e2) e2 tail) →
      Emits (do
          let self1 ← encode.x86_64.X86Emitter.rex e true reg 0#u8 base false
          let self2 ← self1.opcode (Array.to_slice (Array.make 1#usize [a]))
          k self2) e ([⟨rexByte true reg 0#u8 base⟩] ++ ([a] ++ tail)) := by
    intro k tail hk2
    rw [← hrexw]
    refine emits_bind (rex_emits e true reg 0#u8 base false (by omega)) (fun e1 he1 => ?_)
    refine emits_bind (opcode1_emits e1 a (by rw [he1]; simp; omega)) (fun e2 he2 => ?_)
    exact hk2 e2 (by rw [he2, he1]; simp; omega)
  by_cases hdz : disp.val = 0
  · have hd0 : IScalar.cast .I64 disp = 0#i64 := by
      apply IScalar.eq_of_val_eq; rw [cast_i64_val, hdz]; rfl
    have hdbv : disp.bv = 0#32 := by
      apply BitVec.eq_of_toInt_eq; have : disp.val = disp.bv.toInt := rfl; rw [← this, hdz]; rfl
    have hf0 : fitsI8 disp := by unfold fitsI8; omega
    by_cases h5 : base &&& 7#u8 = 5#u8
    · -- `rbp`/`r13`: forced `[base + disp8 0]`
      have h4 : ¬ (base &&& 7#u8 = 4#u8) := by rw [h5]; decide
      have hne : (base &&& 7#u8 != 5#u8) = false := by rw [h5]; rfl
      simp only [hd0, ite_true, hne, Bool.false_eq_true, ite_false, hf0, decide_true, h4, m1,
        bind_ok]
      refine ⟨_, pre _ ([⟨modrmMem 0x40#8 reg base⟩] ++ [IScalar.hcast .U8 disp]) (fun e2 he2 =>
        emits_bind (b_emits e2 _ (by omega)) (fun e3 he3 =>
          b_emits e3 _ (by rw [he3]; simp; omega))), by simp, ?_⟩
      simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append,
          List.cons_append, List.nil_append, List.append_nil, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
      have key := decode_rex_op_mem_any _ a.bv (modrmMem 0x40#8 reg base) []
        [U8.bv (IScalar.hcast .U8 disp)] hR hop hk
        (Or.inr ⟨by rw [l1, ← b4.not]; exact h4, rfl⟩) (Or.inr (Or.inl ⟨d1, _, rfl⟩))
      simp only [List.cons_append, List.nil_append, List.append_nil] at key
      rw [key]; simp only [dispVal]; rw [disp8_sext disp hf0, hbase _ (by decide), hreg _ (by decide)]
      rfl
    · have hne : (base &&& 7#u8 != 5#u8) = true := bne_iff_ne.mpr h5
      simp only [hd0, ite_true, hne, m0]
      have hm5 : ¬ (modrmMem 0#8 reg base &&& 0x07#8 = 0x05#8) := by rw [l0, ← b5.not]; exact h5
      by_cases h4 : base &&& 7#u8 = 4#u8
      · simp only [h4, ite_true]
        refine ⟨_, pre _ ([⟨modrmMem 0#8 reg base⟩] ++ [36#u8]) (fun e2 he2 =>
          emits_bind (b_emits e2 _ (by omega)) (fun e3 he3 =>
            b_emits e3 _ (by rw [he3]; simp; omega))), by simp, ?_⟩
        simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append,
          List.cons_append, List.nil_append, List.append_nil, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
        have key := decode_rex_op_mem_any _ a.bv (modrmMem 0#8 reg base) [36#8] [] hR hop hk
          (Or.inl ⟨by rw [l0, ← b4]; exact h4, rfl⟩) (Or.inl ⟨d0, hm5, rfl⟩)
        simp only [List.cons_append, List.nil_append, List.append_nil] at key
        rw [key]; simp only [dispVal]; rw [hdbv, hbase _ (by decide), hreg _ (by decide)]
        rfl
      · simp only [h4, ite_false, bind_ok]
        refine ⟨_, pre _ [⟨modrmMem 0#8 reg base⟩] (fun e2 he2 =>
          emits_congr (emits_bind (b_emits e2 _ (by omega)) (fun e3 _ => emits_ok e3))
            (List.append_nil _)), by simp, ?_⟩
        simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append,
          List.cons_append, List.nil_append, List.append_nil, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
        have key := decode_rex_op_mem_any _ a.bv (modrmMem 0#8 reg base) [] [] hR hop hk
          (Or.inr ⟨by rw [l0, ← b4.not]; exact h4, rfl⟩) (Or.inl ⟨d0, hm5, rfl⟩)
        simp only [List.cons_append, List.nil_append, List.append_nil] at key
        rw [key]; simp only [dispVal]; rw [hdbv, hbase _ (by decide), hreg _ (by decide)]
        rfl
  · have hd0 : ¬ (IScalar.cast .I64 disp = 0#i64) := by
      intro hc; apply hdz; rw [← cast_i64_val, hc]; rfl
    simp only [hd0, ite_false]
    by_cases hf : fitsI8 disp
    · simp only [hf, decide_true, ite_true, m1]
      by_cases h4 : base &&& 7#u8 = 4#u8
      · simp only [h4, ite_true]
        refine ⟨_, pre _ ([⟨modrmMem 0x40#8 reg base⟩] ++ ([36#u8] ++ [IScalar.hcast .U8 disp]))
          (fun e2 he2 => emits_bind (b_emits e2 _ (by omega)) (fun e3 he3 =>
            emits_bind (b_emits e3 _ (by rw [he3]; simp; omega)) (fun e4 he4 =>
              b_emits e4 _ (by rw [he4, he3]; simp; omega)))), by simp, ?_⟩
        simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append,
          List.cons_append, List.nil_append, List.append_nil, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
        have key := decode_rex_op_mem_any _ a.bv (modrmMem 0x40#8 reg base) [36#8]
          [U8.bv (IScalar.hcast .U8 disp)] hR hop hk
          (Or.inl ⟨by rw [l1, ← b4]; exact h4, rfl⟩) (Or.inr (Or.inl ⟨d1, _, rfl⟩))
        simp only [List.cons_append, List.nil_append, List.append_nil] at key
        rw [key]; simp only [dispVal]; rw [disp8_sext disp hf, hbase _ (by decide), hreg _ (by decide)]
        rfl
      · simp only [h4, ite_false, bind_ok]
        refine ⟨_, pre _ ([⟨modrmMem 0x40#8 reg base⟩] ++ [IScalar.hcast .U8 disp])
          (fun e2 he2 => emits_bind (b_emits e2 _ (by omega)) (fun e3 he3 =>
            b_emits e3 _ (by rw [he3]; simp; omega))), by simp, ?_⟩
        simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append,
          List.cons_append, List.nil_append, List.append_nil, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
        have key := decode_rex_op_mem_any _ a.bv (modrmMem 0x40#8 reg base) []
          [U8.bv (IScalar.hcast .U8 disp)] hR hop hk
          (Or.inr ⟨by rw [l1, ← b4.not]; exact h4, rfl⟩) (Or.inr (Or.inl ⟨d1, _, rfl⟩))
        simp only [List.cons_append, List.nil_append, List.append_nil] at key
        rw [key]; simp only [dispVal]; rw [disp8_sext disp hf, hbase _ (by decide), hreg _ (by decide)]
        rfl
    · simp only [hf, decide_false, Bool.false_eq_true, ite_false, m2]
      by_cases h4 : base &&& 7#u8 = 4#u8
      · simp only [h4, ite_true]
        refine ⟨_, pre _ ([⟨modrmMem 0x80#8 reg base⟩] ++ ([36#u8] ++ le32 (U32.bv (IScalar.hcast .U32 disp))))
          (fun e2 he2 => emits_bind (b_emits e2 _ (by omega)) (fun e3 he3 =>
            emits_bind (b_emits e3 _ (by rw [he3]; simp; omega)) (fun e4 he4 =>
              put_u32_emits e4 _ (by rw [he4, he3]; simp; omega)))), by simp [le32], ?_⟩
        simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append,
          List.cons_append, List.nil_append, List.append_nil, U8.ofNat_bv, UScalarTy.U8_numBits_eq, le32]
        have key := decode_rex_op_mem_any _ a.bv (modrmMem 0x80#8 reg base) [36#8]
          [(U32.bv (IScalar.hcast .U32 disp)).setWidth 8, ((U32.bv (IScalar.hcast .U32 disp)) >>> 8).setWidth 8, ((U32.bv (IScalar.hcast .U32 disp)) >>> 16).setWidth 8, ((U32.bv (IScalar.hcast .U32 disp)) >>> 24).setWidth 8] hR hop hk
          (Or.inl ⟨by rw [l2, ← b4]; exact h4, rfl⟩) (Or.inr (Or.inr ⟨d2, _, _, _, _, rfl⟩))
        simp only [List.cons_append, List.nil_append, List.append_nil] at key
        rw [key, hbase _ (by decide), hreg _ (by decide)]
        simp only [dispVal, hcast_u32_bv, Option.some.injEq, Inst.mk.injEq, RM.mem.injEq,
          true_and, and_true]
        exact ⟨rfl, le32val_le32 disp.bv⟩
      · simp only [h4, ite_false, bind_ok]
        refine ⟨_, pre _ ([⟨modrmMem 0x80#8 reg base⟩] ++ le32 (U32.bv (IScalar.hcast .U32 disp)))
          (fun e2 he2 => emits_bind (b_emits e2 _ (by omega)) (fun e3 he3 =>
            put_u32_emits e3 _ (by rw [he3]; simp; omega))), by simp [le32], ?_⟩
        simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append,
          List.cons_append, List.nil_append, List.append_nil, U8.ofNat_bv, UScalarTy.U8_numBits_eq, le32]
        have key := decode_rex_op_mem_any _ a.bv (modrmMem 0x80#8 reg base) []
          [(U32.bv (IScalar.hcast .U32 disp)).setWidth 8, ((U32.bv (IScalar.hcast .U32 disp)) >>> 8).setWidth 8, ((U32.bv (IScalar.hcast .U32 disp)) >>> 16).setWidth 8, ((U32.bv (IScalar.hcast .U32 disp)) >>> 24).setWidth 8] hR hop hk
          (Or.inr ⟨by rw [l2, ← b4.not]; exact h4, rfl⟩) (Or.inr (Or.inr ⟨d2, _, _, _, _, rfl⟩))
        simp only [List.cons_append, List.nil_append, List.append_nil] at key
        rw [key, hbase _ (by decide), hreg _ (by decide)]
        simp only [dispVal, hcast_u32_bv, Option.some.injEq, Inst.mk.injEq, RM.mem.injEq,
          true_and, and_true]
        exact ⟨rfl, le32val_le32 disp.bv⟩

/-- `load dst, [base + disp]` for every base register and displacement: `REX.W 8B /r`. -/
theorem load_full_spec (e : Em) (dst base : Std.U8) (disp : Std.I32)
    (h : e.buf.val.length + 11 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.load e dst base disp) e bs ∧ bs.length ≤ 8 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x8B], dst.bv.setWidth 4,
        some (.mem (base.bv.setWidth 4) disp.bv), []⟩ := by
  unfold encode.x86_64.X86Emitter.load
  simp only [lift, bind_ok]
  exact op_mem_spec e 139#u8 dst base disp (by decide) (by decide) h

/-- `store src, [base + disp]` for every base register and displacement: `REX.W 89 /r`. -/
theorem store_full_spec (e : Em) (src base : Std.U8) (disp : Std.I32)
    (h : e.buf.val.length + 11 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.store e src base disp) e bs ∧ bs.length ≤ 8 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x89], src.bv.setWidth 4,
        some (.mem (base.bv.setWidth 4) disp.bv), []⟩ := by
  unfold encode.x86_64.X86Emitter.store
  simp only [lift, bind_ok]
  exact op_mem_spec e 137#u8 src base disp (by decide) (by decide) h

/-- `lea dst, [base + disp]` for every base register and displacement: `REX.W 8D /r`. -/
theorem lea_full_spec (e : Em) (dst base : Std.U8) (disp : Std.I32)
    (h : e.buf.val.length + 11 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.lea e dst base disp) e bs ∧ bs.length ≤ 8 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x8D], dst.bv.setWidth 4,
        some (.mem (base.bv.setWidth 4) disp.bv), []⟩ := by
  unfold encode.x86_64.X86Emitter.lea
  simp only [lift, bind_ok]
  exact op_mem_spec e 141#u8 dst base disp (by decide) (by decide) h

end BeamcProofs.X86
