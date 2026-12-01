/-
x86-64 emitter completion: every memory-operand form of `op_mem` (`[base]`, `[base+disp8]`,
`[base+disp32]`, with and without the `rsp`/`r12` SIB byte, and the forced `disp8 = 0` of
`rbp`/`r13`), hence `load` / `store` / `lea` for all bases and displacements, and `mov_ri` in its
three encodings with the value it loads.
-/
import BeamcProofs.EncodeX86.Emitter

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

/-- The ModR/M byte `mod | reg | base` computed by `op_mem`, as a bit-vector. -/
def modrmMem (md : BitVec 8) (reg base : Std.U8) : BitVec 8 :=
  md ||| (reg.bv &&& 7#8) <<< 3 ||| (base.bv &&& 7#8)

theorem modrmMem_low (md : BitVec 8) (reg base : Std.U8) (hmd : md &&& 0x3F#8 = 0#8) :
    modrmMem md reg base &&& 0x07#8 = base.bv &&& 7#8 := by
  have : ∀ i : Nat, (hi : i < 6) → md[i] = false := by
    intro i hi
    have := congrArg (·[i]) hmd
    simp only [BitVec.getElem_and] at this
    interval_cases i <;> simp_all
  unfold modrmMem; bitblast

theorem modrmMem_mod (md : BitVec 8) (reg base : Std.U8) :
    modrmMem md reg base &&& 0xC0#8 = md &&& 0xC0#8 := by
  unfold modrmMem; bitblast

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
  have hbase : ∀ md : BitVec 8, md &&& 0x3F#8 = 0#8 →
      ((rexByte true reg 0#u8 base).setWidth 4).extractLsb' 0 1 ++
      (modrmMem md reg base).extractLsb' 0 3 = base.bv.setWidth 4 := by
    intro md hmd
    have hb : ∀ i : Nat, (hi : i < 6) → md[i] = false := by
      intro i hi
      have := congrArg (·[i]) hmd
      simp only [BitVec.getElem_and] at this
      interval_cases i <;> simp_all
    simp only [rexByte, modrmMem, ite_true]; bitblast
  have hreg : ∀ md : BitVec 8, md &&& 0x3F#8 = 0#8 →
      ((rexByte true reg 0#u8 base).setWidth 4).extractLsb' 2 1 ++
      (modrmMem md reg base).extractLsb' 3 3 = reg.bv.setWidth 4 := by
    intro md hmd
    have hb : ∀ i : Nat, (hi : i < 6) → md[i] = false := by
      intro i hi
      have := congrArg (·[i]) hmd
      simp only [BitVec.getElem_and] at this
      interval_cases i <;> simp_all
    simp only [rexByte, modrmMem, ite_true]; bitblast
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
      try rfl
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
        try rfl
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
        try rfl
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
        try rfl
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
        try rfl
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
        try rfl
        simp only [dispVal, le32val, hcast_u32_bv]
        simp only [Option.some.injEq, Inst.mk.injEq, RM.mem.injEq, true_and, and_true]
        exact ⟨rfl, by bitblast⟩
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
        try rfl
        simp only [dispVal, le32val, hcast_u32_bv]
        simp only [Option.some.injEq, Inst.mk.injEq, RM.mem.injEq, true_and, and_true]
        exact ⟨rfl, by bitblast⟩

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

/-! ### `mov_ri` -/

/-- Destination register and loaded 64-bit value of a decoded immediate move: `B8+r imm32`
(zero-extended), `REX.W B8+r imm64` (`movabs`), `REX.W C7 /0 imm32` (sign-extended). -/
def movImm (i : Inst) : Option (BitVec 4 × BitVec 64) :=
  if i.op = [0xB8#8] ∧ i.rm = none then
    match i.w, i.imm with
    | false, [a, b, c, d] => some (i.reg, (le32val a b c d).setWidth 64)
    | true, [a, b, c, d, e, f, g, k] => some (i.reg, k ++ g ++ f ++ e ++ d ++ c ++ b ++ a)
    | _, _ => none
  else if i.op = [0xC7#8] ∧ i.w = true ∧ i.reg = 0#4 then
    match i.rm, i.imm with
    | some (.reg r), [a, b, c, d] => some (r, (le32val a b c d).signExtend 64)
    | _, _ => none
  else none

theorem add_b8 (dst : Std.U8) :
    (184#u8 + (dst &&& 7#u8) : Result Std.U8) = ok ⟨0xB8#8 ||| (dst.bv &&& 7#8)⟩ := by
  have hx : (dst &&& 7#u8).val < 8 := by
    simp only [UScalar.val_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  obtain ⟨z, hz, hv⟩ := uadd_ok (184#u8 : Std.U8) (dst &&& 7#u8) (by
    simp only [UScalar.max_UScalarTy_U8_eq]; simp [U8.max, U8.numBits] at *; omega)
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hv]
  show _ = (0xB8#8 ||| (dst.bv &&& 7#8)).toNat
  have hx' : (dst &&& 7#u8).val = (dst.bv &&& 7#8).toNat := by
    simp only [UScalar.val, UScalar.bv_and, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
  rw [BitVec.toNat_or, show (184#8 : BitVec 8).toNat = 2 ^ 3 * 23 from rfl,
    ← Nat.two_pow_add_eq_or_of_lt (by rw [← hx']; exact hx), hx']
  simp

theorem u64_narrow32 (x : Std.U64) (h : x.val ≤ 4294967295) :
    ∃ y : BitVec 32, x = ⟨y.setWidth 64⟩ := by
  refine ⟨x.bv.setWidth 32, ?_⟩
  apply UScalar.eq_of_val_eq
  show x.bv.toNat = ((x.bv.setWidth 32).setWidth 64).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have : x.bv.toNat = x.val := rfl
  rw [this]; omega

theorem hcast_i64_val (x : Std.U64) : (UScalar.hcast .I64 x).val = x.bv.toInt := by
  rw [UScalar.hcast_val_eq, BitVec.toInt_eq_toNat_bmod]; rfl

theorem sext32_of_range (x : BitVec 64) (h1 : -2147483648 ≤ x.toInt) (h2 : x.toInt < 2147483648) :
    (x.setWidth 32).signExtend 64 = x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_setWidth, Int.bmod_def]
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2 ⊢
  have := x.isLt
  split_ifs at h1 h2 ⊢ <;> omega

theorem mov_ri_spec (e : Em) (dst : Std.U8) (imm : Std.U64)
    (h : e.buf.val.length + 10 ≤ U32.max) :
    ∃ bs i, Emits (encode.x86_64.X86Emitter.mov_ri e dst imm) e bs ∧ bs.length ≤ 10 ∧
      decodeX86 (bs.map (·.bv)) = some i ∧ movImm i = some (dst.bv.setWidth 4, imm.bv) := by
  have c1 : (1#i64 <<< 31#i32 : Result Std.I64) = ok 2147483648#i64 := rfl
  have c2 : (-. (2147483648#i64) : Result Std.I64) = ok (-2147483648)#i64 := rfl
  have hB : (0xB8#8 ||| (dst.bv &&& 7#8)) &&& 0xF8#8 = 0xB8#8 := by bitblast
  have hlowB : (0#1 ++ (0xB8#8 ||| (dst.bv &&& 7#8)).extractLsb' 0 3 = dst.bv.setWidth 4) ∨
      True := Or.inr trivial
  unfold encode.x86_64.X86Emitter.mov_ri
  simp (disch := decide) only [lift, bind_ok, add_b8, c1, c2]
  by_cases ha : imm.val ≤ 4294967295
  · have hle : imm ≤ 4294967295#u64 := by show imm.val ≤ (4294967295#u64 : Std.U64).val; simpa using ha
    simp only [hle, ite_true]
    have hl := rexBytes_length false 0#u8 0#u8 dst false
    refine ⟨_, ⟨0, false, [0xB8#8], dst.bv.setWidth 4, none,
        (le32 (U32.bv (UScalar.cast .U32 imm))).map (·.bv)⟩,
      emits_bind (rex_emits e false 0#u8 0#u8 dst false (by omega)) (fun e1 he1 =>
      emits_bind (b_emits e1 _ (by rw [he1]; simp; omega)) (fun e2 he2 =>
        put_u32_emits e2 _ (by rw [he2, he1]; simp; omega))), by simp [le32]; omega, ?_, ?_⟩
    · unfold rexBytes
      by_cases hr : rexByte false 0#u8 0#u8 dst ≠ 0x40#8 ∨ false = true
      · simp only [hr, ite_true, List.map_append, List.map_cons, List.map_nil,
          List.singleton_append, List.cons_append, List.nil_append]
        rw [show ∀ (a b : BitVec 8) (l : List (BitVec 8)), a :: b :: l = [a, b] ++ l
          from fun _ _ _ => rfl]
        rw [decode_rex_plusR _ _ _ (by simp only [rexByte]; bitblast) hB
          (by simp [le32, rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_setWidth])]
        simp only [Option.some.injEq, Inst.mk.injEq, true_and, and_true, List.map_cons,
          List.map_nil, le32]
        repeat' constructor
        all_goals first
          | rfl
          | (simp [rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
              BitVec.getLsbD_setWidth]; done)
          | (simp only [rexByte, ite_false, Bool.false_eq_true, U8.ofNat_bv,
              UScalarTy.U8_numBits_eq]; bitblast)
      · simp only [hr, ite_false, List.map_append, List.map_cons, List.map_nil,
          List.singleton_append, List.cons_append, List.nil_append]
        simp only [ne_eq, Bool.false_eq_true, or_false, Decidable.not_not] at hr
        have b3 := congrArg (·.getLsbD 0) hr
        simp [rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_ushiftRight] at b3
        rw [decode_plusR _ _ hB (by simp [le32])]
        simp only [Option.some.injEq, Inst.mk.injEq, true_and, and_true, List.map_cons,
          List.map_nil, le32]
        exact ⟨rfl, by bitblast⟩
    · obtain ⟨y, rfl⟩ := u64_narrow32 imm ha
      simp only [movImm, le32, List.map_cons, List.map_nil, true_and, ite_true, le32val,
        UScalar.cast, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
        UScalarTy.U32_numBits_eq, UScalarTy.U64_numBits_eq]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      bitblast
  · have hle : ¬ (imm ≤ 4294967295#u64) := by
      intro hc; apply ha; have : imm.val ≤ (4294967295#u64 : Std.U64).val := hc; simpa using this
    simp only [hle, ite_false]
    have hv := hcast_i64_val imm
    have ge : (UScalar.hcast .I64 imm ≥ (-2147483648)#i64) ↔ -2147483648 ≤ imm.bv.toInt := by
      show ((-2147483648)#i64 : Std.I64).val ≤ (UScalar.hcast .I64 imm).val ↔ _
      rw [hv]; rfl
    have lt : (UScalar.hcast .I64 imm < 2147483648#i64) ↔ imm.bv.toInt < 2147483648 := by
      show (UScalar.hcast .I64 imm).val < (2147483648#i64 : Std.I64).val ↔ _
      rw [hv]; rfl
    -- `movabs dst, imm64` (`REX.W B8+r imm64`)
    have movabs : ∃ bs i, Emits (do
          let self1 ← encode.x86_64.X86Emitter.rex e true 0#u8 0#u8 dst false
          let self2 ← encode.x86_64.X86Emitter.b self1 ⟨0xB8#8 ||| (dst.bv &&& 7#8)⟩
          let v ← encode.put_u64 self2.buf imm
          ok { buf := v }) e bs ∧ bs.length ≤ 10 ∧
        decodeX86 (bs.map (·.bv)) = some i ∧ movImm i = some (dst.bv.setWidth 4, imm.bv) := by
      refine ⟨_, ⟨0, true, [0xB8#8], dst.bv.setWidth 4, none, (le64 imm.bv).map (·.bv)⟩,
        emits_bind (rex_emits e true 0#u8 0#u8 dst false (by omega)) (fun e1 he1 =>
        emits_bind (b_emits e1 _ (by rw [he1, rexBytes_w]; simp; omega)) (fun e2 he2 =>
          put_u64_emits e2 _ (by rw [he2, he1, rexBytes_w]; simp; omega))),
        by rw [rexBytes_w]; simp [le64], ?_, ?_⟩
      · rw [rexBytes_w]
        simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append,
          List.cons_append, List.nil_append, le64]
        rw [show ∀ (a b : BitVec 8) (l : List (BitVec 8)), a :: b :: l = [a, b] ++ l
          from fun _ _ _ => rfl]
        rw [decode_rex_plusR _ _ _ (by simp only [rexByte]; bitblast) hB
          (by simp [rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_setWidth])]
        simp only [Option.some.injEq, Inst.mk.injEq, true_and, and_true, List.map_cons,
          List.map_nil]
        repeat' constructor
        all_goals first
          | rfl
          | (simp [rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
              BitVec.getLsbD_setWidth]; done)
          | (simp only [rexByte, ite_true, U8.ofNat_bv, UScalarTy.U8_numBits_eq]; bitblast)
      · simp only [movImm, le64, List.map_cons, List.map_nil, true_and, ite_true,
          Option.some.injEq, Prod.mk.injEq]
        bitblast
    by_cases g : -2147483648 ≤ imm.bv.toInt
    · simp only [ge.mpr g, ite_true]
      by_cases l : imm.bv.toInt < 2147483648
      · simp only [lt.mpr l, ite_true]
        -- `mov r/m64, imm32` (`REX.W C7 /0 id`), sign-extended
        refine ⟨_, ⟨0, true, [0xC7#8], 0#4, some (.reg (dst.bv.setWidth 4)),
            (le32 (U32.bv (UScalar.cast .U32 imm))).map (·.bv)⟩,
          emits_bind (op_rr1_emits e true 199#u8 0#u8 dst false (by omega)) (fun e1 he1 =>
            put_u32_emits e1 _ (by rw [he1, rexBytes_w]; simp; omega)),
          by rw [rexBytes_w]; simp [le32], ?_, ?_⟩
        · rw [rexBytes_w]
          simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append,
            List.cons_append, List.nil_append, le32, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
          rw [show ∀ (a b c : BitVec 8) (l : List (BitVec 8)), a :: b :: c :: l = [a, b, c] ++ l
            from fun _ _ _ _ => rfl]
          rw [decode_rex_op_rr _ _ _ _ (by simp only [rexByte]; bitblast)
            (by simp only [modrmRR]; bitblast) (by decide)
            (by simp only [List.length_cons, List.length_nil]; decide)]
          x86_fields
        · simp only [movImm, le32, List.map_cons, List.map_nil, le32val, true_and,
            Option.some.injEq, Prod.mk.injEq]
          simp (config := {decide := true}) only [ite_false, ite_true, and_self,
            Option.some.injEq, Prod.mk.injEq, true_and]
          simp only [false_and, ite_false, Option.some.injEq, Prod.mk.injEq, true_and]
          have hx : (U32.bv (UScalar.cast .U32 imm)) = imm.bv.setWidth 32 := by
            simp only [UScalar.cast, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
              UScalarTy.U32_numBits_eq]
          rw [hx]
          conv => rhs; rw [← sext32_of_range imm.bv g l]
          congr 1
          bitblast
      · simp only [lt, l, ite_false]
        exact movabs
    · simp only [ge, g, ite_false]
      exact movabs

end BeamcProofs.X86
