/-
AArch64 `alu_ri3` / `lea` with immediates that do not fit an instruction field: the remaining
branches of the instruction selector, which materialise the immediate in `IP0` (`x16`) with
`mov_imm` (`EncodeAArch64.MovImm`) or split it into `imm12` / `imm12, lsl #12` halves.
-/
import BeamcProofs.EncodeAArch64.MovImm

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.A64

open beamc_core BeamcProofs

/-! ## Materialising an arbitrary 64-bit value in `x16` -/

/-- Like `LargeOffEmit`, for an arbitrary 64-bit value `v` left in `x16`. -/
def LargeValEmit (r : Result encode.aarch64.A64Emitter) (e : encode.aarch64.A64Emitter)
    (v : BitVec 64) (inst : Inst) : Prop :=
  ∃ (e' : encode.aarch64.A64Emitter) (ws : List (BitVec 32)) (insts : List Inst) (w : BitVec 32),
    r = ok e' ∧ e'.buf.val = e.buf.val ++ (ws.map le32).flatten ++ le32 w ∧ ws.length ≤ 4 ∧
    ws.map decodeA64 = insts.map some ∧ (∀ i ∈ insts, instRd i = some 16#5) ∧
    (∀ x0, MovRun x0 insts v ∧ ∀ y, MovRun x0 insts y → y = v) ∧
    decodeA64 w = some inst

theorem largeOff_of_val {r e off inst} (h : LargeValEmit r e (off.bv.signExtend 64) inst) :
    LargeOffEmit r e off inst := h

theorem sext_bv (off : Std.I32) :
    (IScalar.hcast .U64 (IScalar.cast .I64 off)).bv = off.bv.signExtend 64 := by
  rw [IScalar.hcast_bv_eq, IScalar.cast_bv_eq]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.getLsbD_signExtend]

theorem val_tail (e : encode.aarch64.A64Emitter) (v : Std.U64) (word : Result Std.U32)
    (w : Std.U32) (hw : word = ok w) {inst : Inst} (hd : decodeA64 w.bv = some inst)
    (h : e.buf.val.length + 20 ≤ U32.max) :
    LargeValEmit (do
        let self1 ← encode.aarch64.A64Emitter.mov_imm e encode.aarch64.IP0 v
        let i2 ← word
        encode.aarch64.A64Emitter.w self1 i2) e v.bv inst := by
  obtain ⟨e1, ws, insts, h1, h2, h3, h4, h5, h6⟩ :=
    mov_imm_spec e encode.aarch64.IP0 v (by omega)
  have hb1 : e1.buf.val.length + 4 ≤ U32.max := by
    rw [h2, List.length_append, flat_len]; omega
  obtain ⟨e', he', hb'⟩ := w_spec e1 w hb1
  simp only [h1, hw, he', bind_ok]
  exact ⟨e', ws, insts, w.bv, rfl, by rw [hb', h2], h3, h4,
    fun i hi => by rw [h5 i hi, ip0_5], h6, hd⟩

theorem off_tail (e : encode.aarch64.A64Emitter) (off : Std.I32) (word : Result Std.U32)
    (w : Std.U32) (hw : word = ok w) {inst : Inst} (hd : decodeA64 w.bv = some inst)
    (h : e.buf.val.length + 20 ≤ U32.max) :
    LargeOffEmit (do
        let i ← lift (IScalar.cast .I64 off)
        let i1 ← lift (IScalar.hcast .U64 i)
        let self1 ← encode.aarch64.A64Emitter.mov_imm e encode.aarch64.IP0 i1
        let i2 ← word
        encode.aarch64.A64Emitter.w self1 i2) e off inst := by
  apply largeOff_of_val
  simp only [lift, bind_ok]
  rw [← sext_bv]
  exact val_tail e _ word w hw hd h

/-! ## `alu_ri3` -/

/-- `d = n + imm` / `d = n - imm` with `imm ∉ (-4096, 4096)`: `mov_imm x16, sext(imm)` then
`adds`/`subs d, n, x16`. -/
theorem alu_ri3_addsub_large_spec (e : encode.aarch64.A64Emitter) (sub : Bool) (d n : Std.U8)
    (imm : Std.I32) (hl : imm.val ≤ -4096 ∨ 4096 ≤ imm.val)
    (h : e.buf.val.length + 20 ≤ U32.max) :
    LargeOffEmit (encode.aarch64.A64Emitter.alu_ri3 e (addSubOp sub) d n imm) e imm
      (.addSubReg sub true 0 (d.bv.setWidth 5) (n.bv.setWidth 5) 16#5 0) := by
  obtain ⟨w, hw, hd⟩ := addsub_reg_spec sub true d n encode.aarch64.IP0 0#u32 0#u32 (by decide)
  have tail := off_tail e imm _ w hw (by rw [hd, ip0_5]) h
  unfold encode.aarch64.A64Emitter.alu_ri3
  cases sub <;> simp only [addSubOp] <;> split_ifs <;>
    first | exact tail | (exfalso; scalar_tac)

/-- Logical-op encoding (`and`/`orr`/`eor` = 0/1/2). -/
def logicOpc : mach.AluOp → Option (BitVec 2)
  | .And => some 0
  | .Or => some 1
  | .Xor => some 2
  | _ => none

theorem logic_tail (e : encode.aarch64.A64Emitter) (opc : Std.U32) (ho : opc.val < 4)
    (d n : Std.U8) (v : Std.U64) (h : e.buf.val.length + 20 ≤ U32.max) :
    (∃ e' w bm, (do
        let o ← encode.aarch64.encode_bitmask v
        match o with
        | none =>
          let self1 ← encode.aarch64.A64Emitter.mov_imm e encode.aarch64.IP0 v
          let i1 ← encode.aarch64.logic_reg opc d n encode.aarch64.IP0
          encode.aarch64.A64Emitter.w self1 i1
        | some bm =>
          let i1 ← encode.aarch64.logic_imm_enc opc d n bm
          encode.aarch64.A64Emitter.w e i1) = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      decodeA64 w = some (.logicImm (opc.bv.setWidth 2) (d.bv.setWidth 5) (n.bv.setWidth 5) bm) ∧
      ArmBitMask bm.toNat v.bv) ∨
    LargeValEmit (do
        let o ← encode.aarch64.encode_bitmask v
        match o with
        | none =>
          let self1 ← encode.aarch64.A64Emitter.mov_imm e encode.aarch64.IP0 v
          let i1 ← encode.aarch64.logic_reg opc d n encode.aarch64.IP0
          encode.aarch64.A64Emitter.w self1 i1
        | some bm =>
          let i1 ← encode.aarch64.logic_imm_enc opc d n bm
          encode.aarch64.A64Emitter.w e i1) e v.bv
      (.logicReg (opc.bv.setWidth 2) 0 (d.bv.setWidth 5) (n.bv.setWidth 5) 16#5 0) := by
  obtain ⟨r, er, hr⟩ := encode_bitmask_spec v
  rw [er, bind_ok]
  cases r with
  | some bm =>
    left
    obtain ⟨b8, hdec⟩ := hr bm rfl
    obtain ⟨w, hw1, hdw⟩ := logic_imm_spec opc d n bm ho (by simpa using b8)
    obtain ⟨e', he', hb'⟩ := w_spec e w (by omega)
    refine ⟨e', w.bv, bm.bv.setWidth 13, by simp only [hw1, he', bind_ok], hb', hdw, ?_⟩
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by simpa using b8)]
    exact decodeV_some bm v hdec
  | none =>
    right
    obtain ⟨w, hw, hd⟩ := logic_reg_spec opc d n encode.aarch64.IP0 ho
    exact val_tail e v _ w hw (by rw [hd, ip0_5]) h

/-- `d = n op imm` for `and`/`orr`/`eor` (`opc` 0/1/2): the sign-extended immediate as a
logical immediate when it is one (the field decodes to it by Arm `DecodeBitMasks`), else
`mov_imm x16, sext(imm)` + the register form. -/
theorem alu_ri3_logic_spec (e : encode.aarch64.A64Emitter) (op : mach.AluOp) (opc : BitVec 2)
    (hop : logicOpc op = some opc) (d n : Std.U8) (imm : Std.I32)
    (h : e.buf.val.length + 20 ≤ U32.max) :
    (∃ e' w bm, encode.aarch64.A64Emitter.alu_ri3 e op d n imm = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      decodeA64 w = some (.logicImm opc (d.bv.setWidth 5) (n.bv.setWidth 5) bm) ∧
      ArmBitMask bm.toNat (imm.bv.signExtend 64)) ∨
    LargeOffEmit (encode.aarch64.A64Emitter.alu_ri3 e op d n imm) e imm
      (.logicReg opc 0 (d.bv.setWidth 5) (n.bv.setWidth 5) 16#5 0) := by
  have key := fun (o : Std.U32) ho =>
    logic_tail e o ho d n (IScalar.hcast .U64 (IScalar.cast .I64 imm)) h
  cases op <;> simp only [logicOpc, reduceCtorEq, Option.some.injEq] at hop <;> subst hop <;>
    unfold encode.aarch64.A64Emitter.alu_ri3 <;> simp only [lift, bind_ok]
  · have k := key 0#u32 (by decide)
    simp only [sext_bv] at k; exact k
  · have k := key 1#u32 (by decide)
    simp only [sext_bv] at k; exact k
  · have k := key 2#u32 (by decide)
    simp only [sext_bv] at k; exact k

/-- `d = n * imm`: `mov_imm x16, sext(imm)` then `madd d, n, x16, xzr`. -/
theorem alu_ri3_mul_spec (e : encode.aarch64.A64Emitter) (d n : Std.U8) (imm : Std.I32)
    (h : e.buf.val.length + 20 ≤ U32.max) :
    LargeOffEmit (encode.aarch64.A64Emitter.alu_ri3 e .Mul d n imm) e imm
      (.mulAdd false (d.bv.setWidth 5) (n.bv.setWidth 5) 16#5 31) := by
  obtain ⟨w, hw, hd⟩ := madd_spec d n encode.aarch64.IP0 encode.aarch64.XZR
  unfold encode.aarch64.A64Emitter.alu_ri3
  exact off_tail e imm _ w hw (by rw [hd, ip0_5, encode.aarch64.XZR]; rfl) h

/-! ## `lea d, [n + off]` -/

theorem c24_ok : (1#i32 <<< 24#i32 : Result Std.I32) = ok 16777216#i32 := by rfl
theorem nc24_ok : (-. (16777216#i32 : Std.I32) : Result Std.I32) = ok (-16777216)#i32 := by rfl

/-- `0 ≤ off < 4096`: `add d, n, #off`. -/
theorem lea_small_spec (e : encode.aarch64.A64Emitter) (d n : Std.U8) (off : Std.I32)
    (h0 : 0 ≤ off.val) (h1 : off.val < 4096) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.lea e d n off = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      decodeA64 w = some (.addSubImm false false false (d.bv.setWidth 5) (n.bv.setWidth 5)
        (off.bv.setWidth 12)) := by
  obtain ⟨w, hw, hd⟩ := addsub_imm_spec false false d n (IScalar.hcast .U32 off) false
  obtain ⟨e', he', hb'⟩ := w_spec e w h
  have c0 : off >= 0#i32 := by scalar_tac
  have c1 : off < 4096#i32 := by scalar_tac
  unfold encode.aarch64.A64Emitter.lea
  rw [if_pos c0, if_pos c1]
  exact ⟨e', w.bv, by simp only [lift, bind_ok, hw, he'], hb', by rw [hd, hcast_u32_bv']⟩

/-- Off-range offsets (`|off| ≥ 2^24`): `mov_imm x16, sext(off)` then `add d, n, x16, uxtx`. -/
theorem lea_large_spec (e : encode.aarch64.A64Emitter) (d n : Std.U8) (off : Std.I32)
    (hl : off.val ≤ -16777216 ∨ 16777216 ≤ off.val) (h : e.buf.val.length + 20 ≤ U32.max) :
    LargeOffEmit (encode.aarch64.A64Emitter.lea e d n off) e off
      (.addExt (d.bv.setWidth 5) (n.bv.setWidth 5) 16#5) := by
  obtain ⟨w, hw, hd⟩ := add_ext_spec d n encode.aarch64.IP0
  have tail := off_tail e off _ w hw (by rw [hd, ip0_5]) h
  unfold encode.aarch64.A64Emitter.lea
  rcases hl with hl | hl
  · have c1 : ¬ off >= 0#i32 := by scalar_tac
    have c2 : off < 0#i32 := by scalar_tac
    have c3 : ¬ off > (-4096)#i32 := by scalar_tac
    have c4 : ¬ off > 0#i32 := by scalar_tac
    have c5 : ¬ off > (-16777216)#i32 := by scalar_tac
    rw [if_neg c1, if_pos c2, if_neg c3, if_neg c4, if_pos c2, c24_ok, bind_ok, nc24_ok, bind_ok,
      if_neg c5]
    exact tail
  · have c1 : off >= 0#i32 := by scalar_tac
    have c2 : ¬ off < 4096#i32 := by scalar_tac
    have c3 : ¬ off < 0#i32 := by scalar_tac
    have c4 : off > 0#i32 := by scalar_tac
    have c5 : ¬ off < 16777216#i32 := by scalar_tac
    rw [if_pos c1, if_neg c2, if_neg c3, if_pos c4, c24_ok, bind_ok, if_neg c5, if_neg c3]
    exact tail

/-! ### Splitting a 24-bit offset into `imm12, lsl #12` + `imm12` -/

theorem hi12 (m : Std.U32) :
    (U32.bv ⟨m.bv >>> 12⟩).setWidth 12 = BitVec.ofNat 12 (m.val / 4096) := by
  apply BitVec.eq_of_toNat_eq
  show (m.bv >>> 12).toNat % 2 ^ 12 = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  show m.val / 2 ^ 12 % 2 ^ 12 = _
  omega

theorem lo12 (m : Std.U32) : (m &&& 4095#u32).bv.setWidth 12 = BitVec.ofNat 12 (m.val % 4096) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  show (m &&& 4095#u32).val % 2 ^ 12 = _
  rw [UScalar.val_and, show (4095#u32 : Std.U32).val = 2 ^ 12 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem lo12_ne (m : Std.U32) : ((m &&& 4095#u32) != 0#u32) = decide (m.val % 4096 ≠ 0) := by
  have : (m &&& 4095#u32).val = m.val % 4096 := by
    rw [UScalar.val_and, show (4095#u32 : Std.U32).val = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, UScalar.eq_equiv, this]; simp

theorem hcast_nonneg_val (x : Std.I32) (h0 : 0 ≤ x.val) :
    (IScalar.hcast .U32 x).val = x.val.toNat := by
  show (U32.bv (IScalar.hcast .U32 x)).toNat = _
  rw [hcast_u32_bv']
  have : x.bv.toInt = x.val := rfl
  have c := BitVec.toInt_eq_toNat_cond x.bv
  have b := x.bv.isLt
  split at c <;> omega

theorem i32_lo12_ne (off : Std.I32) (h0 : 0 ≤ off.val) :
    ((off &&& 4095#i32) != 0#i32) = decide (off.val.toNat % 4096 ≠ 0) := by
  have hv : off.bv.toNat = off.val.toNat := by
    rw [← hcast_nonneg_val off h0]; show _ = (U32.bv (IScalar.hcast .U32 off)).toNat
    rw [hcast_u32_bv']
  have h4 : (4095#i32 : Std.I32).bv.toNat = 2 ^ 12 - 1 := rfl
  have hz : (0#i32 : Std.I32).bv.toNat = 0 := rfl
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq]
  simp only [decide_eq_true_eq]
  rw [IScalar.eq_equiv_bv_eq,
    IScalar.bv_and, BitVec.toNat_eq, BitVec.toNat_and, h4, Nat.and_two_pow_sub_one_eq_mod, hz, hv]

/-- `4096 ≤ off < 2^24`: `add d, n, #(off >> 12), lsl #12`, then `add d, d, #(off & 0xFFF)`
unless the low 12 bits are zero. -/
theorem lea_mid_spec (e : encode.aarch64.A64Emitter) (d n : Std.U8) (off : Std.I32)
    (h0 : 4096 ≤ off.val) (h1 : off.val < 16777216) (h : e.buf.val.length + 8 ≤ U32.max) :
    ∃ e' w1 ws, encode.aarch64.A64Emitter.lea e d n off = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w1 ++ (ws.map le32).flatten ∧
      decodeA64 w1 = some (.addSubImm false false true (d.bv.setWidth 5) (n.bv.setWidth 5)
        (BitVec.ofNat 12 (off.val.toNat / 4096))) ∧
      ((off.val.toNat % 4096 = 0 ∧ ws = []) ∨
       (off.val.toNat % 4096 ≠ 0 ∧ ∃ w2, ws = [w2] ∧
        decodeA64 w2 = some (.addSubImm false false false (d.bv.setWidth 5) (d.bv.setWidth 5)
          (BitVec.ofNat 12 (off.val.toNat % 4096))))) := by
  have c1 : off >= 0#i32 := by scalar_tac
  have c2 : ¬ off < 4096#i32 := by scalar_tac
  have c3 : ¬ off < 0#i32 := by scalar_tac
  have c4 : off > 0#i32 := by scalar_tac
  have c5 : off < 16777216#i32 := by scalar_tac
  have hv := hcast_nonneg_val off (by omega)
  unfold encode.aarch64.A64Emitter.lea
  rw [if_pos c1, if_neg c2, if_neg c3, if_pos c4, c24_ok, bind_ok, if_pos c5]
  simp only [lift, bind_ok, ushr_lit, i32_lo12_ne off (by omega)]
  obtain ⟨w1, hw1, hd1⟩ := addsub_imm_spec false false d n ⟨(IScalar.hcast .U32 off).bv >>> 12⟩ true
  obtain ⟨e1, he1, hb1⟩ := w_spec e w1 (by omega)
  simp (disch := decide) only [ushr_lit, bind_ok]
  rw [hw1, bind_ok, he1, bind_ok]
  rw [hi12, hv] at hd1
  by_cases hz : off.val.toNat % 4096 = 0
  · simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨e1, w1.bv, [], rfl, by simp [hb1], hd1, Or.inl ⟨trivial, rfl⟩⟩
  · simp only [hz, ne_eq, not_false_eq_true, decide_true, ite_true]
    obtain ⟨w2, hw2, hd2⟩ := addsub_imm_spec false false d d (IScalar.hcast .U32 off &&& 4095#u32) false
    obtain ⟨e2, he2, hb2⟩ := w_spec e1 w2 (by rw [hb1]; simp [le32]; omega)
    rw [hw2, bind_ok, he2]
    rw [lo12, hv] at hd2
    exact ⟨e2, w1.bv, [w2.bv], rfl, by simp [hb2, hb1], hd1, Or.inr ⟨trivial, w2.bv, rfl, hd2⟩⟩

/-- `-4096 < off < 0`: `sub d, n, #(-off)`. -/
theorem lea_small_neg_spec (e : encode.aarch64.A64Emitter) (d n : Std.U8) (off : Std.I32)
    (h0 : off.val < 0) (h1 : -4096 < off.val) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.lea e d n off = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      decodeA64 w = some (.addSubImm true false false (d.bv.setWidth 5) (n.bv.setWidth 5)
        (BitVec.ofNat 12 (-off.val).toNat)) := by
  have c1 : ¬ off >= 0#i32 := by scalar_tac
  have c2 : off < 0#i32 := by scalar_tac
  have c3 : off > (-4096)#i32 := by scalar_tac
  obtain ⟨ni, hni, hniv⟩ := ineg_ok off (by simp [IScalar.inBounds, I32.min_eq, I32.max_eq]; omega)
  have hv := hcast_nonneg_val ni (by omega)
  obtain ⟨w, hw, hd⟩ := addsub_imm_spec true false d n (IScalar.hcast .U32 ni) false
  obtain ⟨e', he', hb'⟩ := w_spec e w h
  unfold encode.aarch64.A64Emitter.lea
  rw [if_neg c1, if_pos c2, if_pos c3]
  refine ⟨e', w.bv, by simp only [hni, lift, bind_ok, hw, he'], hb', ?_⟩
  rw [hd]; congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  show (IScalar.hcast .U32 ni).val % 2 ^ 12 = _
  rw [hv, hniv]

/-- `-2^24 < off ≤ -4096`: `sub d, n, #(m >> 12), lsl #12` (`m = -off`), then
`sub d, d, #(m & 0xFFF)` unless the low 12 bits are zero. -/
theorem lea_mid_neg_spec (e : encode.aarch64.A64Emitter) (d n : Std.U8) (off : Std.I32)
    (h0 : off.val ≤ -4096) (h1 : -16777216 < off.val) (h : e.buf.val.length + 8 ≤ U32.max) :
    ∃ e' w1 ws, encode.aarch64.A64Emitter.lea e d n off = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w1 ++ (ws.map le32).flatten ∧
      decodeA64 w1 = some (.addSubImm true false true (d.bv.setWidth 5) (n.bv.setWidth 5)
        (BitVec.ofNat 12 ((-off.val).toNat / 4096))) ∧
      (((-off.val).toNat % 4096 = 0 ∧ ws = []) ∨
       ((-off.val).toNat % 4096 ≠ 0 ∧ ∃ w2, ws = [w2] ∧
        decodeA64 w2 = some (.addSubImm true false false (d.bv.setWidth 5) (d.bv.setWidth 5)
          (BitVec.ofNat 12 ((-off.val).toNat % 4096))))) := by
  have c1 : ¬ off >= 0#i32 := by scalar_tac
  have c2 : off < 0#i32 := by scalar_tac
  have c3 : ¬ off > (-4096)#i32 := by scalar_tac
  have c4 : ¬ off > 0#i32 := by scalar_tac
  have c5 : off > (-16777216)#i32 := by scalar_tac
  obtain ⟨ni, hni, hniv⟩ := ineg_ok off (by simp [IScalar.inBounds, I32.min_eq, I32.max_eq]; omega)
  have hv := hcast_nonneg_val ni (by omega)
  rw [hniv] at hv
  unfold encode.aarch64.A64Emitter.lea
  rw [if_neg c1, if_pos c2, if_neg c3, if_neg c4, if_pos c2, c24_ok, bind_ok, nc24_ok, bind_ok,
    if_pos c5]
  simp (disch := decide) only [hni, lift, bind_ok, ushr_lit, lo12_ne, hv]
  obtain ⟨w1, hw1, hd1⟩ := addsub_imm_spec true false d n ⟨(IScalar.hcast .U32 ni).bv >>> 12⟩ true
  obtain ⟨e1, he1, hb1⟩ := w_spec e w1 (by omega)
  rw [hw1, bind_ok, he1, bind_ok]
  rw [hi12, hv] at hd1
  by_cases hz : (-off.val).toNat % 4096 = 0
  · simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨e1, w1.bv, [], rfl, by simp [hb1], hd1, Or.inl ⟨trivial, rfl⟩⟩
  · simp only [hz, ne_eq, not_false_eq_true, decide_true, ite_true]
    obtain ⟨w2, hw2, hd2⟩ :=
      addsub_imm_spec true false d d (IScalar.hcast .U32 ni &&& 4095#u32) false
    obtain ⟨e2, he2, hb2⟩ := w_spec e1 w2 (by rw [hb1]; simp [le32]; omega)
    rw [hw2, bind_ok, he2]
    rw [lo12, hv] at hd2
    exact ⟨e2, w1.bv, [w2.bv], rfl, by simp [hb2, hb1], hd1, Or.inr ⟨trivial, w2.bv, rfl, hd2⟩⟩

end BeamcProofs.A64