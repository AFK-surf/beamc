/-
AArch64 emitter correctness: `A64Emitter.w` (`emit32`) and the instruction-selection helpers of
`beamc_core::encode::aarch64::A64Emitter` append exactly the little-endian words of the intended
instructions (decoded by `decodeA64`, `BeamcProofs.EncodeAArch64`) and never fail while the code
buffer stays below `U32.max` bytes.
-/
import BeamcProofs.EncodeAArch64
import BeamcCore.Abi.Funs

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.A64

open beamc_core BeamcProofs

/-! ## The emitter: `emit32` and the instruction-selection helpers -/

private theorem i32_step_facts :
    (8#i32 * 0#i32 : Result Std.I32) = ok 0#i32 ∧ (8#i32 * 1#i32 : Result Std.I32) = ok 8#i32 ∧
    (8#i32 * 2#i32 : Result Std.I32) = ok 16#i32 ∧ (8#i32 * 3#i32 : Result Std.I32) = ok 24#i32 ∧
    (0#i32 + 1#i32 : Result Std.I32) = ok 1#i32 ∧ (1#i32 + 1#i32 : Result Std.I32) = ok 2#i32 ∧
    (2#i32 + 1#i32 : Result Std.I32) = ok 3#i32 ∧ (3#i32 + 1#i32 : Result Std.I32) = ok 4#i32 ∧
    (0#i32 < 4#i32) = True ∧ (1#i32 < 4#i32) = True ∧ (2#i32 < 4#i32) = True ∧
    (3#i32 < 4#i32) = True ∧ (4#i32 < 4#i32) = False := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `emit32`: `A64Emitter.w` never fails while the buffer stays below `U32.max` bytes, and
appends exactly the 4 little-endian bytes of the word (so every instruction is 4 bytes and the
code stays 4-byte aligned). -/
theorem w_spec (e : encode.aarch64.A64Emitter) (word : Std.U32)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e', encode.aarch64.A64Emitter.w e word = ok e' ∧ e'.buf.val = e.buf.val ++ le32 word.bv := by
  obtain ⟨m0, m1, m2, m3, a0, a1, a2, a3, c0, c1, c2, c3, c4⟩ := i32_step_facts
  unfold encode.aarch64.A64Emitter.w encode.aarch64.A64Emitter.w_loop
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    encode.aarch64.A64Emitter.w_loop.body, m0, m1, m2, m3, a0, a1, a2, a3, c0, c1, c2, c3, c4,
    ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false]
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, a0, a1, a2, a3, c0, c1, c2, c3, c4,
    ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false]
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, a0, a1, a2, a3, c0, c1, c2, c3, c4,
    ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false]
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, a0, a1, a2, a3, c0, c1, c2, c3, c4,
    ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false]
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, a0, a1, a2, a3, c0, c1, c2, c3, c4,
    ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false,
    List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨_, rfl, ?_⟩
  simp only [alloc.vec.Vec.from_val, le32, cast_low_byte32, List.cons_append, List.nil_append,
    List.append_assoc, BitVec.ushiftRight_zero]

/-- Intended instruction of a register-register ALU operation `d = n op m`: `adds`/`subs`
(flags as the selector's two-address form expects), `and`/`orr`/`eor`, `madd d, n, m, xzr`. -/
def aluRR (op : mach.AluOp) (d n m : Reg) : Inst :=
  match op with
  | .Add => .addSubReg false true 0 d n m 0
  | .Sub => .addSubReg true true 0 d n m 0
  | .And => .logicReg 0 0 d n m 0
  | .Or => .logicReg 1 0 d n m 0
  | .Xor => .logicReg 2 0 d n m 0
  | .Mul => .mulAdd false d n m 31

/-- Emitting one instruction word: the spec of the word constructor plus `w_spec`. -/
macro "emit_one " spec:term : tactic => `(tactic| (
  obtain ⟨w, hw, hd⟩ := $spec
  obtain ⟨e', he, hb⟩ := w_spec _ w (by assumption)
  refine ⟨e', w.bv, by simp only [hw, he, bind_ok], hb, ?_⟩
  rw [hd]
  try simp only [aluRR, Option.some.injEq, encode.aarch64.XZR, encode.aarch64.IP0,
    U8.ofNat_bv, UScalarTy.U8_numBits_eq]
  try rfl))

theorem alu_rr3_spec (e : encode.aarch64.A64Emitter) (op : mach.AluOp) (d n m : Std.U8)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.alu_rr3 e op d n m = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      decodeA64 w = some (aluRR op (d.bv.setWidth 5) (n.bv.setWidth 5) (m.bv.setWidth 5)) := by
  unfold encode.aarch64.A64Emitter.alu_rr3
  cases op
  · emit_one addsub_reg_spec false true d n m 0#u32 0#u32 (by decide)
  · emit_one addsub_reg_spec true true d n m 0#u32 0#u32 (by decide)
  · emit_one logic_reg_spec 0#u32 d n m (by decide)
  · emit_one logic_reg_spec 1#u32 d n m (by decide)
  · emit_one logic_reg_spec 2#u32 d n m (by decide)
  · emit_one madd_spec d n m encode.aarch64.XZR

theorem alu_rr_spec (e : encode.aarch64.A64Emitter) (op : mach.AluOp) (d m : Std.U8)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.alu_rr e op d m = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      decodeA64 w = some (aluRR op (d.bv.setWidth 5) (d.bv.setWidth 5) (m.bv.setWidth 5)) :=
  alu_rr3_spec e op d d m h

private theorem i32_cmp_facts (imm : Std.I32) :
    ((imm >= 0#i32) ↔ 0 ≤ imm.val) ∧ ((imm < 4096#i32) ↔ imm.val < 4096) ∧
    ((imm < 0#i32) ↔ imm.val < 0) ∧ ((imm > (-4096)#i32) ↔ -4096 < imm.val) := by
  have h0 : (0#i32 : Std.I32).val = 0 := by decide
  have h1 : (4096#i32 : Std.I32).val = 4096 := by decide
  have h2 : ((-4096)#i32 : Std.I32).val = -4096 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (0#i32 : Std.I32).val ≤ imm.val ↔ _; rw [h0]
  · show imm.val < (4096#i32 : Std.I32).val ↔ _; rw [h1]
  · show imm.val < (0#i32 : Std.I32).val ↔ _; rw [h0]
  · show ((-4096)#i32 : Std.I32).val < imm.val ↔ _; rw [h2]

private theorem hcast_u32_bv (x : Std.I32) : U32.bv (IScalar.hcast .U32 x) = x.bv := by
  simp only [IScalar.hcast]; exact BitVec.signExtend_eq x.bv

/-- `Add` (`false`) or `Sub` (`true`). -/
def addSubOp : Bool → mach.AluOp
  | false => .Add
  | true => .Sub

/-- `d = n + imm` / `d = n - imm` with `0 ≤ imm < 4096`: one `adds`/`subs` immediate. -/
theorem alu_ri3_addsub_spec (e : encode.aarch64.A64Emitter) (sub : Bool) (d n : Std.U8)
    (imm : Std.I32) (h0 : 0 ≤ imm.val) (h1 : imm.val < 4096)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.alu_ri3 e (addSubOp sub) d n imm = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      decodeA64 w = some (.addSubImm sub true false (d.bv.setWidth 5) (n.bv.setWidth 5)
        (imm.bv.setWidth 12)) := by
  obtain ⟨c0, c1, -, -⟩ := i32_cmp_facts imm
  unfold encode.aarch64.A64Emitter.alu_ri3
  cases sub
  · simp only [addSubOp, ↓reduceIte, c0.mpr h0, c1.mpr h1, lift, bind_ok]
    emit_one addsub_imm_spec false true d n (IScalar.hcast .U32 imm) false
    rw [hcast_u32_bv]
  · simp only [addSubOp, ↓reduceIte, c0.mpr h0, c1.mpr h1, lift, bind_ok]
    emit_one addsub_imm_spec true true d n (IScalar.hcast .U32 imm) false
    rw [hcast_u32_bv]

/-- `d = n + imm` / `d = n - imm` with `-4096 < imm < 0`: the opposite `subs`/`adds` of `-imm`. -/
theorem alu_ri3_addsub_neg_spec (e : encode.aarch64.A64Emitter) (sub : Bool) (d n : Std.U8)
    (imm : Std.I32) (h0 : imm.val < 0) (h1 : -4096 < imm.val)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.alu_ri3 e (addSubOp sub) d n imm = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      decodeA64 w = some (.addSubImm (!sub) true false (d.bv.setWidth 5) (n.bv.setWidth 5)
        (BitVec.ofNat 12 (-imm.val).toNat)) := by
  obtain ⟨c0, -, c2, c3⟩ := i32_cmp_facts imm
  have nc0 : ¬ (imm >= 0#i32) := fun hc => by have := c0.mp hc; omega
  obtain ⟨ni, hni, hniv⟩ := ineg_ok imm (by simp; omega)
  have hf : (U32.bv (IScalar.hcast .U32 ni)).setWidth 12 = BitVec.ofNat 12 (-imm.val).toNat := by
    rw [hcast_u32_bv]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have e1 : ni.val = (I32.bv ni).toInt := rfl
    rw [e1, BitVec.toInt_eq_toNat_cond] at hniv
    have hl := (I32.bv ni).isLt
    try simp only [IScalarTy.I32_numBits_eq] at hniv hl
    split_ifs at hniv <;> omega
  unfold encode.aarch64.A64Emitter.alu_ri3
  cases sub
  · simp only [addSubOp, ↓reduceIte, nc0, c2.mpr h0, c3.mpr h1, lift, bind_ok, hni,
      Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false, decide_true,
      decide_false]
    emit_one addsub_imm_spec true true d n (IScalar.hcast .U32 ni) false
    rw [hf]; rfl
  · simp only [addSubOp, ↓reduceIte, nc0, c2.mpr h0, c3.mpr h1, lift, bind_ok, hni,
      Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false, decide_true,
      decide_false]
    emit_one addsub_imm_spec false true d n (IScalar.hcast .U32 ni) false
    rw [hf]; rfl

theorem alu_ri_addsub_spec (e : encode.aarch64.A64Emitter) (sub : Bool) (d : Std.U8)
    (imm : Std.I32) (h0 : 0 ≤ imm.val) (h1 : imm.val < 4096)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.alu_ri e (addSubOp sub) d imm = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      decodeA64 w = some (.addSubImm sub true false (d.bv.setWidth 5) (d.bv.setWidth 5)
        (imm.bv.setWidth 12)) :=
  alu_ri3_addsub_spec e sub d d imm h0 h1 h

/-- The reduction check of every CFG cycle (`RedsCheck { cost = c }`, `0 ≤ c < 4096`):
`subs x27, x27, #c` on the pinned reductions register of the ABI (`A64_REGS.reds`), then
`b.le` to the yield slow path. Both words decode exactly; 8 bytes are appended. -/
theorem reds_check_spec (e : encode.aarch64.A64Emitter) (c off : Std.I32) (h0 : 0 ≤ c.val)
    (h1 : c.val < 4096) (h : e.buf.val.length + 8 ≤ U32.max) :
    ∃ e' w1 w2,
      (do
        let e1 ← encode.aarch64.A64Emitter.alu_ri e .Sub mach.A64_REGS.reds c
        let br ← encode.aarch64.b_cond .Le off
        encode.aarch64.A64Emitter.w e1 br) = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w1 ++ le32 w2 ∧
      decodeA64 w1 = some (.addSubImm true true false 27 27 (c.bv.setWidth 12)) ∧
      decodeA64 w2 = some (.bcond 13 (off.bv.setWidth 19)) := by
  have hr : mach.A64_REGS.reds = 27#u8 := by simp only [mach.A64_REGS]
  rw [hr]
  obtain ⟨e1, w1, he1, hb1, hd1⟩ := alu_ri_addsub_spec e true 27#u8 c h0 h1 (by omega)
  obtain ⟨w2, hw2, hd2⟩ := b_cond_spec .Le off
  obtain ⟨e2, he2, hb2⟩ := w_spec e1 w2 (by rw [hb1]; simp [le32]; omega)
  refine ⟨e2, w1, w2.bv, ?_, ?_, ?_, ?_⟩
  · simp only [addSubOp] at he1
    simp only [he1, hw2, he2, bind_ok]
  · rw [hb2, hb1, List.append_assoc]
  · rw [hd1]; rfl
  · rw [hd2]; rfl

/-- `cmp a, #imm` (`subs xzr, a, #imm`) for `0 ≤ imm < 4096`. -/
theorem cmp_ri_spec (e : encode.aarch64.A64Emitter) (a : Std.U8) (imm : Std.I32)
    (h0 : 0 ≤ imm.val) (h1 : imm.val < 4096) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.cmp_ri e a imm = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      decodeA64 w = some (.addSubImm true true false 31 (a.bv.setWidth 5)
        (imm.bv.setWidth 12)) := by
  obtain ⟨c0, c1, -, -⟩ := i32_cmp_facts imm
  unfold encode.aarch64.A64Emitter.cmp_ri
  simp only [↓reduceIte, c0.mpr h0, c1.mpr h1, lift, bind_ok]
  emit_one addsub_imm_spec true true encode.aarch64.XZR a (IScalar.hcast .U32 imm) false
  rw [hcast_u32_bv]; rfl

/-- Arithmetic / logical shift right by an immediate: `asr`/`lsr` = `sbfm`/`ubfm d, n, #s, #63`
with `s = amt mod 64`. -/
theorem shift3_right_spec (e : encode.aarch64.A64Emitter) (arith : Bool) (d n amt : Std.U8)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.A64Emitter.shift3 e (if arith then .Sar else .Shr) d n amt = ok e' ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      decodeA64 w = some (.bitfield arith (d.bv.setWidth 5) (n.bv.setWidth 5)
        (amt.bv.setWidth 6) 63) := by
  unfold encode.aarch64.A64Emitter.shift3
  have hs : ((UScalar.cast .U32 amt &&& 63#u32 : Std.U32).bv.setWidth 6) = amt.bv.setWidth 6 := by
    simp only [UScalar.cast, UScalar.bv_and, U32.ofNat_bv, BitVec.truncate_eq_setWidth,
      BitVec.zeroExtend_eq_setWidth, UScalarTy.U32_numBits_eq, UScalarTy.U8_numBits_eq]
    bitblast
  cases arith
  · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    emit_one ubfm_spec d n (UScalar.cast .U32 amt &&& 63#u32) 63#u32
    rw [hs]; rfl
  · simp only [↓reduceIte, lift, bind_ok]
    emit_one sbfm_spec d n (UScalar.cast .U32 amt &&& 63#u32) 63#u32
    rw [hs]; rfl

end BeamcProofs.A64
