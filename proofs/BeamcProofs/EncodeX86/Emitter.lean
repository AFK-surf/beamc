/-
x86-64 emitter correctness: each `X86Emitter` method used by instruction selection appends the
bytes of exactly the intended instruction (decoded by `decodeX86`, `BeamcProofs.EncodeX86`),
never fails while the buffer stays below `U32.max` bytes, and has the expected length.
-/
import BeamcProofs.EncodeX86

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.X86

open beamc_core BeamcProofs

theorem hcast_u8_bv (x : Std.I32) : U8.bv (IScalar.hcast .U8 x) = x.bv.setWidth 8 := by
  simp only [IScalar.hcast]; exact BitVec.signExtend_eq_setWidth_of_le _ (by decide)

theorem hcast_u32_bv (x : Std.I32) : U32.bv (IScalar.hcast .U32 x) = x.bv := by
  simp only [IScalar.hcast]; exact BitVec.signExtend_eq x.bv

/-- Operand fields of a decoded instruction against the emitter's register arguments. -/
macro "x86_fields" : tactic => `(tactic| (
  simp only [Option.some.injEq, Inst.mk.injEq, RM.reg.injEq, RM.mem.injEq, true_and, and_true]
  repeat' constructor
  all_goals first
    | rfl
    | (simp only [rexByte, modrmRR, ite_true, ite_false, Bool.false_eq_true, U8.ofNat_bv,
        UScalarTy.U8_numBits_eq, hcast_u32_bv]; bitblast)
    | (simp [rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth])))

/-- One `REX.W op /r` register-register instruction emitted by `op_rr` (1-byte opcode `a`). -/
macro "x86_rr1 " a:term ", " reg:term ", " rm:term : tactic => `(tactic| (
  refine ⟨_, op_rr1_emits _ true $a $reg $rm false (by assumption), ?_, ?_⟩
  · rw [rexBytes_w]; rfl
  · rw [rexBytes_w]
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, U8.ofNat_bv,
      UScalarTy.U8_numBits_eq]
    rw [show ∀ a b c : BitVec 8, [a, b, c] = [a, b, c] ++ [] from fun _ _ _ => rfl]
    rw [decode_rex_op_rr _ _ _ [] (by simp only [rexByte]; bitblast)
      (by simp only [modrmRR]; bitblast) (by decide) (by decide)]
    x86_fields))

/-- `ADD`/`SUB`/`AND`/`OR`/`XOR r/m64, r64` (`01`/`29`/`21`/`09`/`31 /r`) and
`IMUL r64, r/m64` (`0F AF /r`). -/
def aluOpcode : mach.AluOp → List (BitVec 8)
  | .Add => [0x01] | .Sub => [0x29] | .And => [0x21] | .Or => [0x09] | .Xor => [0x31]
  | .Mul => [0x0F, 0xAF]

/-- `(ModR/M reg, ModR/M r/m)` of `alu_rr op dst src`: `(src, dst)`, or `(dst, src)` for `imul`. -/
def aluRegs (op : mach.AluOp) (dst src : Std.U8) : Std.U8 × Std.U8 :=
  match op with
  | .Mul => (dst, src)
  | _ => (src, dst)

theorem mov_rr_spec (e : Em) (dst src : Std.U8) (h : e.buf.val.length + 3 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.mov_rr e dst src) e bs ∧ bs.length = 3 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x89], src.bv.setWidth 4,
        some (.reg (dst.bv.setWidth 4)), []⟩ := by
  unfold encode.x86_64.X86Emitter.mov_rr
  simp only [lift, bind_ok]
  refine ⟨_, op_rr1_emits e true 137#u8 src dst false h, ?_, ?_⟩
  · rw [rexBytes_w]; rfl
  · rw [rexBytes_w]
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, U8.ofNat_bv,
      UScalarTy.U8_numBits_eq]
    rw [show ∀ a b c : BitVec 8, [a, b, c] = [a, b, c] ++ [] from fun _ _ _ => rfl]
    rw [decode_rex_op_rr _ _ _ [] (by simp only [rexByte]; bitblast)
      (by simp only [modrmRR]; bitblast) (by decide) (by decide)]
    x86_fields

/-- `alu_rr op dst src`: `op r/m64=dst, r64=src` (`01`/`29`/`21`/`09`/`31 /r`), or
`imul r64=dst, r/m64=src` (`0F AF /r`). -/
theorem alu_rr_spec (e : Em) (op : mach.AluOp) (dst src : Std.U8)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.alu_rr e op dst src) e bs ∧
      bs.length = (aluOpcode op).length + 2 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, aluOpcode op,
        (aluRegs op dst src).1.bv.setWidth 4,
        some (.reg ((aluRegs op dst src).2.bv.setWidth 4)), []⟩ := by
  have h3 : e.buf.val.length + 3 ≤ U32.max := by omega
  unfold encode.x86_64.X86Emitter.alu_rr
  cases op <;> simp only [lift, bind_ok, aluOpcode, aluRegs]
  · x86_rr1 1#u8, src, dst
  · x86_rr1 41#u8, src, dst
  · x86_rr1 33#u8, src, dst
  · x86_rr1 9#u8, src, dst
  · x86_rr1 49#u8, src, dst
  · refine ⟨_, op_rr2_emits _ true 15#u8 175#u8 dst src false h, ?_, ?_⟩
    · rw [rexBytes_w]; rfl
    · rw [rexBytes_w]
      simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, U8.ofNat_bv,
        UScalarTy.U8_numBits_eq]
      rw [decode_rex_0f_rr _ _ _ (by simp only [rexByte]; bitblast)
        (by simp only [modrmRR]; bitblast) (by decide)]
      x86_fields

/-- `cmp_rr a b`: `CMP r/m64=a, r64=b` (`39 /r`, flags of `a - b`). -/
theorem cmp_rr_spec (e : Em) (a b : Std.U8) (h : e.buf.val.length + 3 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.cmp_rr e a b) e bs ∧ bs.length = 3 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x39], b.bv.setWidth 4,
        some (.reg (a.bv.setWidth 4)), []⟩ := by
  unfold encode.x86_64.X86Emitter.cmp_rr
  simp only [lift, bind_ok]
  x86_rr1 57#u8, b, a

theorem ret_spec (e : Em) (h : e.buf.val.length + 1 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.ret e) e [195#u8] ∧
      decodeX86 [0xC3#8] = some ⟨0, false, [0xC3], 0, none, []⟩ := by
  refine ⟨b_emits e _ h, by decide⟩

/-- Intended x86 condition code (`tttn`, SDM vol. 1 B.1.4.7) of each selector condition:
`O`=0, `NO`=1, `B`=2, `AE`=3, `E`=4, `NE`=5, `BE`=6, `A`=7, `P`=A, `NP`=B, `L`=C, `GE`=D,
`LE`=E, `G`=F (`MulOvf` is `O` after `imul`; `Unord`/`Ord` are `P`/`NP` after `ucomisd`). -/
def condX86 : mach.Cond → BitVec 8
  | .Ovf => 0x0 | .MulOvf => 0x0 | .NoOvf => 0x1 | .Ult => 0x2 | .Uge => 0x3 | .Eq => 0x4
  | .Ne => 0x5 | .Ule => 0x6 | .Ugt => 0x7 | .Unord => 0xA | .Ord => 0xB | .Lt => 0xC
  | .Ge => 0xD | .Le => 0xE | .Gt => 0xF

theorem x86_cond_code_spec (c : mach.Cond) :
    encode.x86_64.cond_code c = ok ⟨condX86 c⟩ := by
  cases c <;> rfl

theorem jcc_opcode (c : mach.Cond) :
    (128#u8 + (⟨condX86 c⟩ : Std.U8) : Result Std.U8) = ok ⟨0x80#8 ||| condX86 c⟩ := by
  cases c <;> rfl

/-- `jcc32 c`: `0F 80+cc rel32` with a zero placeholder (patched by the label fixups);
returns the offset of the rel32 field. -/
theorem jcc32_spec (e : Em) (c : mach.Cond) (h : e.buf.val.length + 6 ≤ U32.max) :
    ∃ p e', encode.x86_64.X86Emitter.jcc32 e c = ok (p, e') ∧
      p.val = e.buf.val.length + 2 ∧
      e'.buf.val = e.buf.val ++ ([15#u8, ⟨0x80#8 ||| condX86 c⟩] ++ le32 0#32) ∧
      decodeX86 (([15#u8, ⟨0x80#8 ||| condX86 c⟩] ++ le32 0#32).map (·.bv)) =
        some ⟨0, false, [0x0F, 0x80#8 ||| condX86 c], 0, none, [0, 0, 0, 0]⟩ := by
  unfold encode.x86_64.X86Emitter.jcc32
  obtain ⟨e1, he1, hb1⟩ := b_emits e 15#u8 (by omega)
  obtain ⟨e2, he2, hb2⟩ := b_emits e1 ⟨0x80#8 ||| condX86 c⟩ (by rw [hb1]; simp; omega)
  obtain ⟨v, hv, hbv⟩ := put_u32_ok e2.buf 0#u32 (by rw [hb2, hb1]; simp; omega)
  refine ⟨alloc.vec.Vec.len e2.buf, { buf := v }, ?_, ?_, ?_, ?_⟩
  · rw [he1, bind_ok, x86_cond_code_spec, bind_ok, jcc_opcode, bind_ok, he2, bind_ok, hv, bind_ok]
  · simp [hb2, hb1]
  · show v.val = _
    rw [hbv, hb2, hb1]; simp
  · cases c <;> decide

/-! ### Immediates -/

theorem cast_i64_val (x : Std.I32) : (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]
  have h1 := BitVec.two_mul_toInt_lt (x := I32.bv x)
  have h2 := BitVec.le_two_mul_toInt (x := I32.bv x)
  have hv : x.val = (I32.bv x).toInt := rfl
  simp only [IScalarTy.I64_numBits_eq, IScalarTy.I32_numBits_eq] at *
  rw [hv, show Min.min 64 32 = 32 from rfl]
  apply Int.bmod_eq_of_le <;> simp <;> omega

/-- Whether an `i32` immediate fits the sign-extended `imm8` form. -/
def fitsI8 (imm : Std.I32) : Prop := -128 ≤ imm.val ∧ imm.val ≤ 127

instance (imm : Std.I32) : Decidable (fitsI8 imm) := by unfold fitsI8; infer_instance

theorem fits_i8_spec (imm : Std.I32) :
    encode.x86_64.fits_i8 (IScalar.cast .I64 imm) = ok (decide (fitsI8 imm)) := by
  unfold encode.x86_64.fits_i8 fitsI8
  have h1 : ((-128)#i64 : Std.I64).val = -128 := by decide
  have h2 : (127#i64 : Std.I64).val = 127 := by decide
  have ge : (IScalar.cast .I64 imm >= (-128)#i64) ↔ -128 ≤ imm.val := by
    show ((-128)#i64 : Std.I64).val ≤ (IScalar.cast .I64 imm).val ↔ _
    rw [h1, cast_i64_val]
  have le : (IScalar.cast .I64 imm <= 127#i64) ↔ imm.val ≤ 127 := by
    show (IScalar.cast .I64 imm).val ≤ (127#i64 : Std.I64).val ↔ _
    rw [h2, cast_i64_val]
  by_cases a : -128 ≤ imm.val
  · simp only [eq_true (ge.mpr a), ite_true]
    congr 1
    by_cases b : imm.val ≤ 127 <;> simp [a, b, le]
  · simp only [eq_false (fun hc => a (ge.mp hc)), ite_false]
    simp [a]

/-- Opcode and immediate bytes of a group-1 `op r/m64, imm`: `83 /digit ib` when the immediate
fits a sign-extended byte, else `81 /digit id`. -/
def immForm (imm : Std.I32) : BitVec 8 × List (BitVec 8) :=
  if fitsI8 imm then (0x83, [imm.bv.setWidth 8]) else (0x81, (le32 imm.bv).map (·.bv))

/-- `alu_digit_ri digit dst imm`: `REX.W 83/81 /digit` with register operand `dst` and the
`imm8`/`imm32` immediate. -/
theorem alu_digit_ri_spec (e : Em) (digit dst : Std.U8) (imm : Std.I32)
    (h : e.buf.val.length + 7 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.alu_digit_ri e digit dst imm) e bs ∧
      bs.length = 3 + (immForm imm).2.length ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [(immForm imm).1], digit.bv.setWidth 4,
        some (.reg (dst.bv.setWidth 4)), (immForm imm).2⟩ := by
  have hl := rexBytes_length true digit 0#u8 dst false
  unfold encode.x86_64.X86Emitter.alu_digit_ri immForm
  simp only [lift, bind_ok, fits_i8_spec]
  by_cases hf : fitsI8 imm
  · simp only [hf, decide_true, ite_true]
    refine ⟨_, emits_bind (op_rr1_emits e true 131#u8 digit dst false (by omega))
      (fun e1 he1 => b_emits e1 (IScalar.hcast .U8 imm) (by rw [he1]; simp; omega)), ?_, ?_⟩
    · rw [rexBytes_w]; rfl
    · rw [rexBytes_w]
      simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, U8.ofNat_bv,
        UScalarTy.U8_numBits_eq, List.singleton_append]
      rw [show ∀ a b c d : BitVec 8, [a, b, c, d] = [a, b, c] ++ [d] from fun _ _ _ _ => rfl]
      rw [decode_rex_op_rr _ _ _ _ (by simp only [rexByte]; bitblast)
        (by simp only [modrmRR]; bitblast) (by decide) (by rw [List.length_singleton]; decide)]
      rw [hcast_u8_bv]
      x86_fields
  · simp only [hf, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨_, emits_bind (op_rr1_emits e true 129#u8 digit dst false (by omega))
      (fun e1 he1 => put_u32_emits e1 (IScalar.hcast .U32 imm) (by rw [he1]; simp; omega)),
      ?_, ?_⟩
    · rw [rexBytes_w]; simp [le32]
    · rw [rexBytes_w, hcast_u32_bv]
      simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, U8.ofNat_bv,
        UScalarTy.U8_numBits_eq, List.singleton_append, List.map_append]
      rw [show ∀ (a b c : BitVec 8) (l : List (BitVec 8)), a :: b :: c :: l = [a, b, c] ++ l
        from fun _ _ _ _ => rfl]
      rw [decode_rex_op_rr _ _ _ _ (by simp only [rexByte]; bitblast)
        (by simp only [modrmRR]; bitblast) (by decide)
        (by simp only [List.length_map, le32, List.length_cons, List.length_nil]; decide)]
      x86_fields

/-- Group-1 `/digit` of each two-address ALU op (`ADD`=0, `OR`=1, `AND`=4, `SUB`=5, `XOR`=6). -/
def aluDigit : mach.AluOp → Std.U8
  | .Add => 0#u8 | .Or => 1#u8 | .And => 4#u8 | .Sub => 5#u8 | .Xor => 6#u8 | .Mul => 255#u8

/-- `alu_ri op dst imm` (`op ≠ Mul`): `REX.W 83/81 /digit(op)` on `dst` with the immediate. -/
theorem alu_ri_spec (e : Em) (op : mach.AluOp) (dst : Std.U8) (imm : Std.I32)
    (hop : op ≠ .Mul) (h : e.buf.val.length + 7 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.alu_ri e op dst imm) e bs ∧
      bs.length = 3 + (immForm imm).2.length ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [(immForm imm).1],
        (aluDigit op).bv.setWidth 4, some (.reg (dst.bv.setWidth 4)), (immForm imm).2⟩ := by
  unfold encode.x86_64.X86Emitter.alu_ri
  cases op
  all_goals first
    | exact absurd rfl hop
    | (simp (config := {decide := true}) only [bind_ok, aluDigit, ↓reduceIte]
       exact alu_digit_ri_spec e _ dst imm h)

/-- `cmp_ri a imm`: `REX.W 83/81 /7` (`CMP r/m64, imm`). -/
theorem cmp_ri_spec (e : Em) (a : Std.U8) (imm : Std.I32) (h : e.buf.val.length + 7 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.cmp_ri e a imm) e bs ∧
      bs.length = 3 + (immForm imm).2.length ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [(immForm imm).1], 7,
        some (.reg (a.bv.setWidth 4)), (immForm imm).2⟩ := by
  unfold encode.x86_64.X86Emitter.cmp_ri
  exact alu_digit_ri_spec e 7#u8 a imm h

/-- The reduction check of every CFG cycle on x86-64 (`RedsCheck { cost = c }`):
`sub r14, c` on the ABI's pinned reductions register (`X86_REGS.reds = r14`, digit 5, so the
decoded `reg` field is `/5` and `r/m` is `r14`), then `jle rel32` to the yield slow path. -/
theorem reds_check_spec (e : Em) (c : Std.I32) (h : e.buf.val.length + 13 ≤ U32.max) :
    ∃ bs p e2,
      (do
        let e1 ← encode.x86_64.X86Emitter.alu_ri e .Sub mach.X86_REGS.reds c
        encode.x86_64.X86Emitter.jcc32 e1 .Le) = ok (p, e2) ∧
      e2.buf.val = e.buf.val ++ bs ++ ([15#u8, ⟨0x8E#8⟩] ++ le32 0#32) ∧
      bs.length = 3 + (immForm c).2.length ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [(immForm c).1], 5, some (.reg 14),
        (immForm c).2⟩ ∧
      decodeX86 (([15#u8, ⟨0x8E#8⟩] ++ le32 0#32).map (·.bv)) =
        some ⟨0, false, [0x0F, 0x8E], 0, none, [0, 0, 0, 0]⟩ := by
  have hr : mach.X86_REGS.reds = 14#u8 := by simp only [mach.X86_REGS]
  rw [hr]
  obtain ⟨bs, ⟨e1, he1, hb1⟩, hl, hd⟩ := alu_ri_spec e .Sub 14#u8 c (fun hc => mach.AluOp.noConfusion hc) (by omega)
  have hlen : (immForm c).2.length ≤ 4 := by unfold immForm; split <;> simp [le32]
  obtain ⟨p, e2, hj, -, hb2, hd2⟩ := jcc32_spec e1 .Le (by rw [hb1]; simp; omega)
  refine ⟨bs, p, e2, by rw [he1, bind_ok, hj], by rw [hb2, hb1]; rfl, hl, ?_, hd2⟩
  rw [hd]; rfl

/-! ### SSE2 scalar double -/

theorem sse_rr_emits (e : Em) (pfx : Std.U8) (w : Bool) (op reg rm : Std.U8)
    (h : e.buf.val.length + 5 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.sse_rr e pfx w op reg rm) e
      ([pfx] ++ (rexBytes w reg 0#u8 rm false ++ ([15#u8] ++ ([op] ++ [⟨modrmRR reg rm⟩])))) := by
  have hl := rexBytes_length w reg 0#u8 rm false
  unfold encode.x86_64.X86Emitter.sse_rr
  simp (disch := decide) only [ushl_lit, lift, bind_ok]
  refine emits_bind (b_emits e pfx (by omega)) (fun e1 he1 => ?_)
  refine emits_bind (rex_emits e1 w reg 0#u8 rm false (by rw [he1]; simp; omega))
    (fun e2 he2 => ?_)
  refine emits_bind (b_emits e2 15#u8 (by rw [he2, he1]; simp; omega)) (fun e3 he3 => ?_)
  refine emits_bind (b_emits e3 op (by rw [he3, he2, he1]; simp; omega)) (fun e4 he4 => ?_)
  refine emits_congr (b_emits e4 _ (by rw [he4, he3, he2, he1]; simp; omega)) ?_
  congr 1

/-- `sse_rr pfx w op xreg xrm`: `pfx [REX.W?] 0F op /r` with register operands; the decoded
`reg`/`r/m` are the low 4 bits of the operands (XMM or GPR numbers as the opcode requires). -/
theorem sse_rr_spec (e : Em) (pfx : Std.U8) (w : Bool) (op reg rm : Std.U8)
    (hp : (pfx.bv &&& 0xFF#8 = 0x66#8 ∨ pfx.bv &&& 0xFF#8 = 0xF2#8 ∨ pfx.bv &&& 0xFF#8 = 0xF3#8))
    (hk : ∀ w, kind w [0x0F#8, op.bv] = some (.modrm 0))
    (h : e.buf.val.length + 5 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.sse_rr e pfx w op reg rm) e bs ∧ bs.length ≤ 5 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨pfx.bv, w, [0x0F, op.bv], reg.bv.setWidth 4,
        some (.reg (rm.bv.setWidth 4)), []⟩ := by
  refine ⟨_, sse_rr_emits e pfx w op reg rm h, ?_, ?_⟩
  · have := rexBytes_length w reg 0#u8 rm false; simp; omega
  · unfold rexBytes
    by_cases hr : rexByte w reg 0#u8 rm ≠ 0x40#8 ∨ false = true
    · simp only [hr, ite_true, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.singleton_append, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
      rw [decode_sse_rex _ _ _ _ hp (by simp only [rexByte]; cases w <;> bitblast)
        (by simp only [modrmRR]; bitblast) hk]
      cases w <;> x86_fields
    · simp only [hr, ite_false, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.singleton_append, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
      simp only [ne_eq, Bool.false_eq_true, or_false, Decidable.not_not] at hr
      have b3 := congrArg (·.getLsbD 3) hr
      have b2 := congrArg (·.getLsbD 2) hr
      have b0 := congrArg (·.getLsbD 0) hr
      simp only [rexByte] at b3 b2 b0
      cases w <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight] at b3 b2 b0
      rw [decode_sse_norex _ _ _ hp (by simp only [modrmRR]; bitblast) hk]
      x86_fields

/-- Intended SSE2 opcode of each scalar-double operation (`F2 0F 58/5C/59/5E`). -/
def sdOpcode : mach.FloatBin → BitVec 8
  | .Add => 0x58 | .Sub => 0x5C | .Mul => 0x59 | .Div => 0x5E

/-- `addsd`/`subsd`/`mulsd`/`divsd xd, xs`. -/
theorem float_sd_spec (e : Em) (op : mach.FloatBin) (xd xs : Std.U8)
    (h : e.buf.val.length + 5 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.float_sd e op xd xs) e bs ∧ bs.length ≤ 5 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0xF2, false, [0x0F, sdOpcode op], xd.bv.setWidth 4,
        some (.reg (xs.bv.setWidth 4)), []⟩ := by
  unfold encode.x86_64.X86Emitter.float_sd
  cases op <;> simp only [bind_ok] <;>
    exact sse_rr_spec e _ false _ xd xs (by decide) (by decide) h

/-- `sqrtsd xd, xs` (`F2 0F 51 /r`). -/
theorem sqrtsd_spec (e : Em) (xd xs : Std.U8) (h : e.buf.val.length + 5 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.sqrtsd e xd xs) e bs ∧ bs.length ≤ 5 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0xF2, false, [0x0F, 0x51], xd.bv.setWidth 4,
        some (.reg (xs.bv.setWidth 4)), []⟩ :=
  sse_rr_spec e _ false _ xd xs (by decide) (by decide) h

/-- `ucomisd xa, xb` (`66 0F 2E /r`). -/
theorem ucomisd_spec (e : Em) (xa xb : Std.U8) (h : e.buf.val.length + 5 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.ucomisd e xa xb) e bs ∧ bs.length ≤ 5 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0x66, false, [0x0F, 0x2E], xa.bv.setWidth 4,
        some (.reg (xb.bv.setWidth 4)), []⟩ :=
  sse_rr_spec e _ false _ xa xb (by decide) (by decide) h

/-- `cvtsi2sd x, r64` (`F2 REX.W 0F 2A /r`). -/
theorem cvtsi2sd_spec (e : Em) (x r : Std.U8) (h : e.buf.val.length + 5 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.cvtsi2sd e x r) e bs ∧ bs.length ≤ 5 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0xF2, true, [0x0F, 0x2A], x.bv.setWidth 4,
        some (.reg (r.bv.setWidth 4)), []⟩ :=
  sse_rr_spec e _ true _ x r (by decide) (by decide) h

/-- `cvttsd2si r64, x` (`F2 REX.W 0F 2C /r`). -/
theorem cvttsd2si_spec (e : Em) (r x : Std.U8) (h : e.buf.val.length + 5 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.cvttsd2si e r x) e bs ∧ bs.length ≤ 5 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0xF2, true, [0x0F, 0x2C], r.bv.setWidth 4,
        some (.reg (x.bv.setWidth 4)), []⟩ :=
  sse_rr_spec e _ true _ r x (by decide) (by decide) h

/-! ### Memory operands -/

theorem disp8_sext (x : Std.I32) (hf : fitsI8 x) :
    (U8.bv (IScalar.hcast .U8 x)).signExtend 32 = x.bv := by
  rw [hcast_u8_bv]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_setWidth, Int.bmod_def]
  unfold fitsI8 at hf
  have hv : x.val = (I32.bv x).toInt := rfl
  rw [hv, BitVec.toInt_eq_toNat_cond] at hf
  rw [BitVec.toInt_eq_toNat_cond]
  have := (I32.bv x).isLt
  try simp only [IScalarTy.I32_numBits_eq] at *
  split_ifs at hf ⊢ <;> omega

/-- `op_mem` with a non-zero displacement and a base other than `rsp`/`r12` (no SIB):
`REX.W op /r` with `[base + disp8]` or `[base + disp32]`, decoding to the exact operands. -/
theorem op_mem1_spec (e : Em) (a reg base : Std.U8) (disp : Std.I32) (hd : disp.val ≠ 0)
    (hb : ¬ (base.bv &&& 7#8 = 4#8)) (hop : a.bv &&& 0xFF#8 ≠ 0x0F#8)
    (hk : kind true [a.bv] = some (.modrm 0)) (h : e.buf.val.length + 10 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.op_mem e true (Array.to_slice (Array.make 1#usize [a]))
      reg base disp) e bs ∧ bs.length = 3 + (if fitsI8 disp then 1 else 4) ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [a.bv], reg.bv.setWidth 4,
        some (.mem (base.bv.setWidth 4) disp.bv), []⟩ := by
  have hl := rexBytes_length true reg 0#u8 base false
  have hd0 : ¬ (IScalar.cast .I64 disp = 0#i64) := by
    intro hc; apply hd; rw [← cast_i64_val, hc]; decide
  have hb4 : ¬ ((base &&& 7#u8 : Std.U8) = 4#u8) := by
    intro hc; apply hb; have := congrArg U8.bv hc; simpa using this
  unfold encode.x86_64.X86Emitter.op_mem
  simp (disch := decide) only [ushl_lit, lift, bind_ok, hd0, ite_false, hb4, fits_i8_spec]
  by_cases hf : fitsI8 disp
  · simp only [hf, decide_true, ite_true]
    refine ⟨_, emits_bind (rex_emits e true reg 0#u8 base false (by omega)) (fun e1 he1 =>
      emits_bind (opcode1_emits e1 a (by rw [he1]; simp; omega)) (fun e2 he2 =>
      emits_bind (b_emits e2 _ (by rw [he2, he1]; simp; omega)) (fun e3 he3 =>
      b_emits e3 (IScalar.hcast .U8 disp) (by rw [he3, he2, he1]; simp; omega)))), ?_, ?_⟩
    · rw [rexBytes_w]; rfl
    · rw [rexBytes_w]
      simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
        List.singleton_append]
      rw [show ∀ a b c d : BitVec 8, [a, b, c, d] = [a, b, c] ++ [d] from fun _ _ _ _ => rfl]
      rw [decode_rex_op_mem _ _ _ _ (by simp only [rexByte]; bitblast)
        (by simp only [UScalar.bv_or, UScalar.bv_and, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
            intro hc; apply hb; rw [← hc]; bitblast) hop hk
        (Or.inl ⟨by simp only [UScalar.bv_or, UScalar.bv_and, U8.ofNat_bv,
          UScalarTy.U8_numBits_eq]; bitblast, rfl⟩)]
      simp only [dispVal, disp8_sext disp hf]
      x86_fields
  · simp only [hf, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨_, emits_bind (rex_emits e true reg 0#u8 base false (by omega)) (fun e1 he1 =>
      emits_bind (opcode1_emits e1 a (by rw [he1]; simp; omega)) (fun e2 he2 =>
      emits_bind (b_emits e2 _ (by rw [he2, he1]; simp; omega)) (fun e3 he3 =>
      put_u32_emits e3 (IScalar.hcast .U32 disp) (by rw [he3, he2, he1]; simp; omega)))), ?_, ?_⟩
    · rw [rexBytes_w]; simp [le32]
    · rw [rexBytes_w]
      simp only [List.map_cons, List.nil_append, List.cons_append, List.singleton_append,
        List.map_append]
      rw [show ∀ (a b c : BitVec 8) (l : List (BitVec 8)), a :: b :: c :: l = [a, b, c] ++ l
        from fun _ _ _ _ => rfl]
      rw [decode_rex_op_mem _ _ _ _ (by simp only [rexByte]; bitblast)
        (by simp only [UScalar.bv_or, UScalar.bv_and, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
            intro hc; apply hb; rw [← hc]; bitblast) hop hk
        (Or.inr ⟨by simp only [UScalar.bv_or, UScalar.bv_and, U8.ofNat_bv,
          UScalarTy.U8_numBits_eq]; bitblast, by simp [le32]⟩)]
      simp only [le32, List.map_cons, List.map_nil, dispVal, le32val]
      x86_fields

/-- `load dst, [base + disp]`: `REX.W 8B /r` (`mov r64, r/m64`). -/
theorem load_spec (e : Em) (dst base : Std.U8) (disp : Std.I32) (hd : disp.val ≠ 0)
    (hb : ¬ (base.bv &&& 7#8 = 4#8)) (h : e.buf.val.length + 10 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.load e dst base disp) e bs ∧
      bs.length = 3 + (if fitsI8 disp then 1 else 4) ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x8B], dst.bv.setWidth 4,
        some (.mem (base.bv.setWidth 4) disp.bv), []⟩ := by
  unfold encode.x86_64.X86Emitter.load
  simp only [lift, bind_ok]
  exact op_mem1_spec e 139#u8 dst base disp hd hb (by decide) (by decide) h

/-- `store src, [base + disp]`: `REX.W 89 /r` (`mov r/m64, r64`). -/
theorem store_spec (e : Em) (src base : Std.U8) (disp : Std.I32) (hd : disp.val ≠ 0)
    (hb : ¬ (base.bv &&& 7#8 = 4#8)) (h : e.buf.val.length + 10 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.store e src base disp) e bs ∧
      bs.length = 3 + (if fitsI8 disp then 1 else 4) ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x89], src.bv.setWidth 4,
        some (.mem (base.bv.setWidth 4) disp.bv), []⟩ := by
  unfold encode.x86_64.X86Emitter.store
  simp only [lift, bind_ok]
  exact op_mem1_spec e 137#u8 src base disp hd hb (by decide) (by decide) h

/-- `jmp32` / `call32`: `E9`/`E8 rel32` with a zero placeholder; returns the rel32 offset. -/
theorem jmp32_spec (e : Em) (h : e.buf.val.length + 5 ≤ U32.max) :
    ∃ p e', encode.x86_64.X86Emitter.jmp32 e = ok (p, e') ∧ p.val = e.buf.val.length + 1 ∧
      e'.buf.val = e.buf.val ++ ([233#u8] ++ le32 0#32) ∧
      decodeX86 (([233#u8] ++ le32 0#32).map (·.bv)) =
        some ⟨0, false, [0xE9], 0, none, [0, 0, 0, 0]⟩ := by
  unfold encode.x86_64.X86Emitter.jmp32
  obtain ⟨e1, he1, hb1⟩ := b_emits e 233#u8 (by omega)
  obtain ⟨v, hv, hbv⟩ := put_u32_ok e1.buf 0#u32 (by rw [hb1]; simp; omega)
  refine ⟨alloc.vec.Vec.len e1.buf, { buf := v }, ?_, ?_, ?_, by decide⟩
  · rw [he1, bind_ok, hv, bind_ok]
  · simp [hb1]
  · show v.val = _
    rw [hbv, hb1]; simp

theorem call32_spec (e : Em) (h : e.buf.val.length + 5 ≤ U32.max) :
    ∃ p e', encode.x86_64.X86Emitter.call32 e = ok (p, e') ∧ p.val = e.buf.val.length + 1 ∧
      e'.buf.val = e.buf.val ++ ([232#u8] ++ le32 0#32) ∧
      decodeX86 (([232#u8] ++ le32 0#32).map (·.bv)) =
        some ⟨0, false, [0xE8], 0, none, [0, 0, 0, 0]⟩ := by
  unfold encode.x86_64.X86Emitter.call32
  obtain ⟨e1, he1, hb1⟩ := b_emits e 232#u8 (by omega)
  obtain ⟨v, hv, hbv⟩ := put_u32_ok e1.buf 0#u32 (by rw [hb1]; simp; omega)
  refine ⟨alloc.vec.Vec.len e1.buf, { buf := v }, ?_, ?_, ?_, by decide⟩
  · rw [he1, bind_ok, hv, bind_ok]
  · simp [hb1]
  · show v.val = _
    rw [hbv, hb1]; simp

end BeamcProofs.X86
