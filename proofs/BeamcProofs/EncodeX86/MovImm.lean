/- Decoding the three x86-64 immediate move encodings. -/
import BeamcProofs.EncodeX86.Emitter
import BeamcProofs.EncodeX86.DecodeWords

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.X86

open beamc_core BeamcProofs

private theorem le64_roundtrip (w : BitVec 64) :
    (w >>> 56).setWidth 8 ++ (w >>> 48).setWidth 8 ++ (w >>> 40).setWidth 8 ++
    (w >>> 32).setWidth 8 ++ (w >>> 24).setWidth 8 ++ (w >>> 16).setWidth 8 ++
    (w >>> 8).setWidth 8 ++ w.setWidth 8 = w := by
  rw [BitVec.setWidth_eq_extractLsb' (x := w) (by decide : 8 ≤ 64)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  repeat' rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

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
      decodeX86 (bs.map (·.bv)) = some i ∧ i.pfx = 0 ∧ movImm i = some (dst.bv.setWidth 4, imm.bv) := by
  have c1 : (1#i64 <<< 31#i32 : Result Std.I64) = ok 2147483648#i64 := by
    change IScalar.shiftLeft_IScalar (1#i64 : Std.I64) (31#i32 : Std.I32) = _
    simp only [IScalar.shiftLeft_IScalar, IScalar.shiftLeft,
      show (31#i32 : Std.I32).val = 31 by decide, show (31#i32 : Std.I32).toNat = 31 by decide,
      IScalarTy.I64_numBits_eq, Nat.reduceLT, ite_true]
    congr 1
  have c2 : (-. (2147483648#i64) : Result Std.I64) = ok (-2147483648)#i64 := by
    obtain ⟨z, hz, hv⟩ := ineg_ok (2147483648#i64 : Std.I64) (by decide)
    have hval : z.val = ((-2147483648)#i64 : Std.I64).val := hv.trans (by decide)
    rw [hz, IScalar.eq_of_val_eq hval]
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
        put_u32_emits e2 _ (by rw [he2, he1]; simp; omega))), by simp [le32]; omega, ?_, rfl, ?_⟩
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
      simp only [movImm, le32, List.map_cons, List.map_nil, true_and, ite_true, le32val_le32,
        UScalar.cast, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
        UScalarTy.U32_numBits_eq, UScalarTy.U64_numBits_eq, Option.some.injEq, Prod.mk.injEq, true_and,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      exact congrArg (BitVec.setWidth 64) (le32val_le32 y)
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
        decodeX86 (bs.map (·.bv)) = some i ∧ i.pfx = 0 ∧ movImm i = some (dst.bv.setWidth 4, imm.bv) := by
      refine ⟨_, ⟨0, true, [0xB8#8], dst.bv.setWidth 4, none, (le64 imm.bv).map (·.bv)⟩,
        emits_bind (rex_emits e true 0#u8 0#u8 dst false (by omega)) (fun e1 he1 =>
        emits_bind (b_emits e1 _ (by rw [he1, rexBytes_w]; simp; omega)) (fun e2 he2 =>
          put_u64_emits e2 _ (by rw [he2, he1, rexBytes_w]; simp; omega))),
        by rw [rexBytes_w]; simp [le64], ?_, rfl, ?_⟩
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
        exact le64_roundtrip imm.bv
    by_cases g : -2147483648 ≤ imm.bv.toInt
    · simp only [ge.mpr g, ite_true]
      by_cases l : imm.bv.toInt < 2147483648
      · simp only [lt.mpr l, ite_true]
        -- `mov r/m64, imm32` (`REX.W C7 /0 id`), sign-extended
        refine ⟨_, ⟨0, true, [0xC7#8], 0#4, some (.reg (dst.bv.setWidth 4)),
            (le32 (U32.bv (UScalar.cast .U32 imm))).map (·.bv)⟩,
          emits_bind (op_rr1_emits e true 199#u8 0#u8 dst false (by omega)) (fun e1 he1 =>
            put_u32_emits e1 _ (by rw [he1, rexBytes_w]; simp; omega)),
          by rw [rexBytes_w]; simp [le32], ?_, rfl, ?_⟩
        · rw [rexBytes_w]
          simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append,
            List.cons_append, List.nil_append, le32, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
          rw [show ∀ (a b c : BitVec 8) (l : List (BitVec 8)), a :: b :: c :: l = [a, b, c] ++ l
            from fun _ _ _ _ => rfl]
          rw [decode_rex_op_rr _ _ _ _ (by simp only [rexByte]; bitblast)
            (by simp only [modrmRR]; bitblast) (by decide)
            (by simp only [List.length_cons, List.length_nil]; decide)]
          x86_fields
        · simp only [movImm, le32, List.map_cons, List.map_nil, le32val_le32, true_and,
            Option.some.injEq, Prod.mk.injEq]
          simp (config := {decide := true}) only [ite_false, ite_true, and_self,
            Option.some.injEq, Prod.mk.injEq, true_and]
          simp only [false_and, ite_false, Option.some.injEq, Prod.mk.injEq, true_and]
          have hx : (U32.bv (UScalar.cast .U32 imm)) = imm.bv.setWidth 32 := by
            simp only [UScalar.cast, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
              UScalarTy.U32_numBits_eq]
          rw [hx]
          exact (congrArg (BitVec.signExtend 64) (le32val_le32 (imm.bv.setWidth 32))).trans
            (sext32_of_range imm.bv g l)
      · simp only [lt, l, ite_false]
        exact movabs
    · simp only [ge, g, ite_false]
      exact movabs

end BeamcProofs.X86
