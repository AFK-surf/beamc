/-
Workflow E, E3-In (x86-64): the per-op emitter's bytes implement each encoded straight op with
the run inside the bytes (`BlockInX86`), as `x86_emit_op_block` with the In block lemmas.
-/
import BeamcProofs.Sim.MachToIsa.X86BlockIn
import BeamcProofs.Sim.MachToIsa.X86EmitOp

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86

theorem x86_emit_loadIdxIn (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (d b x size : Std.U8)
    (hop : ops.val[i.val]? = some (.LoadIdx d b x size))
    (hd : d.val < 16) (hb : b.val < 16) (hx : x.val < 16) (hx4 : x.val ≠ 4)
    (h : e.buf.val.length + 6 ≤ U32.max) :
    ∃ e' bs, encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ bs ∧ bs.length ≤ 6 ∧
      BlockInX86 bs (effOp (.LoadIdx d b x size)) (EffPre (.LoadIdx d b x size)) := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  obtain ⟨bs, ⟨e', he', hb'⟩, hlen, hdec⟩ := load_idx_spec e d b x size hx hx4 h
  exact ⟨e', bs, by simp only [he', bind_ok], hb', hlen, x86_loadIdx_blockIn hd hb hx hdec⟩

private theorem not_fp_register (r : Std.U8) (hr : r.val < 16) : ¬ r ≥ mach.FPR_BASE := by
  change ¬ (mach.FPR_BASE : Std.U8).val ≤ r.val
  rw [show (mach.FPR_BASE : Std.U8).val = 32 by simp [mach.FPR_BASE]]
  omega

private theorem fp_register (r : Std.U8) (hr : X86Fpr r.val) : r ≥ mach.FPR_BASE := by
  change (mach.FPR_BASE : Std.U8).val ≤ r.val
  simpa [mach.FPR_BASE] using hr.1

private theorem mov_any_gpr (e : Em) (d s : Std.U8) (hd : d.val < 16) (hs : s.val < 16) :
    encode.x86_64.X86Emitter.mov_any e d s = encode.x86_64.X86Emitter.mov_rr e d s := by
  simp only [encode.x86_64.X86Emitter.mov_any, encode.x86_64.is_x, bind_ok,
    not_fp_register d hd, not_fp_register s hs,
    decide_false, Bool.false_eq_true, ite_false]

private theorem alu_rr_decoded (op : mach.AluOp) (d s : Std.U8) :
    (⟨0, true, aluOpcode op, (aluRegs op d s).1.bv.setWidth 4,
      some (.reg ((aluRegs op d s).2.bv.setWidth 4)), []⟩ : Inst) =
    x86RegAlu op (d.bv.setWidth 4) (s.bv.setWidth 4) := by
  cases op <;> rfl

private theorem imul_ri_spec (e : Em) (d : Std.U8) (imm : Std.I32)
    (h : e.buf.val.length + 7 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.alu_ri e .Mul d imm) e bs ∧ bs.length = 7 ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x69], d.bv.setWidth 4,
        some (.reg (d.bv.setWidth 4)), (le32 imm.bv).map (·.bv)⟩ := by
  unfold encode.x86_64.X86Emitter.alu_ri
  simp (config := {decide := true}) only [lift, bind_ok, ↓reduceIte]
  have hcast : (IScalar.hcast .U32 imm).bv = imm.bv := by
    simp only [IScalar.hcast]
    exact BitVec.signExtend_eq imm.bv
  refine ⟨_, emits_bind (bs2 := le32 imm.bv) (op_rr1_emits e true 105#u8 d d false (by omega)) (fun e1 he1 =>
    ?_), ?_, ?_⟩
  · have he := put_u32_emits e1 (IScalar.hcast .U32 imm) (by rw [he1, rexBytes_w]; simp; omega)
    simpa only [hcast] using he
  · rw [rexBytes_w]; simp [le32]
  · rw [rexBytes_w]
    simp only [List.map_cons, List.cons_append, List.nil_append, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
    rw [show ∀ (a b c : BitVec 8) (l : List (BitVec 8)), a :: b :: c :: l = [a, b, c] ++ l
      from fun _ _ _ _ => rfl]
    rw [decode_rex_op_rr _ _ _ _ (by simp only [rexByte]; bitblast)
      (by simp only [modrmRR]; bitblast) (by decide) (by simp [le32]; decide)]
    x86_fields

theorem x86_emit_op_straightIn (e : Em) (st : encode.x86_64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (op : mach.MachOp)
    (hop : ops.val[i.val]? = some op) (hs : Straight op) (hf : FragX86 op)
    (h : e.buf.val.length + 10 ≤ U32.max) :
    ∃ e' bs, encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ bs ∧ bs.length ≤ 10 ∧ BlockInX86 bs (effOp op) (EffPre op) := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i op hop, bind_ok]
  cases op with
  | MovRR d s =>
    rcases hf.1 with dg | df <;> rcases hf.2 with sg | sf
    · obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := mov_rr_spec e d s (by omega)
      refine ⟨e', bs, ?_, hb, by omega, x86_movRR_blockI dg sg hd⟩
      simp only [mov_any_gpr e d s dg sg, he, bind_ok]
    · obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ :=
        sse_rr_spec e 102#u8 true 126#u8 s d (by decide) (by decide) (by omega)
      exact ⟨e', bs, by simp only [encode.x86_64.X86Emitter.mov_any, encode.x86_64.is_x,
        not_fp_register d dg, fp_register s sf, encode.x86_64.X86Emitter.movq_r_x, bind_ok,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, he],
        hb, by omega, x86_movq_gf_blockIn dg sf hd⟩
    · obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ :=
        sse_rr_spec e 102#u8 true 110#u8 d s (by decide) (by decide) (by omega)
      exact ⟨e', bs, by simp only [encode.x86_64.X86Emitter.mov_any, encode.x86_64.is_x,
        fp_register d df, not_fp_register s sg, encode.x86_64.X86Emitter.movq_x_r, bind_ok,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, he],
        hb, by omega, x86_movq_fg_blockIn df sg hd⟩
    · obtain ⟨⟨e', he, hb⟩, hd⟩ := movaps_spec e d s (by omega)
      have hn := rr2Bytes_bound false 40#u8 d s false
      exact ⟨e', _, by simp [encode.x86_64.X86Emitter.mov_any, encode.x86_64.is_x,
        fp_register d df, fp_register s sf, he], hb, by omega, x86_movaps_blockIn df sf hd⟩
  | MovRI d imm =>
    obtain ⟨bs, x, ⟨e', he, hb⟩, hn, hd, hp, hi⟩ := mov_ri_spec e d imm h
    exact ⟨e', bs, by simp only [he, bind_ok], hb, hn, x86_movRI_blockI hf hd hp hi⟩
  | Load d b off =>
    rcases hf.1 with hg | hp
    · obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := load_full_spec e d b off (by omega)
      exact ⟨e', bs, by simp [encode.x86_64.is_x, not_fp_register d hg, he],
        hb, by omega, x86_load_blockI hg hf.2 hd⟩
    · obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := movsd_load_spec e d b off h
      exact ⟨e', bs, by simp [encode.x86_64.is_x, fp_register d hp, he],
        hb, hn, x86_load_sd_blockIn hp hf.2 hd⟩
  | Store d b off =>
    rcases hf.1 with hg | hp
    · obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := store_full_spec e d b off (by omega)
      exact ⟨e', bs, by simp [encode.x86_64.is_x, not_fp_register d hg, he],
        hb, by omega, x86_store_blockI hg hf.2 hd⟩
    · obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := movsd_store_spec e d b off h
      exact ⟨e', bs, by simp [encode.x86_64.is_x, fp_register d hp, he],
        hb, hn, x86_store_sd_blockIn hp hf.2 hd⟩
  | Lea d b off =>
    obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := lea_full_spec e d b off (by omega)
    exact ⟨e', bs, by simp only [he, bind_ok], hb, by omega, x86_lea_blockIn hf.1 hf.2 hd⟩
  | MulOvf d r =>
    obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := BeamcProofs.X86.alu_rr_spec e .Mul d r (by omega)
    rw [alu_rr_decoded] at hd
    exact ⟨e', bs, by simp only [he, bind_ok], hb, by simp [hn, aluOpcode],
      x86_mul_ovf_blockIn hf.1 hf.2 hd⟩
  | SetCC c d =>
    obtain ⟨e', he, hb⟩ := setcc_spec e c d (by omega)
    have h1 : (setCCBytes c d).length ≤ 4 := rr2Bytes_bound _ _ _ _ _
    have h2 : (movzxBytes d).length ≤ 4 := rr2Bytes_bound _ _ _ _ _
    exact ⟨e', _, by simp only [he, bind_ok], hb,
      by rw [List.length_append]; omega, x86_setcc_blockIn c d hf.1⟩
  | Shift op d amt =>
    obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := shift_spec e op d amt (by omega)
    exact ⟨e', bs, by simp only [he, bind_ok], hb, by omega, x86_shift_blockIn hf hd⟩
  | AluRR op d s =>
    obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := BeamcProofs.X86.alu_rr_spec e op d s (by omega)
    rw [alu_rr_decoded] at hd
    have hlen : (aluOpcode op).length ≤ 2 := by cases op <;> decide
    exact ⟨e', bs, by simp only [he, bind_ok], hb, by omega, x86_aluRR_blockIn hf.1 hf.2 hd⟩
  | AluRI op d imm =>
    by_cases hmul : op = .Mul
    · subst op
      obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := imul_ri_spec e d imm (by omega)
      exact ⟨e', bs, by simp only [he, bind_ok], hb, by omega,
        x86_imulRI_blockIn hf hd (x86_imulImm32 imm.bv)⟩
    · obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := BeamcProofs.X86.alu_ri_spec e op d imm hmul (by omega)
      have hlen : (immForm imm).2.length ≤ 4 := by unfold immForm; split <;> simp [le32]
      exact ⟨e', bs, by simp only [he, bind_ok], hb, by omega,
        x86_aluRI_blockI hf hmul hd (x86_immForm imm)⟩
  | FloatBin bin d a b =>
    obtain ⟨bs, ⟨e', he, hb⟩, hn, hblock⟩ := x86_float_bin_blockIn e bin d a b hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 h
    exact ⟨e', bs, by simp only [he, bind_ok], hb, hn, hblock⟩
  | FloatSqrt d a =>
    by_cases halias : d = a
    · subst a
      obtain ⟨bs, ⟨e', he, hbytes⟩, hlen, hdec⟩ := sqrtsd_spec e d d (by omega)
      exact ⟨e', bs, by simp [he], hbytes, by omega, x86_float_in_place_sqrt_blockIn hf.1 hdec⟩
    · obtain ⟨⟨mid, hm, hmid⟩, hd1⟩ := movaps_spec e d a (by omega)
      have hl := rr2Bytes_bound false 40#u8 d a false
      obtain ⟨bs, ⟨e', he, hbytes⟩, hlen, hd2⟩ := sqrtsd_spec mid d d (by
        rw [hmid, List.length_append]; omega)
      exact ⟨e', _, by simp [halias, hm, he], by simp [hbytes, hmid, List.append_assoc],
        by rw [List.length_append]; omega, x86_float_copy_sqrt_blockIn hf.1 hf.2 hd1 hd2⟩
  | IntToFloat d s =>
    obtain ⟨⟨e1, he1, hb1⟩, hd1⟩ := xorps_self_spec e d (by omega)
    have hlen := rr2Bytes_bound false 87#u8 d d false
    obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := cvtsi2sd_spec e1 d s (by rw [hb1, List.length_append]; omega)
    exact ⟨e', _, by simp only [he1, he, bind_ok], by simp [hb, hb1, List.append_assoc],
      by rw [List.length_append]; omega, x86_cleared_int_to_float_blockIn hf.1 hf.2 hd1 hd⟩
  | FloatToInt d s =>
    obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := cvttsd2si_spec e d s (by omega)
    exact ⟨e', bs, by simp only [he, bind_ok], hb, by omega, x86_float_to_int_blockIn hf.1 hf.2 hd⟩
  | Bswap d wide =>
    obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := bswap_spec e d wide hf (by omega)
    exact ⟨e', bs, by simp only [he, bind_ok], hb, by omega, x86_bswap_blockIn hf hd⟩
  | RorRI d amt =>
    obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := ror_ri_spec e d amt (by omega)
    exact ⟨e', bs, by simp only [he, bind_ok], hb, by omega, x86_ror_blockIn hf hd⟩
  | CmpRR a b =>
    obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := cmp_rr_spec e a b (by omega)
    exact ⟨e', bs, by simp only [he, bind_ok], hb, by omega, x86_cmpRR_blockIn hf.1 hf.2 hd⟩
  | CmpRI a imm =>
    obtain ⟨bs, ⟨e', he, hb⟩, hn, hd⟩ := cmp_ri_spec e a imm (by omega)
    have hlen : (immForm imm).2.length ≤ 4 := by unfold immForm; split <;> simp [le32]
    exact ⟨e', bs, by simp only [he, bind_ok], hb, by omega, x86_cmpRI_blockI hf hd (x86_immForm imm)⟩
  | _ => exact False.elim (by first | exact hs | exact hf)


/-- The extracted per-op emitter appends bytes that implement an encoded straight op. -/
theorem x86_emit_op_blockIn (e : Em) (st : encode.x86_64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (op : mach.MachOp)
    (hop : ops.val[i.val]? = some op) (hs : Straight op) (hf : EncodedX86 op)
    (h : e.buf.val.length + 10 ≤ U32.max) :
    ∃ e' bs, encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ bs ∧ BlockInX86 bs (effOp op) (EffPre op) := by
  cases op
  case LoadIdx d b x size =>
    obtain ⟨e', bs, run, bytes, _, block⟩ :=
      x86_emit_loadIdxIn e st ops i pb d b x size hop hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 (by omega)
    exact ⟨e', bs, run, bytes, block⟩
  case FloatCmp a b =>
    obtain ⟨bytes, ⟨e', he, hbytes⟩, _, dec⟩ := ucomisd_spec e a b (by omega)
    exact ⟨e', bytes, by simp only [encode.x86_64.emit_op, slice_index_ok' ops i _ hop, bind_ok, he],
      hbytes, x86_float_cmp_blockIn hf.1 hf.2 dec⟩
  all_goals
    obtain ⟨e', bs, run, bytes, _, block⟩ := x86_emit_op_straightIn e st ops i pb _ hop hs hf h
    exact ⟨e', bs, run, bytes, block⟩


/-- **The pinned debit's encoding** (`X86DebitEncoding`): the bytes `emit_op` appends for
`AluRI Sub r14 imm` decode to `sub r14, imm` in its `immForm`. -/
theorem x86_emit_op_debit (e : Em) (st : encode.x86_64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (op : mach.MachOp)
    (hop : ops.val[i.val]? = some op) {e' : Em} {st' : encode.x86_64.OpsState} {n : Std.Usize}
    {bs : List Std.U8}
    (run : encode.x86_64.emit_op e st ops i pb = ok (n, e', st'))
    (hbuf : e'.buf.val = e.buf.val ++ bs) (h : e.buf.val.length + 10 ≤ U32.max) :
    X86DebitEncoding op bs := by
  intro imm hsub
  subst hsub
  obtain ⟨bs2, ⟨e2, he2, hb2⟩, -, hd⟩ :=
    BeamcProofs.X86.alu_ri_spec e .Sub 14#u8 imm (fun hc => mach.AluOp.noConfusion hc) (by omega)
  unfold encode.x86_64.emit_op at run
  rw [slice_index_ok' ops i _ hop, bind_ok] at run
  simp only [he2, bind_ok] at run
  have hr := Result.ok_injective run
  simp only [Prod.mk.injEq] at hr
  obtain ⟨-, rfl, -⟩ := hr
  have : bs = bs2 := by
    rw [hbuf] at hb2
    exact (List.append_cancel_left hb2).symm ▸ rfl
  subst this
  rw [hd]
  rfl

end BeamcProofs.Sim
