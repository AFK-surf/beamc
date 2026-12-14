/-
Workflow E, E3-In (x86-64): the block lemmas of the local straight ops with their run inside the
block's bytes (`BlockInX86`): every step starts in the block and is the only step from its state.
Each is its `BlockX86` lemma with `x86_run_one` replaced by a forced single step
(`x86_step` + `x86_step_only`, outside the NaN case) and runs joined inside adjacent ranges.
-/
import BeamcProofs.Sim.MachToIsa.X86LocalCheck
import BeamcProofs.Sim.MachToIsa.X86BlockFloat
import BeamcProofs.Sim.MachToIsa.X86BlockShift
import BeamcProofs.Sim.MachToIsa.X86BlockBitops
import BeamcProofs.Sim.MachToIsa.X86BlockMul
import BeamcProofs.Sim.MachToIsa.X86BlockSetCC
import BeamcProofs.Sim.MachToIsa.X86BlockLoadIdx

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

/-! ## Combinators -/

theorem x86_bytes_pos_of_dec {bs : List Std.U8} {i : Inst}
    (h : decodeX86 (bs.map (·.bv)) = some i) : 0 < bs.length := by
  cases bs with
  | nil => simp [decodeX86] at h
  | cons _ _ => simp

/-- One instruction outside the NaN case, as a `BlockInX86`. -/
theorem x86_blockIn_one' {bs : List Std.U8} {i : Inst} {eff : MState → MState}
    {enabled : MState → Prop} (hdec : decodeX86 (bs.map (·.bv)) = some i)
    (hnn : ∀ (s : X86St) m, RegsRelX86 m s → enabled m → ¬ X86NanSelf s i)
    (hex : ∀ (s : X86St) m, RegsRelX86 m s → enabled m →
      ∃ s', ExecX86 bs.length s i s' ∧ s'.pc = s.pc + bs.length ∧ RegsRelX86 (eff m) s') :
    BlockInX86 bs eff enabled := by
  intro code s m hf hm he
  obtain ⟨s', hx, hpc, hr⟩ := hex s m hm he
  have hstep := x86_step hf hdec hx
  have hne := x86_bytes_pos_of_dec hdec
  exact ⟨s', RunWithin.single (Nat.le_refl _) (by omega) hstep
    (x86_step_only hf hdec (hnn s m hm he) hstep), hpc, hr⟩

/-- An instruction whose prefix is not `F2` is never the NaN case. -/
theorem x86_not_nanSelf_of_pfx_ne {s : X86St} {i : Inst} (h : i.pfx ≠ 0xF2) :
    ¬ X86NanSelf s i := by
  rintro ⟨_, _, rfl, _⟩
  exact h rfl

/-- An instruction whose opcode is not `0F 5C` is never the NaN case. -/
theorem x86_not_nanSelf_of_op_ne {s : X86St} {i : Inst} (h : i.op ≠ [0x0F, 0x5C]) :
    ¬ X86NanSelf s i := by
  rintro ⟨_, _, rfl, _⟩
  exact h rfl

/-- Two runs within adjacent ranges are a run within their union. -/
theorem x86_runWithin_append {code : List Std.U8} {a b c : Nat} {s1 s2 s3 : X86St}
    (h1 : RunWithin (x86LTS code) X86St.pc a b s1 s2)
    (h2 : RunWithin (x86LTS code) X86St.pc b c s2 s3) (hab : a ≤ b) (hbc : b ≤ c) :
    RunWithin (x86LTS code) X86St.pc a c s1 s3 :=
  (h1.mono (Nat.le_refl _) hbc).trans (h2.mono hab (Nat.le_refl _))

/-- Running two blocks back to back inside their bytes runs their composed effect. -/
theorem BlockInX86.seq {b1 b2 : List Std.U8} {f g : MState → MState}
    {en en1 en2 : MState → Prop}
    (h1 : BlockInX86 b1 f en1) (h2 : BlockInX86 b2 g en2) (hen : ∀ m, en m → en1 m ∧ en2 (f m)) :
    BlockInX86 (b1 ++ b2) (fun m => g (f m)) en := by
  intro code s m hall h hm
  obtain ⟨pre, post, hcode, hpc⟩ := hall
  have hb1 : X86BytesAt code s.pc b1 :=
    ⟨pre, b2 ++ post, by simpa [List.append_assoc] using hcode, hpc⟩
  obtain ⟨t, hrun, ht, hrel⟩ := h1 code s m hb1 h (hen m hm).1
  have hb2 : X86BytesAt code t.pc b2 :=
    ⟨pre ++ b1, post, by simpa [List.append_assoc] using hcode, by simp [ht, hpc]⟩
  obtain ⟨u, hr, hu, hfin⟩ := h2 code t (f m) hb2 hrel (hen m hm).2
  refine ⟨u, ?_, by rw [hu, ht, List.length_append, Nat.add_assoc], hfin⟩
  rw [ht] at hr
  rw [List.length_append, ← Nat.add_assoc]
  exact x86_runWithin_append hrun hr (by omega) (by omega)

theorem BlockInX86.mono {bs : List Std.U8} {f : MState → MState} {en en' : MState → Prop}
    (h : BlockInX86 bs f en) (hen : ∀ m, en' m → en m) : BlockInX86 bs f en' :=
  fun code s m hb hr hm => h code s m hb hr (hen m hm)

theorem BlockInX86.congr {bs : List Std.U8} {f g : MState → MState} {en : MState → Prop}
    (h : BlockInX86 bs f en) (hfg : ∀ m, en m → g m = f m) : BlockInX86 bs g en := by
  intro code s m hb hr hm
  rw [hfg m hm]
  exact h code s m hb hr hm

/-! ## Integer ops -/

theorem x86_cmp_relIn {m s} (h : RegsRelX86 m s) (a : Std.U8)
    (ha : a.val < 16) (b : BitVec 64) (n : Nat) :
    RegsRelX86 (effCmp a.val b m)
      (({ s with flags := x86SubFlags (s.r (a.bv.setWidth 4).toNat) b }).adv n) := by
  refine ⟨h.tracked, ?_, h.mem, by simp [effCmp, MState.setFlags], by simp [effCmp, MState.setFlags]⟩
  intro u v hv
  change some (m.regs a.val, b) = some (u, v) at hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
  simp only [X86St.adv, x86_reg4 a ha, h.regs a.val ha]

theorem x86_aluRR_blockIn {bs op d r} (hd : d.val < 16) (hr : r.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some (x86RegAlu op (d.bv.setWidth 4) (r.bv.setWidth 4))) :
    BlockInX86 bs (effOp (.AluRR op d r)) := by
  refine x86_blockIn_one' hdec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by
    cases op <;> simp [x86RegAlu])) ?_
  intro s m hm _
  refine ⟨_, ExecX86.aluRR, rfl, ?_⟩
  rw [x86_reg4 r hr, hm.regs r.val hr]
  exact x86_alu_rel hm op d hd (m.regs r.val) _

theorem x86_imulRI_blockIn {bs d imm bytes} (hd : d.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0x69], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), bytes⟩)
    (himm : x86ImulImm bytes = some (imm.bv.signExtend 64)) :
    BlockInX86 bs (effOp (.AluRI .Mul d imm)) := by
  refine x86_blockIn_one' hdec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp)) ?_
  intro s m hm _
  exact ⟨_, ExecX86.imulRI himm, rfl, x86_alu_rel hm .Mul d hd _ _⟩

theorem x86_cmpRR_blockIn {bs a b} (ha : a.val < 16) (hb : b.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x39], b.bv.setWidth 4,
      some (.reg (a.bv.setWidth 4)), []⟩) :
    BlockInX86 bs (effOp (.CmpRR a b)) := by
  refine x86_blockIn_one' hdec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp)) ?_
  intro s m hm _
  refine ⟨_, ExecX86.cmpRR, rfl, ?_⟩
  rw [x86_reg4 b hb, hm.regs b.val hb]
  exact x86_cmp_relIn hm a ha _ _

theorem x86_shift_blockIn {bs op d amt} (hd : d.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0xC1], (shiftDigit op).bv.setWidth 4, some (.reg (d.bv.setWidth 4)),
        [(amt &&& 63#u8).bv]⟩) : BlockInX86 bs (effOp (.Shift op d amt)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp)) ?_
  intro s m h _
  have hm : (amt &&& 63#u8).bv.toNat = amt.val % 64 := by
    change (amt &&& 63#u8).val = _
    rw [UScalar.val_and, show (63#u8 : Std.U8).val = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hn : (amt &&& 63#u8).bv.toNat % 64 = amt.val % 64 := by rw [hm, Nat.mod_mod]
  have hp : (s.shift op (d.bv.setWidth 4) (amt &&& 63#u8).bv).pc = s.pc := by
    simp only [X86St.shift]
    split <;> rfl
  refine ⟨_, ExecX86.shift, congrArg (· + bs.length) hp, ?_⟩
  simp only [effOp, X86St.shift, hn, x86_reg4 d hd, h.regs _ hd]
  by_cases hzero : amt.val % 64 = 0
  · have heq : shiftVal op (m.regs d.val) 0 = m.regs d.val := by
      cases op <;> simp [shiftVal]
    simp only [hzero, ite_true, MState.shift, ne_eq, not_true_eq_false, and_false, ite_false]
    rw [heq]
    refine ⟨?_, by simp [MState.setFlags], h.mem, by simp [MState.setFlags], by simp [MState.setFlags]⟩
    intro r hr
    simpa [X86St.adv, MState.set, MState.setFlags, Function.update] using h.tracked r hr
  · simp only [hzero, ite_false, MState.shift, ne_eq, not_false_eq_true, and_true]
    split
    · refine ⟨x86_write_regs h d _ hd, by simp [MState.setFlags], h.mem, by simp [MState.setFlags], ?_⟩
      intro src hsrc
      simp only [MState.setFlags, Option.some.injEq] at hsrc
      subst hsrc
      simp [X86FlagSrcAgree, X86St.adv]
    · exact ⟨x86_write_regs h d _ hd, by simp [MState.setFlags], h.mem, by simp [MState.setFlags],
        by simp [MState.setFlags]⟩

theorem x86_bswap_blockIn {bs d wide} (hd : d.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some ⟨0, wide, [0x0F, 0xC8], d.bv.setWidth 4, none, []⟩) :
    BlockInX86 bs (effOp (.Bswap d wide)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp)) ?_
  intro s m hm _
  refine ⟨_, ExecX86.bswap, rfl, ?_, ?_, hm.mem, hm.overflow, hm.xflags⟩
  · intro k hk
    simpa only [X86St.adv, effOp, x86_reg4 d hd, hm.regs d.val hd] using
      x86_write_regs hm d (bswapVal wide (m.regs d.val)) hd k hk
  · exact hm.cmp

theorem x86_ror_blockIn {bs d amt} (hd : d.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0xC1], 1, some (.reg (d.bv.setWidth 4)), [(amt &&& 63#u8).bv]⟩) :
    BlockInX86 bs (effOp (.RorRI d amt)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp)) ?_
  intro s m h _
  have hm : (amt &&& 63#u8).bv.toNat = amt.val % 64 := by
    change (amt &&& 63#u8).val = _
    rw [UScalar.val_and, show (63#u8 : Std.U8).val = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hn : (amt &&& 63#u8).bv.toNat % 64 = amt.val % 64 := by rw [hm, Nat.mod_mod]
  have hp : (s.ror (d.bv.setWidth 4) (amt &&& 63#u8).bv).pc = s.pc := by
    simp only [X86St.ror]
    split <;> rfl
  refine ⟨_, ExecX86.ror, congrArg (· + bs.length) hp, ?_⟩
  simp only [effOp, rorVal, X86St.ror, hn, x86_reg4 d hd, h.regs _ hd]
  split
  · rename_i hzero
    refine ⟨?_, by simp [MState.setFlags], h.mem, by simp [MState.setFlags], by simp [MState.setFlags]⟩
    intro r hr
    have heq : (m.regs d.val).rotateRight (amt.val % 64) = m.regs d.val := by
      rw [hzero]; simp [BitVec.rotateRight, BitVec.rotateRightAux]
    simpa [heq, X86St.adv, MState.set, MState.setFlags, Function.update] using h.tracked r hr
  · exact ⟨x86_write_regs h d _ hd, by simp [MState.setFlags], h.mem, by simp [MState.setFlags],
      by simp [MState.setFlags]⟩

theorem x86_mul_ovf_blockIn {bs : List Std.U8} {d r : Std.U8} (hd : d.val < 16) (hr : r.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some (x86RegAlu .Mul (d.bv.setWidth 4) (r.bv.setWidth 4))) :
    BlockInX86 bs (effOp (.MulOvf d r)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp [x86RegAlu])) ?_
  intro s m h _
  refine ⟨_, ExecX86.aluRR, rfl, ?_, ?_, h.mem, ?_, ?_⟩
  · have hreg := x86_write_regs h d (m.regs d.val * m.regs r.val) hd
    simpa only [X86St.adv, X86St.alu, x86_reg4 d hd, x86_reg4 r hr, h.regs _ hd, h.regs _ hr,
      aluVal, effOp, MState.mulOvf] using hreg
  · simp [effOp, MState.mulOvf]
  · intro v hv
    simpa only [X86St.adv, X86St.alu, x86AluFlags, x86_reg4 d hd, x86_reg4 r hr, h.regs _ hd,
      h.regs _ hr, effOp, MState.mulOvf] using hv
  · simp [effOp, MState.mulOvf]

/-! ## Memory -/

theorem x86_addr_relIn {m s} (h : RegsRelX86 m s) (b : Std.U8) (off : Std.I32)
    (hb : b.val < 16) : s.addr (b.bv.setWidth 4) off.bv = m.addr b.val off := by
  rw [X86St.addr, MState.addr, x86_reg4 b hb, h.regs _ hb]

theorem x86_load_sd_blockIn {bs d b off} (hd : X86Fpr d.val) (hb : b.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, false, [0x0F, 0x10], d.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩) :
    BlockInX86 bs (effOp (.Load d b off)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_op_ne (by simp)) ?_
  intro s m h _
  refine ⟨_, ExecX86.loadSD, rfl, ?_⟩
  change RegsRelX86 (m.load64 d.val b.val off)
    (s.writeXmm (d.bv.setWidth 4) (s.mem.read64 (s.addr (b.bv.setWidth 4) off.bv)))
  rw [x86_addr_relIn h b off hb, h.mem]
  exact xmm_write_keep h d _ hd

theorem x86_store_sd_blockIn {bs r b off} (hr : X86Fpr r.val) (hb : b.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, false, [0x0F, 0x11], r.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩) :
    BlockInX86 bs (effOp (.Store r b off)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_op_ne (by simp)) ?_
  intro s m h _
  refine ⟨_, ExecX86.storeSD, rfl, h.tracked, h.cmp, ?_, h.overflow, h.xflags⟩
  simp only [effOp, MState.store64, X86St.adv, x86_addr_relIn h b off hb, xmm_rel h hr, h.mem]

theorem x86_lea_blockIn {bs d b off} (hd : d.val < 16) (hb : b.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0x8D], d.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩) :
    BlockInX86 bs (effOp (.Lea d b off)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp)) ?_
  intro s m h _
  refine ⟨_, ExecX86.lea64, rfl, ?_⟩
  change RegsRelX86 (m.set d.val (m.addr b.val off))
    (s.write (d.bv.setWidth 4) (s.addr (b.bv.setWidth 4) off.bv))
  rw [x86_addr_relIn h b off hb]
  exact x86_write_keep h d _ hd

/-! ## Float -/

theorem x86_movaps_blockIn {bs d r} (hd : X86Fpr d.val) (hr : X86Fpr r.val)
    (dec : decodeX86 (bs.map (·.bv)) = some (movapsInst d r)) :
    BlockInX86 bs (effOp (.MovRR d r)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp [movapsInst])) ?_
  intro s m h _
  refine ⟨_, ExecX86.movaps, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h hr, X86St.adv] using xmm_write_keep h d (m.regs r.val) hd

theorem x86_movq_fg_blockIn {bs d r} (hd : X86Fpr d.val) (hr : r.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0x66, true, [0x0F, 0x6E], d.bv.setWidth 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    BlockInX86 bs (effOp (.MovRR d r)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp)) ?_
  intro s m h _
  refine ⟨_, ExecX86.movqFG, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, x86_reg4 r hr, h.regs _ hr, X86St.adv] using
    xmm_write_keep h d (m.regs r.val) hd

theorem x86_movq_gf_blockIn {bs d r} (hd : d.val < 16) (hr : X86Fpr r.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0x66, true, [0x0F, 0x7E], r.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩) :
    BlockInX86 bs (effOp (.MovRR d r)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp)) ?_
  intro s m h _
  refine ⟨_, ExecX86.movqGF, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h hr, X86St.adv] using x86_write_keep h d (m.regs r.val) hd

theorem x86_int_to_float_blockIn {bs d r} (hd : X86Fpr d.val) (hr : r.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, true, [0x0F, 0x2A], d.bv.setWidth 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    BlockInX86 bs (effOp (.IntToFloat d r)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_op_ne (by simp)) ?_
  intro s m h _
  refine ⟨_, ExecX86.cvtsi2sd, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, x86_reg4 r hr, h.regs _ hr, X86St.adv] using
    xmm_write_keep h d (F64.ofSigned (m.regs r.val)) hd

theorem x86_float_to_int_blockIn {bs d r} (hd : d.val < 16) (hr : X86Fpr r.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, true, [0x0F, 0x2C], d.bv.setWidth 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    BlockInX86 bs (effOp (.FloatToInt d r)) (EffPre (.FloatToInt d r)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_op_ne (by simp)) ?_
  intro s m h hv
  have hin : F64.truncInRange (s.xmm (r.bv.setWidth 4)) := by
    rw [xmm_rel h hr]
    exact hv
  refine ⟨_, ExecX86.cvttsd2si hin, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h hr, X86St.adv] using
    x86_write_keep h d (F64.truncWord (m.regs r.val)) hd

theorem x86_float_sd_blockIn {bs op d r} (hd : X86Fpr d.val) (hr : X86Fpr r.val)
    (dec : decodeX86 (bs.map (·.bv)) = some (floatSDInst op d r)) :
    BlockInX86 bs (effOp (.FloatBin op d d r)) (EffPre (.FloatBin op d d r)) := by
  have hvalid : ∀ (s : X86St) m, RegsRelX86 m s → EffPre (.FloatBin op d d r) m →
      F64.binEnabled op (s.xmm (d.bv.setWidth 4)) (s.xmm (r.bv.setWidth 4)) := by
    intro s m h hv
    rw [xmm_rel h hd, xmm_rel h hr]
    exact hv
  refine x86_blockIn_one' dec (fun s m h hv => x86_floatSD_not_nanSelf (hvalid s m h hv)) ?_
  intro s m h hv
  refine ⟨_, ExecX86.floatSD (hvalid s m h hv), rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h hd, xmm_rel h hr, X86St.adv] using
    xmm_write_keep h d (F64.binWord op (m.regs d.val) (m.regs r.val)) hd

theorem x86_sqrt_sd_blockIn {bs d a} (hd : X86Fpr d.val) (ha : X86Fpr a.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, false, [0x0F, 0x51], d.bv.setWidth 4, some (.reg (a.bv.setWidth 4)), []⟩) :
    BlockInX86 bs (effOp (.FloatSqrt d a)) (EffPre (.FloatSqrt d a)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_op_ne (by simp)) ?_
  intro s m h hv
  have hvalid : F64.sqrtEnabled (s.xmm (a.bv.setWidth 4)) := by
    rw [xmm_rel h ha]
    exact hv
  refine ⟨_, ExecX86.sqrtSD hvalid, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h ha, X86St.adv] using
    xmm_write_keep h d (F64.sqrtWord (m.regs a.val)) hd

theorem x86_float_cmp_blockIn {bs a b} (ha : X86Fpr a.val) (hb : X86Fpr b.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0x66, false, [0x0F, 0x2E], a.bv.setWidth 4, some (.reg (b.bv.setWidth 4)), []⟩) :
    BlockInX86 bs (effOp (.FloatCmp a b)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp)) ?_
  intro s m h _
  refine ⟨_, ExecX86.ucomisd, rfl, h.tracked, by simp [effOp, MState.fcmp,
    MState.setFlags], h.mem, by simp [effOp, MState.fcmp, MState.setFlags], ?_⟩
  intro src hs
  simp only [effOp, MState.fcmp, MState.setFlags, Option.some.injEq] at hs
  subst hs
  simp [X86FlagSrcAgree, X86St.adv, xmm_rel h ha, xmm_rel h hb]

theorem x86_xorps_self_blockIn {bs : List Std.U8} {d : Std.U8} (hd : X86Fpr d.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, false, [0x0F, 0x57], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩) :
    BlockInX86 bs (fun m => m.set d.val 0) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp)) ?_
  intro s m h _
  exact ⟨_, ExecX86.xorpsSelf, rfl, xmm_write_keep h d 0 hd⟩

theorem x86_cleared_int_to_float_blockIn {first second d r} (hd : X86Fpr d.val) (hr : r.val < 16)
    (hfirst : decodeX86 (first.map (·.bv)) = some
      ⟨0, false, [0x0F, 0x57], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩)
    (hsecond : decodeX86 (second.map (·.bv)) = some
      ⟨0xF2, true, [0x0F, 0x2A], d.bv.setWidth 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    BlockInX86 (first ++ second) (effOp (.IntToFloat d r)) := by
  have hne : r.val ≠ d.val := by have := hd.1; omega
  refine ((x86_xorps_self_blockIn hd hfirst).seq (x86_int_to_float_blockIn hd hr hsecond)
    (fun _ _ => ⟨trivial, trivial⟩)).congr ?_
  intro m _
  simp only [effOp, MState.set, Function.update_of_ne hne, update_update]

theorem x86_float_copy_sd_blockIn {first second op d a b}
    (hd : X86Fpr d.val) (ha : X86Fpr a.val) (hb : X86Fpr b.val) (hne : d ≠ b)
    (hfirst : decodeX86 (first.map (·.bv)) = some (movapsInst d a))
    (hsecond : decodeX86 (second.map (·.bv)) = some (floatSDInst op d b)) :
    BlockInX86 (first ++ second) (effOp (.FloatBin op d a b)) (EffPre (.FloatBin op d a b)) := by
  have hne' : b.val ≠ d.val := fun he => hne (UScalar.eq_of_val_eq he.symm)
  refine ((x86_movaps_blockIn hd ha hfirst).seq (x86_float_sd_blockIn hd hb hsecond)
    (fun m hv => ⟨trivial, ?_⟩)).congr ?_
  · simpa only [EffPre, effOp, MState.set, Function.update_self, Function.update_of_ne hne'] using hv
  · intro m _
    simp only [effOp, MState.set, Function.update_self, Function.update_of_ne hne', update_update]

theorem x86_float_copy_sqrt_blockIn {first second d a}
    (hd : X86Fpr d.val) (ha : X86Fpr a.val)
    (hfirst : decodeX86 (first.map (·.bv)) = some (movapsInst d a))
    (hsecond : decodeX86 (second.map (·.bv)) = some
      ⟨0xF2, false, [0x0F, 0x51], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩) :
    BlockInX86 (first ++ second) (effOp (.FloatSqrt d a)) (EffPre (.FloatSqrt d a)) := by
  refine ((x86_movaps_blockIn hd ha hfirst).seq (x86_sqrt_sd_blockIn hd hd hsecond)
    (fun m hv => ⟨trivial, ?_⟩)).congr ?_
  · simpa only [EffPre, effOp, MState.set, Function.update_self] using hv
  · intro m _
    simp only [effOp, MState.set, Function.update_self, update_update]

theorem x86_float_in_place_sqrt_blockIn {bs d} (hd : X86Fpr d.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, false, [0x0F, 0x51], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩) :
    BlockInX86 bs (effOp (.FloatSqrt d d)) (EffPre (.FloatSqrt d d)) :=
  x86_sqrt_sd_blockIn hd hd dec

/-! ## `SetCC`, `LoadIdx` -/

theorem x86_low_byteIn (old : BitVec 64) (byte : BitVec 8) :
    ((old &&& ~~~(255#64)) ||| byte.setWidth 64).setWidth 8 = byte := by
  bitblast

theorem x86_setcc_blockIn (c : mach.Cond) (d : Std.U8) (hd : d.val < 16) :
    BlockInX86 (setCCBytes c d ++ movzxBytes d) (effOp (.SetCC c d)) (EffPre (.SetCC c d)) := by
  intro code s m hbytes hrel hen
  have hex : ∃ r, m.condition c = some r := by
    cases hcond : m.condition c with
    | none => simp [EffPre, hcond] at hen
    | some r => exact ⟨r, rfl⟩
  obtain ⟨r, hc⟩ := hex
  let b1 := setCCBytes c d
  let b2 := movzxBytes d
  let reg := d.bv.setWidth 4
  let byte : BitVec 8 := if r then 1 else 0
  let mid := (s.writeLow8 reg byte).adv b1.length
  let fin := (mid.write reg (boolWord r)).adv b2.length
  obtain ⟨pre, post, hcode, hp⟩ := hbytes
  have h1 : X86BytesAt code s.pc b1 := ⟨pre, b2 ++ post, by simpa [List.append_assoc] using hcode, hp⟩
  have hmidpc : mid.pc = s.pc + b1.length := by
    simp [mid, X86St.adv, X86St.writeLow8, X86St.write]
  have h2 : X86BytesAt code mid.pc b2 := ⟨pre ++ b1, post, by simpa [List.append_assoc] using hcode,
    by simp [mid, X86St.adv, X86St.writeLow8, X86St.write, hp]⟩
  have hcc : (condX86 c).toNat < 16 := by cases c <;> decide
  have hlow : reg.toNat < 4 ∨ 8 ≤ reg.toNat ∨ b1.length = 4 := by
    simpa only [reg, x86_reg4 d hd] using setCC_low_encoding c d hd
  have dec1 := setCC_bytes_decode c d
  have dec2 := movzx_bytes_decode d
  have hstep1 := x86_step h1 dec1 (ExecX86.setCC hcc hlow (x86_condition hrel hc))
  have hbyte : (mid.r reg.toNat).setWidth 8 = byte := by
    simp only [mid, X86St.adv, X86St.writeLow8, X86St.write, Function.update_self, x86_low_byteIn]
  have hw : byte.setWidth 64 = boolWord r := by cases r <;> rfl
  have hx2 : ExecX86 b2.length mid
      ⟨0, true, [0x0F, 0xB6], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩ fin := by
    have := ExecX86.movzx8 (n := b2.length) (s := mid) (d := reg) (r := reg)
    simpa only [hbyte, hw, fin] using this
  have hstep2 := x86_step h2 dec2 hx2
  have hpos1 : 0 < b1.length := x86_bytes_pos_of_dec dec1
  have hpos2 : 0 < b2.length := x86_bytes_pos_of_dec dec2
  have hpos2' : 0 < (movzxBytes d).length := x86_bytes_pos_of_dec dec2
  have hpos1' : 0 < (setCCBytes c d).length := x86_bytes_pos_of_dec dec1
  have run1 : RunWithin (x86LTS code) X86St.pc s.pc (s.pc + b1.length) s mid :=
    RunWithin.single (Nat.le_refl _) (by omega) hstep1
      (x86_step_only h1 dec1 (x86_not_nanSelf_of_pfx_ne (by simp)) hstep1)
  have run2 : RunWithin (x86LTS code) X86St.pc (s.pc + b1.length)
      (s.pc + b1.length + b2.length) mid fin := by
    rw [← hmidpc]
    exact RunWithin.single (Nat.le_refl _) (by omega) hstep2
      (x86_step_only h2 dec2 (x86_not_nanSelf_of_pfx_ne (by simp)) hstep2)
  have e1 : b1.length = (setCCBytes c d).length := rfl
  have e2 : b2.length = (movzxBytes d).length := rfl
  refine ⟨fin, ?_, ?_, ?_⟩
  · rw [List.length_append, ← Nat.add_assoc]
    exact x86_runWithin_append run1 run2 (by omega) (by omega)
  · simp [fin, mid, b1, b2, X86St.adv, X86St.writeLow8, X86St.write, Nat.add_assoc]
  · simp only [effOp, hc, Option.elim, fin, mid, X86St.adv, X86St.writeLow8, X86St.write,
      reg, x86_reg4 d hd, update_update]
    simpa only [RegsRelX86, X86St.write, x86_reg4 d hd] using
      x86_write_keep hrel d (boolWord r) hd

theorem x86_u8_litIn {x : Std.U8} {k : Nat} (h : x.val = k) (hk : k < 256) :
    x = ⟨BitVec.ofNat 8 k⟩ := by
  apply UScalar.eq_of_val_eq
  rw [h]; show k = (BitVec.ofNat 8 k).toNat; rw [BitVec.toNat_ofNat]; omega

theorem x86_loadIdx_blockIn {bs : List Std.U8} {d b i size : Std.U8} (hd : d.val < 16)
    (hb : b.val < 16) (hi : i.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some (loadIdxInst d b i size)) :
    BlockInX86 bs (effOp (.LoadIdx d b i size)) (EffPre (.LoadIdx d b i size)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp [loadIdxInst])) ?_
  intro s m h hpre
  have haddr : s.addrIdx (b.bv.setWidth 4) (i.bv.setWidth 4) 0 = m.regs b.val + m.regs i.val := by
    rw [X86St.addrIdx, x86_reg4 b hb, x86_reg4 i hi, h.regs _ hb, h.regs _ hi]
    simp
  have keep := x86_write_keep h d (m.mem.readSized (m.regs b.val + m.regs i.val) size.val) hd
  change LoadIdxSize size at hpre
  rcases hpre with h1 | h2 | h4 | h8
  · have hs := x86_u8_litIn h1 (by decide); subst hs
    refine ⟨_, ExecX86.movzxIdx8, rfl, ?_⟩
    rw [haddr, h.mem]; exact keep
  · have hs := x86_u8_litIn h2 (by decide); subst hs
    refine ⟨_, ExecX86.movzxIdx16, rfl, ?_⟩
    rw [haddr, h.mem]; exact keep
  · have hs := x86_u8_litIn h4 (by decide); subst hs
    refine ⟨_, ExecX86.loadIdx32, rfl, ?_⟩
    rw [haddr, h.mem]; exact keep
  · have hs := x86_u8_litIn h8 (by decide); subst hs
    refine ⟨_, ExecX86.loadIdx64, rfl, ?_⟩
    rw [haddr, h.mem]; exact keep

/-! ## `FloatBin` through the emitter -/

theorem x86_bin_commuteIn (op : mach.FloatBin) (a b : BitVec 64) (h : floatCommutes op = true) :
    F64.binWord op a b = F64.binWord op b a ∧
      (F64.binEnabled op a b ↔ F64.binEnabled op b a) := by
  cases op
  · exact ⟨F64.binWord_add_comm a b, by simp [F64.binEnabled, and_comm]⟩
  · cases h
  · exact ⟨F64.binWord_mul_comm a b, by simp [F64.binEnabled, and_comm]⟩
  · cases h

theorem x86_float_bin_pathsIn (e : Em) (op : mach.FloatBin) (d a b : Std.U8)
    (h : X86FloatBinLegal op d a b) :
    e.float_bin op d a b =
      if d = a then e.float_sd op d b
      else if d = b then e.float_sd op d a
      else Aeneas.Std.bind (e.movaps d a) (fun mid => mid.float_sd op d b) := by
  let isAdd := match op with | .Add => true | _ => false
  have hAdd : mach.FloatBin.Insts.CoreCmpPartialEqFloatBin.eq op .Add = ok isAdd := by
    cases op <;>
      simp (config := {decide := true}) [isAdd, mach.FloatBin.Insts.CoreCmpPartialEqFloatBin.eq,
        mach.FloatBin.read_discriminant]
  have hComm : (if isAdd then ok true else mach.FloatBin.Insts.CoreCmpPartialEqFloatBin.eq op .Mul) =
      ok (floatCommutes op) := by
    cases op <;>
      simp (config := {decide := true}) [isAdd, floatCommutes, mach.FloatBin.Insts.CoreCmpPartialEqFloatBin.eq,
        mach.FloatBin.read_discriminant]
  unfold encode.x86_64.X86Emitter.float_bin
  rw [hAdd, bind_ok, hComm, bind_ok]
  by_cases ha : d = a
  · simp only [ite_eq_left ha]
  · by_cases hb : d = b
    · have comm := (h.resolve_left ha).resolve_left (fun hne => hne hb)
      simp only [ite_eq_right ha, ite_eq_left hb, comm, ↓reduceIte]
    · simp only [ite_eq_right ha, ite_eq_right hb, bne_iff_ne.mpr hb, ↓reduceIte]

theorem x86_float_bin_blockIn (e : Em) (op : mach.FloatBin) (d a b : Std.U8)
    (hd : X86Fpr d.val) (ha : X86Fpr a.val) (hb : X86Fpr b.val) (hlegal : X86FloatBinLegal op d a b)
    (h : e.buf.val.length + 10 ≤ U32.max) :
    ∃ bs, Emits (e.float_bin op d a b) e bs ∧ bs.length ≤ 10 ∧
      BlockInX86 bs (effOp (.FloatBin op d a b)) (EffPre (.FloatBin op d a b)) := by
  rw [x86_float_bin_pathsIn e op d a b hlegal]
  by_cases hda : d = a
  · subst a
    rw [ite_eq_left (rfl : d = d)]
    obtain ⟨bs, he, hl, hdec⟩ := float_sd_spec e op d b (by omega)
    exact ⟨bs, he, by omega, x86_float_sd_blockIn hd hb hdec⟩
  · rw [ite_eq_right hda]
    by_cases hdb : d = b
    · have hcomm := (hlegal.resolve_left hda).resolve_left (fun hne => hne hdb)
      subst b
      rw [ite_eq_left (rfl : d = d)]
      obtain ⟨bs, he, hl, hdec⟩ := float_sd_spec e op d a (by omega)
      refine ⟨bs, he, by omega, ?_⟩
      intro code s m hbytes hr hv
      obtain ⟨u, hrun, hu, hfin⟩ := x86_float_sd_blockIn hd ha hdec code s m hbytes hr
        ((x86_bin_commuteIn op (m.regs a.val) (m.regs d.val) hcomm).2.mp hv)
      exact ⟨u, hrun, hu, by
        simpa only [effOp, (x86_bin_commuteIn op (m.regs d.val) (m.regs a.val) hcomm).1] using hfin⟩
    · rw [ite_eq_right hdb]
      let first := rr2Bytes false 40#u8 d a false
      have hl := rr2Bytes_bound false 40#u8 d a false
      obtain ⟨⟨mid, hm, hmid⟩, hd1⟩ := movaps_spec e d a (by omega)
      obtain ⟨second, ⟨e', he, hbytes⟩, hl2, hd2⟩ := float_sd_spec mid op d b (by
        rw [hmid, List.length_append]; omega)
      exact ⟨first ++ second, ⟨e', by rw [hm, bind_ok, he], by simp [first, hbytes, hmid, List.append_assoc]⟩,
        by simp only [first, List.length_append]; omega, x86_float_copy_sd_blockIn hd ha hb hdb hd1 hd2⟩

/-! ## The `X86LocalCheck` In lemmas without the length premise -/

theorem x86_movRR_blockI {bs d r} (hd : d.val < 16) (hr : r.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x89], r.bv.setWidth 4,
      some (.reg (d.bv.setWidth 4)), []⟩) :
    BlockInX86 bs (effOp (.MovRR d r)) :=
  x86_movRR_blockIn hd hr (x86_bytes_pos_of_dec hdec) hdec

theorem x86_movRI_blockI {bs i d v} (hd : d.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some i) (hpfx : i.pfx = 0)
    (himm : movImm i = some (d.bv.setWidth 4, v.bv)) :
    BlockInX86 bs (effOp (.MovRI d v)) :=
  x86_movRI_blockIn hd (x86_bytes_pos_of_dec hdec) hdec hpfx himm

theorem x86_aluRI_blockI {bs op d imm opcode bytes} (hd : d.val < 16) (hop : op ≠ .Mul)
    (hdec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [opcode], (aluDigit op).bv.setWidth 4, some (.reg (d.bv.setWidth 4)), bytes⟩)
    (himm : x86Imm opcode bytes = some (imm.bv.signExtend 64)) :
    BlockInX86 bs (effOp (.AluRI op d imm)) :=
  x86_aluRI_blockIn hd hop (x86_bytes_pos_of_dec hdec) hdec himm

theorem x86_cmpRI_blockI {bs a imm opcode bytes} (ha : a.val < 16)
    (hdec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [opcode], 7, some (.reg (a.bv.setWidth 4)), bytes⟩)
    (himm : x86Imm opcode bytes = some (imm.bv.signExtend 64)) :
    BlockInX86 bs (effOp (.CmpRI a imm)) :=
  x86_cmpRI_blockIn ha (x86_bytes_pos_of_dec hdec) hdec himm

theorem x86_load_blockI {bs d b off} (hd : d.val < 16) (hb : b.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0x8B], d.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩) :
    BlockInX86 bs (effOp (.Load d b off)) :=
  x86_load_blockIn hd hb (x86_bytes_pos_of_dec dec) dec

theorem x86_store_blockI {bs r b off} (hr : r.val < 16) (hb : b.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0, true, [0x89], r.bv.setWidth 4, some (.mem (b.bv.setWidth 4) off.bv), []⟩) :
    BlockInX86 bs (effOp (.Store r b off)) :=
  x86_store_blockIn hr hb (x86_bytes_pos_of_dec dec) dec

end BeamcProofs.Sim
