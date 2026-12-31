/- Scalar conversions and bit-preserving FMOV between the scalar double and integer register files. -/
import BeamcProofs.Sim.MachToIsa.A64BlockMemory
import BeamcProofs.Sim.MachToIsa.A64Cond
import BeamcProofs.EncodeAArch64.Float

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.A64
open encode.aarch64 (A64Emitter OpsState)

theorem a64_fpr_tag (r : Std.U8) (h : A64Fpr r.val) : r ≥ mach.FPR_BASE := by
  change (mach.FPR_BASE : Std.U8).val ≤ r.val
  simpa [mach.FPR_BASE] using h.1

theorem a64_emit_float_move (e : A64Emitter) (st : OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (d n : Std.U8)
    (hop : ops.val[i.val]? = some (.MovRR d n))
    (hd : A64Tracked d.val) (hn : A64Tracked n.val) (hf : A64Fpr d.val ∨ A64Fpr n.val)
    (hb : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ BlockA64 [w] (effOp (.MovRR d n)) := by
  have gprTag (r : Std.U8) (hg : A64Reg r.val) : ¬ r ≥ mach.FPR_BASE := by
    change ¬ (mach.FPR_BASE : Std.U8).val ≤ r.val
    have := hg.1
    simp only [mach.FPR_BASE]
    change ¬ 32 ≤ r.val
    omega
  rcases hd with dg | df <;> rcases hn with ng | nf
  · have hdl := dg.1
    have hnl := ng.1
    unfold A64Fpr at hf
    rcases hf with hf | hf <;> omega
  · have inst : floatInst (.MovRR d n) = some (.fmovXD (d.bv.setWidth 5) (n.bv.setWidth 5)) := by
      simp [floatInst, gprTag d dg, a64_fpr_tag n nf]
    obtain ⟨e', w, he, bytes, dec⟩ := float_emit_op_spec e st ops i pb _ _ hop inst hb
    refine ⟨e', w, he, bytes, block_one dec fun s m h => ⟨_, ExecA64.fmovXD, by rw [wz_r5 s d dg.1]; rfl, ?_⟩⟩
    simpa only [RegsRel, effOp, A64St.adv, wz_r5 s d dg.1, d_rel h nf] using
      rel_write_keep h (.inl dg) (m.regs n.val)
  · have inst : floatInst (.MovRR d n) = some (.fmovDX (d.bv.setWidth 5) (n.bv.setWidth 5)) := by
      simp [floatInst, a64_fpr_tag d df, gprTag n ng]
    obtain ⟨e', w, he, bytes, dec⟩ := float_emit_op_spec e st ops i pb _ _ hop inst hb
    refine ⟨e', w, he, bytes, block_one dec fun s m h => ⟨_, ExecA64.fmovDX, rfl, ?_⟩⟩
    simpa only [RegsRel, effOp, A64St.adv, A64St.wd, d_reg5 d df, rel_reg h ng] using
      rel_write_keep h (.inr df) (m.regs n.val)
  · have inst : floatInst (.MovRR d n) = some (.fmovDD (d.bv.setWidth 5) (n.bv.setWidth 5)) := by
      simp [floatInst, a64_fpr_tag d df, a64_fpr_tag n nf]
    obtain ⟨e', w, he, bytes, dec⟩ := float_emit_op_spec e st ops i pb _ _ hop inst hb
    refine ⟨e', w, he, bytes, block_one dec fun s m h => ⟨_, ExecA64.fmovDD, rfl, ?_⟩⟩
    simpa only [RegsRel, effOp, A64St.adv, A64St.wd, d_reg5 d df, d_rel h nf] using
      rel_write_keep h (.inr df) (m.regs n.val)


theorem a64_int_to_float_block {w d r} (hd : A64Fpr d.val) (hr : A64Reg r.val)
    (dec : decodeA64 w = some (.scvtf (d.bv.setWidth 5) (r.bv.setWidth 5))) :
    BlockA64 [w] (effOp (.IntToFloat d r)) :=
  block_one dec fun s m h => by
    refine ⟨_, ExecA64.scvtf, rfl, ?_⟩
    simpa only [RegsRel, effOp, A64St.adv, A64St.wd, d_reg5 d hd, rel_reg h hr] using
      rel_write_keep h (.inr hd) (F64.ofSigned (m.regs r.val))

theorem a64_float_to_int_block {w d r} (hd : A64Reg d.val) (hr : A64Fpr r.val)
    (dec : decodeA64 w = some (.fcvtzs (d.bv.setWidth 5) (r.bv.setWidth 5))) :
    BlockA64 [w] (effOp (.FloatToInt d r)) (EffPre (.FloatToInt d r)) :=
  block_one_when dec fun s m h hv => by
    have hin : F64.truncInRange (s.d (r.bv.setWidth 5)) := by
      rw [d_rel h hr]
      exact hv
    refine ⟨_, ExecA64.fcvtzs hin, by rw [wz_r5 s d hd.1]; rfl, ?_⟩
    simpa only [RegsRel, effOp, A64St.adv, wz_r5 s d hd.1, d_rel h hr] using
      rel_write_keep h (.inl hd) (F64.truncWord (m.regs r.val))


theorem a64_float_bin_block {w op d a b} (hd : A64Fpr d.val) (ha : A64Fpr a.val) (hb : A64Fpr b.val)
    (dec : decodeA64 w = some (.fpBin (fpOpcode op) (d.bv.setWidth 5) (a.bv.setWidth 5) (b.bv.setWidth 5))) :
    BlockA64 [w] (effOp (.FloatBin op d a b)) (EffPre (.FloatBin op d a b)) :=
  block_one_when dec fun s m h hv => by
    have hvalid : F64.binEnabled op (s.d (a.bv.setWidth 5)) (s.d (b.bv.setWidth 5)) := by
      rw [d_rel h ha, d_rel h hb]
      exact hv
    refine ⟨_, ExecA64.fpBin hvalid, rfl, ?_⟩
    simpa only [RegsRel, effOp, A64St.adv, A64St.wd, d_reg5 d hd, d_rel h ha, d_rel h hb] using
      rel_write_keep h (.inr hd) (F64.binWord op (m.regs a.val) (m.regs b.val))


theorem a64_float_sqrt_block {w d a} (hd : A64Fpr d.val) (ha : A64Fpr a.val)
    (dec : decodeA64 w = some (.fsqrt (d.bv.setWidth 5) (a.bv.setWidth 5))) :
    BlockA64 [w] (effOp (.FloatSqrt d a)) (EffPre (.FloatSqrt d a)) :=
  block_one_when dec fun s m h hv => by
    have hvalid : F64.sqrtEnabled (s.d (a.bv.setWidth 5)) := by
      rw [d_rel h ha]
      exact hv
    refine ⟨_, ExecA64.fsqrt hvalid, rfl, ?_⟩
    simpa only [RegsRel, effOp, A64St.adv, A64St.wd, d_reg5 d hd, d_rel h ha] using
      rel_write_keep h (.inr hd) (F64.sqrtWord (m.regs a.val))

theorem a64_float_condition {order : F64.Comparison} {c : mach.Cond} {r : Bool}
    (h : order.condition c = some r) : condHolds (a64FloatFlags order) (condBits c) = r := by
  cases order <;> cases c <;> simp [F64.Comparison.condition] at h <;> cases h <;> decide

/-- `FCMP Dn, Dm` implements `MachOp::FloatCmp`: the flag source is the comparison order. -/
theorem a64_float_cmp_block {w a b} (ha : A64Fpr a.val) (hb : A64Fpr b.val)
    (dec : decodeA64 w = some (.fcmp (a.bv.setWidth 5) (b.bv.setWidth 5))) :
    BlockA64 [w] (effOp (.FloatCmp a b)) :=
  block_one dec fun s m h => by
    refine ⟨_, ExecA64.fcmp, rfl, ?_⟩
    refine ⟨h.tracked, by simp [effOp, MState.fcmp, MState.setFlags], h.sp, h.mem,
      by simp [effOp, MState.fcmp, MState.setFlags], ?_, h.x17, h.flagless⟩
    intro src hs
    simp only [effOp, MState.fcmp, MState.setFlags, Option.some.injEq] at hs
    subst hs
    simp [A64FlagSrcAgree, A64St.adv, A64St.setF, d_rel h ha, d_rel h hb]

/-- The extracted comparison leaves the operand registers intact and sets the
Arm condition consumed by the floating branch or CSET. -/
theorem a64_emit_float_cmp (e : A64Emitter) (st : OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (a b : Std.U8)
    (hop : ops.val[i.val]? = some (.FloatCmp a b)) (ha : A64Fpr a.val) (hb : A64Fpr b.val)
    (bound : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      ∀ code (s : A64St) (m : MState), CodeAt code s.pc [w] → RegsRel m s →
        let order := F64.compareWords (m.regs a.val) (m.regs b.val)
        let next := (s.setF (a64FloatFlags order)).adv
        (a64LTS code).step s none next ∧
          ∀ c r, order.condition c = some r → condHolds next.nzcv (condBits c) = r := by
  obtain ⟨e', w, he, hb', dec⟩ := float_emit_op_spec e st ops i pb _ _ hop rfl bound
  refine ⟨e', w, he, hb', ?_⟩
  intro code s m atPC related order next
  refine ⟨?_, fun _ _ h => a64_float_condition h⟩
  have step := a64_step (codeAt_head atPC) dec ExecA64.fcmp
  simpa only [next, order, d_rel related ha, d_rel related hb] using step

/-- The selector's self-subtraction sets the scratch D register to positive
zero for a finite operand and to a NaN for any nonfinite operand. -/
theorem a64_run_self_difference {code s w} (dst src : Reg)
    (atPC : CodeAt code s.pc [w])
    (dec : decodeA64 w = some (.fpBin (fpOpcode .Sub) dst src src)) :
    ∃ result, F64.SelfDifference (s.d src) result ∧
      (a64LTS code).step s none (s.wd dst result).adv := by
  by_cases finite : F64.finite (s.d src)
  · refine ⟨0, by simp [F64.SelfDifference, finite], ?_⟩
    have enabled : F64.binEnabled .Sub (s.d src) (s.d src) := ⟨finite, finite, trivial⟩
    have step := a64_step (codeAt_head atPC) dec (ExecA64.fpBin enabled)
    simpa only [F64.binWord_sub_self] using step
  · let nan : BitVec 64 := 0x7FF8000000000000
    have hnan : F64.isNaN nan := by decide
    exact ⟨nan, by simpa [F64.SelfDifference, finite] using hnan,
      a64_step (codeAt_head atPC) dec (ExecA64.fsubNonfiniteSelf finite hnan)⟩

end BeamcProofs.Sim
