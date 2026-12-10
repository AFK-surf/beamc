/- AArch64 `FloatNeg`: one `fneg Dd, Dn`, no scratch register. -/
import BeamcProofs.Sim.MachToIsa.A64BlockFloat
import BeamcProofs.EncodeAArch64.Float

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- `fneg` implements `MState.floatNeg` on a target without a `FloatNeg` scratch. -/
theorem a64_float_neg_block {w d a} (hd : A64Fpr d.val) (ha : A64Fpr a.val)
    (dec : decodeA64 w = some (.fneg (d.bv.setWidth 5) (a.bv.setWidth 5))) :
    BlockA64 [w] (effOp (.FloatNeg d a))
      (fun m => EffPre (.FloatNeg d a) m ∧ m.env.fneg = some ⟨none⟩) :=
  block_one_when dec fun s m h ⟨_, henv⟩ => by
    refine ⟨_, ExecA64.fneg, rfl, ?_⟩
    have hs : m.fnegScratch = none := by simp [MState.fnegScratch, henv]
    simpa only [RegsRel, effOp, MState.floatNeg, hs, A64St.adv, A64St.wd, d_reg5 d hd, d_rel h ha] using
      rel_write_keep h (.inr hd) (m.regs a.val ^^^ signMask)

/-- The production per-op emitter's `FloatNeg` word runs `MState.floatNeg` on AArch64
(`env.fneg = some ⟨none⟩`). -/
theorem a64_emit_floatNeg (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (d a : Std.U8) (hop : ops.val[i.val]? = some (.FloatNeg d a))
    (hd : A64Fpr d.val) (ha : A64Fpr a.val) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ le32 w ∧
      BlockA64 [w] (effOp (.FloatNeg d a))
        (fun m => EffPre (.FloatNeg d a) m ∧ m.env.fneg = some ⟨none⟩) := by
  obtain ⟨e', w, he, bytes, dec⟩ := float_emit_op_spec e st ops i pb _ _ hop
    (rfl : floatInst (.FloatNeg d a) = some _) h
  exact ⟨e', w, he, bytes, a64_float_neg_block hd ha dec⟩

end BeamcProofs.Sim
