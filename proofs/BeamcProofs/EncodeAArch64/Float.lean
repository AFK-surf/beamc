/- Floating-point opcode and operand fields in the actual AArch64 emission pass. -/
import BeamcProofs.EncodeAArch64.Emitter
import BeamcProofs.Sim.MachToIsa.Effects

open Aeneas Aeneas.Std Result

namespace BeamcProofs.A64

open beamc_core BeamcProofs
open encode.aarch64 (A64Emitter OpsState)

def floatInst : mach.MachOp → Option Inst
  | .FloatBin op d n m => some (.fpBin (fpOpcode op) (d.bv.setWidth 5)
      (n.bv.setWidth 5) (m.bv.setWidth 5))
  | .FloatSqrt d n => some (.fsqrt (d.bv.setWidth 5) (n.bv.setWidth 5))
  | .FloatNeg d n => some (.fneg (d.bv.setWidth 5) (n.bv.setWidth 5))
  | .IntToFloat d n => some (.scvtf (d.bv.setWidth 5) (n.bv.setWidth 5))
  | .FloatToInt d n => some (.fcvtzs (d.bv.setWidth 5) (n.bv.setWidth 5))
  | .FloatCmp n m => some (.fcmp (n.bv.setWidth 5) (m.bv.setWidth 5))
  | .MovRR d n =>
    if d ≥ mach.FPR_BASE then
      if n ≥ mach.FPR_BASE then some (.fmovDD (d.bv.setWidth 5) (n.bv.setWidth 5))
      else some (.fmovDX (d.bv.setWidth 5) (n.bv.setWidth 5))
    else if n ≥ mach.FPR_BASE then some (.fmovXD (d.bv.setWidth 5) (n.bv.setWidth 5)) else none
  | _ => none

private theorem emit_fp_word {e : A64Emitter} {st : OpsState} {inst : Inst} {r : Result Std.U32}
    (hs : ∃ w, r = ok w ∧ decodeA64 w.bv = some inst) (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, (do
      let w ← r
      let e' ← e.w w
      ok (1#usize, e', st)) = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ decodeA64 w = some inst := by
  obtain ⟨w, hw, hd⟩ := hs
  obtain ⟨e', he, hb⟩ := w_spec e w h
  exact ⟨e', w.bv, by simp only [hw, he, bind_ok], hb, hd⟩

/-- The floating-point and cross-register-file moves append one little-endian instruction. -/
theorem float_emit_op_spec (e : A64Emitter) (st : OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (op : mach.MachOp) (inst : Inst)
    (hi : ops.val[i.val]? = some op) (hop : floatInst op = some inst)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e' w, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ le32 w ∧ decodeA64 w = some inst := by
  unfold encode.aarch64.emit_op
  rw [Sim.slice_index_ok' _ _ _ hi, bind_ok]
  cases op with
  | FloatBin op d n m => cases hop; exact emit_fp_word (fp_dp2_spec op d n m) h
  | FloatSqrt d n => cases hop; exact emit_fp_word (fsqrt_spec d n) h
  | FloatNeg d n => cases hop; exact emit_fp_word (fneg_spec d n) h
  | IntToFloat d n => cases hop; exact emit_fp_word (scvtf_spec d n) h
  | FloatToInt d n => cases hop; exact emit_fp_word (fcvtzs_spec d n) h
  | FloatCmp n m => cases hop; exact emit_fp_word (fcmp_spec n m) h
  | MovRR d n =>
    by_cases hd : d ≥ mach.FPR_BASE <;> by_cases hn : n ≥ mach.FPR_BASE
    · simp only [floatInst, hd, hn, ite_true, Option.some.injEq] at hop
      subst inst
      simpa only [hd, hn, ite_true] using emit_fp_word (st := st) (fmov_d_d_spec d n) h
    · simp only [floatInst, hd, hn, ite_true, ite_false, Option.some.injEq] at hop
      subst inst
      simpa only [hd, hn, ite_true, ite_false] using emit_fp_word (st := st) (fmov_d_x_spec d n) h
    · simp only [floatInst, hd, hn, ite_true, ite_false, Option.some.injEq] at hop
      subst inst
      simpa only [hd, hn, ite_true, ite_false] using emit_fp_word (st := st) (fmov_x_d_spec d n) h
    · simp [floatInst, hd, hn] at hop
  | _ => cases hop

end BeamcProofs.A64
