import BeamcProofs.SsaSym.SrcEdgePair

/-!
# The src walk rejects with a rejection code (EVENT-STEP; LV)

`path` passes the src walk's `Bad` code through, so an accepted path's src walk could only fail with
the code `VALID`. It never does: every `Bad` that `src_row` and `src_term` build carries a rejection
constant (`PathRank`'s third case).
-/

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt

namespace BeamcProofs.SsaSym.Ext

theorem nv_format : BeamcCore.CertCheck.certcheck.CC_FORMAT ≠ BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck.CC_FORMAT BeamcCore.CertCheck.opt_verify.VALID; decide
theorem nv_decide : BeamcCore.CertCheck.certcheck.CC_DECIDE ≠ BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck.CC_DECIDE BeamcCore.CertCheck.opt_verify.VALID; decide
theorem nv_sync : BeamcCore.CertCheck.certcheck.CC_SYNC ≠ BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck.CC_SYNC BeamcCore.CertCheck.opt_verify.VALID; decide
theorem nv_unlisted : BeamcCore.CertCheck.certcheck.CC_UNLISTED ≠ BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck.CC_UNLISTED BeamcCore.CertCheck.opt_verify.VALID; decide
theorem nv_end : BeamcCore.CertCheck.certcheck.CC_END ≠ BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck.CC_END BeamcCore.CertCheck.opt_verify.VALID; decide
theorem nv_undef : BeamcCore.CertCheck.certcheck.CC_UNDEF ≠ BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck.CC_UNDEF BeamcCore.CertCheck.opt_verify.VALID; decide
theorem nv_size : BeamcCore.CertCheck.opt_verify.REJECT_SIZE ≠ BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.opt_verify.REJECT_SIZE BeamcCore.CertCheck.opt_verify.VALID; decide

set_option hygiene false in
/-- A leaf `h : ok (out, …) = ok (o, …)` of a crawl for `o ≠ Bad VALID`. -/
local macro "nv_leaf" : tactic => `(tactic| (
  have e := Result.ok_injective h
  have e1 := congrArg (fun x => x.1) e
  dsimp only at e1
  subst e1
  intro hc
  first
    | (cases hc; done)
    | (injection hc with hx
       first
         | exact nv_format hx | exact nv_decide hx | exact nv_sync hx | exact nv_unlisted hx
         | exact nv_end hx | exact nv_undef hx | exact nv_size hx)))

set_option hygiene false in
local macro "nv_crawl" : tactic => `(tactic| (
  repeat' (first
    | nv_leaf
    | (obtain ⟨x, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h)
    | (split at h)
    | (dsimp only at h))))

theorem srcTail_nv {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {takes : Bool} {w w' : U64} {o : BeamcCore.CertCheck.certcheck_mach.path_check.RowOut}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args takes w = ok (o, ar', ps', w')) :
    o ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail at h
  nv_crawl

theorem srcTailSend_nv {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr} {dst msg : ssa.ValId}
    {args : alloc.vec.Vec U32} {takes : Bool} {w w' : U64} {o : BeamcCore.CertCheck.certcheck_mach.path_check.RowOut}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend ar1 f px ps ins dst msg args takes w = ok (o, ar', ps', w')) :
    o ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend at h
  nv_crawl

/-- **A src row does not fail with `VALID`.** -/
theorem src_row_nv {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {takes : Bool}
    {w w' : U64} {o : BeamcCore.CertCheck.certcheck_mach.path_check.RowOut} (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k takes w = ok (o, ar', ps', w')) :
    o ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row at h
  obtain ⟨blk, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ins, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨uses, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨args, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c1 : ar1.overflow
  case true =>
    replace h := iteB_t c1 h
    nv_leaf
  replace h := iteB_f c1 h
  obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c2 : b1
  case true =>
    replace h := iteB_t c2 h
    nv_leaf
  replace h := iteB_f c2 h
  cases ins
  case CallBif x0 x1 x2 x3 x4 =>
    obtain ⟨hk, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hkb : hk
    · replace h := iteB_f hkb h
      nv_leaf
    · exact srcTail_nv (iteB_t hkb h)
  case Send => exact srcTailSend_nv h
  all_goals exact srcTail_nv h

theorem src_switch_nv {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {val : ssa.ValId}
    {kind : ssa.SwitchKind} {cases : Slice ssa.SwitchCase} {dflt : ssa.BlockId}
    {dargs : Slice ssa.ValId} {arm : U32} {w w' : U64} {o : BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_switch ar f px ps val kind cases dflt dargs arm w = ok (o, ar', ps', w')) :
    o ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_switch at h
  nv_crawl

theorem self_tail_entry_nv {f : ssa.SsaFunction} {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym}
    {so : BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut} (h : BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry f ts = ok so) :
    so ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID := by
  rcases self_tail_entry_out h with rfl | ⟨vs, rfl⟩ <;> simp

set_option maxHeartbeats 2000000 in
/-- **A src terminator does not fail with `VALID`.** -/
theorem src_term_nv {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32}
    {w w' : U64} {o : BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut} (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (o, ar', ps', w')) :
    o ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_term at h
  repeat' (first
    | nv_leaf
    | exact src_switch_nv h
    | (obtain ⟨x, hx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
       first
         | (have e := Result.ok_injective h
            have e1 := congrArg (fun x => x.1) e
            dsimp only at e1
            subst e1
            exact self_tail_entry_nv hx)
         | skip)
    | (split at h)
    | (dsimp only at h))

end BeamcProofs.SsaSym.Ext
