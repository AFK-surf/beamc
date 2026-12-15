import BeamcProofs.CertCheck.CutTrace

/-! # The src walk's loops as traces (LV, CUT-SWITCH walk glue)

`src_walk` walks the path's src blocks (`src_walk_loop`), each block its rows
(`src_block_loop`, one `src_row` per iteration). A sync point of the cut walk is a row boundary
of this walk; the per-row facts are P2's (rule 8: `RowsNext` / `src_rows_sound`, barrier rows
P1's rule 6). This file gives the one-iteration shapes the `Inv` is stated with. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck

/-- The row loop of `src_block` for block `b` (failure row `fr`, `n` rows), as one function. -/
def blkBody (f : BeamcCore.Opt.ssa.SsaFunction) (px : certfmt.PathExt) (b : Std.Usize)
    (fr : Std.U32) (n : Std.Usize)
    (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 × Std.Usize ×
      Option certcheck_mach.path_check.SrcOut) :=
  certcheck_mach.path_check.src_block_loop.body f.id f.mod_atom f.fun_atom f.arity f.conv
    f.param_types f.ret_types f.blocks f.val_types px b fr n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

/-- **One row of a src block**: `src_row` at row `k` (taking the failure edge iff `k` is the
block's failure row), the walk's step counter advanced. -/
theorem blk_cont {f : BeamcCore.Opt.ssa.SsaFunction} {px : certfmt.PathExt} {b : Std.Usize}
    {fr : Std.U32} {n : Std.Usize} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {w : Std.U64} {k : Std.Usize}
    {left : Option certcheck_mach.path_check.SrcOut}
    {x' : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 × Std.Usize ×
      Option certcheck_mach.path_check.SrcOut}
    (h : blkBody f px b fr n (ar, ps, w, k, left) = ok (cont x')) :
    k < n ∧ left = none ∧
    ∃ takes r ar1 ps1 w1 left1 st1 k1,
      (takes = true ↔ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = k.val)) ∧
      certcheck_mach.path_check.src_row ar f px ps b k takes w = ok (r, ar1, ps1, w1) ∧
      certcheck_mach.path_check.row_left r = ok left1 ∧
      ps1.step + 1#u32 = ok st1 ∧ k + 1#usize = ok k1 ∧
      x' = (ar1, { ps1 with step := st1 }, w1, k1, left1) := by
  unfold blkBody certcheck_mach.path_check.src_block_loop.body at h
  dsimp only at h
  by_cases hk : k < n
  · rw [if_pos hk] at h
    cases left with
    | some _ => simp at h
    | none =>
      refine ⟨hk, rfl, ?_⟩
      simp only [core.option.Option.is_none, if_true] at h
      peel_bind h as takes with ht
      peel_bind h as ⟨r, ar1, ps1, w1⟩ with hrow
      peel_bind h as left1 with hl
      peel_bind h as st1 with hst
      peel_bind h as k1 with hk1
      refine ⟨takes, r, ar1, ps1, w1, left1, st1, k1, ?_, ?_, hl, hst, hk1, ?_⟩
      · by_cases hfr : fr = ssa_sym.sym.NONE
        · rw [if_neg (by simp [hfr])] at ht
          ok_inj ht; subst ht
          simp [hfr]
        · rw [if_pos (by simpa [bne_iff_ne] using hfr)] at ht
          peel_bind ht as i3 with hi3
          ok_inj ht; subst ht
          have hv : i3.val = fr.val := BeamcProofs.SsaSym.Ext.cast_usize_val hi3
          simp only [decide_eq_true_eq, hfr, ne_eq, not_false_eq_true, true_and]
          constructor
          · intro e; rw [← hv, e]
          · intro e; apply UScalar.eq_of_val_eq; rw [hv, e]
      · exact hrow
      · ok_inj h; exact h.symm
  · rw [if_neg hk] at h
    simp at h

end BeamcProofs.CertCheck.CutWalk
