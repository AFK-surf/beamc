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

/-- A code the caller has compared with `VALID` (`src_row` on `exc_decide`'s answer). -/
theorem nv_ne {ex : U8} (h : (ex != BeamcCore.CertCheck.opt_verify.VALID) = true) :
    ex ≠ BeamcCore.CertCheck.opt_verify.VALID := by simpa using h

/-- Every result of `m` satisfies `p`. -/
def Res {α : Type} (m : Result α) (p : α → Prop) : Prop := ∀ x, m = ok x → p x

theorem res_ok {α : Type} {a : α} {p : α → Prop} (h : p a) : Res (ok a) p := by
  intro x hx; cases Result.ok_injective hx; exact h

theorem res_bind {α β : Type} {m : Result α} {k : α → Result β} {p : β → Prop}
    (h : ∀ x, m = ok x → Res (k x) p) : Res (Std.bind m k) p := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hy
  exact h x hx y hy

theorem res_ite {α : Type} {c : Prop} [Decidable c] {t e : Result α} {p : α → Prop}
    (ht : c → Res t p) (he : ¬ c → Res e p) : Res (if c then t else e) p := by
  by_cases h : c
  · rw [if_pos h]; exact ht h
  · rw [if_neg h]; exact he h

/-- A bound tuple taken apart. -/
theorem res_uncurry {α β γ : Type} {g : α → β → Result γ} {x : α × β} {p : γ → Prop}
    (h : ∀ a b, Res (g a b) p) : Res (uncurry g x) p := by
  rcases x with ⟨a, b⟩
  rw [uncurry_apply_pair]
  exact h a b

/-- A leaf of the crawl: the output is no `Bad`, or its code is a rejection constant. -/
macro "nv_leaf" : tactic => `(tactic| (
  with_reducible refine res_ok ?_
  try dsimp only
  intro hc
  first
    | (cases hc; done)
    | (injection hc with hx
       first
         | exact nv_format hx | exact nv_decide hx | exact nv_sync hx | exact nv_unlisted hx
         | exact nv_end hx | exact nv_undef hx | exact nv_size hx
         | exact nv_ne (by assumption) hx)))

macro "nv_crawl" : tactic => `(tactic| (
  repeat' (first
    | nv_leaf
    | exact prim_bo_row_nv
    | exact bs_start_bo_row_nv
    | (with_reducible refine res_ite (fun _ => ?_) (fun _ => ?_))
    | (with_reducible refine res_uncurry (fun _ _ => ?_))
    | (with_reducible refine res_bind (fun _ _ => ?_))
    | split
    | dsimp only)))

theorem bs_start_bo_row_nv {ar : ssa_sym.sym.Arena} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {defs : Slice (ssa.ValId × U32)} {res : Slice U32}
    {handler : U32} {takes : Bool} {work : U64} :
    Res (BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row ar ps px defs res handler takes work)
      (fun x => x.1 ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row
  nv_crawl

theorem prim_bo_row_nv {ar : ssa_sym.sym.Arena} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {defs : Slice (ssa.ValId × U32)} {res : Slice U32}
    {handler : U32} {takes : Bool} {work : U64} :
    Res (BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row ar ps px defs res handler takes work)
      (fun x => x.1 ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row
  nv_crawl

theorem srcTail_nv {ar1 : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {takes : Bool} {w : U64} :
    Res (BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args takes w) (fun x => x.1 ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail
  repeat' (first
    | nv_leaf
    | exact prim_bo_row_nv
    | exact bs_start_bo_row_nv
    | (with_reducible refine res_ite (fun _ => ?_) (fun _ => ?_))
    | (with_reducible refine res_uncurry (fun _ _ => ?_))
    | (with_reducible refine res_bind (fun _ _ => ?_))
    | split
    | dsimp only)

set_option maxHeartbeats 2000000 in
/-- **A src row does not fail with `VALID`.** -/
theorem src_row_nv {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {takes : Bool}
    {w w' : U64} {o : BeamcCore.CertCheck.certcheck_mach.path_check.RowOut} (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k takes w = ok (o, ar', ps', w')) :
    o ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row at h
  obtain ⟨blk, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ins, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨uses, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨args, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c1 : ar1.overflow
  case true =>
    have e := congrArg (fun x => x.1) (Result.ok_injective (iteB_t c1 h))
    dsimp only at e
    rw [← e]; intro hc; injection hc with hx; exact nv_size hx
  replace h := iteB_f c1 h
  obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c2 : b1
  case true =>
    have e := congrArg (fun x => x.1) (Result.ok_injective (iteB_t c2 h))
    dsimp only at e
    rw [← e]; intro hc; injection hc with hx; exact nv_unlisted hx
  replace h := iteB_f c2 h
  cases ins
  case CallBif x0 x1 x2 x3 x4 =>
    have hcb : ∀ {ar' : ssa_sym.sym.Arena} {dst : ssa.ValId} {mod_atom fun_atom : U32}
        {bargs : Slice ssa.ValId} {args' : Slice U32} {ins' : ssa.SsaInstr} {tk : Bool} {w' : U64},
        Res (BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row
          ar' f px ps dst mod_atom fun_atom bargs args' ins' tk w')
          (fun x => x.1 ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID) := by
      intro ar' dst mod_atom fun_atom bargs args' ins' tk w'
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row
      nv_crawl
    cases takes
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : ps.next_bar < ps.bars.len
      · rw [if_pos hlt] at h
        obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        by_cases hop : b2.op = BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY
        · rw [if_pos hop] at h
          obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          by_cases he : i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE
          · rw [if_pos he] at h
            exact hcb _ h
          · rw [if_neg he] at h
            obtain ⟨hk, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases hkb : hk
            · rw [if_neg (by simp [hkb])] at h
              have e := congrArg (fun x => x.1) (Result.ok_injective h)
              dsimp only at e
              rw [← e]; intro hc; injection hc with hx
              first | exact nv_undef hx | exact nv_unlisted hx | exact nv_format hx | exact nv_end hx
            · rw [if_pos hkb] at h
              obtain ⟨b4, hh4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              cases hb4 : b4
              · rw [if_neg (by simp [hb4])] at h; exact srcTail_nv (ar1 := ar1) (f := f) (px := px) (ps := ps) (args := args) (takes := false) (w := w) _ (by
                unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail
                rw [hh4, hb4]; simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
                exact h)
              · rw [if_pos hb4] at h
                have e := congrArg (fun x => x.1) (Result.ok_injective h)
                dsimp only at e; rw [← e]; intro hc; injection hc with hx; exact nv_undef hx
        · rw [if_neg hop] at h
          obtain ⟨hk, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases hkb : hk
          · rw [if_neg (by simp [hkb])] at h
            have e := congrArg (fun x => x.1) (Result.ok_injective h)
            dsimp only at e
            rw [← e]; intro hc; injection hc with hx
            first | exact nv_undef hx | exact nv_unlisted hx | exact nv_format hx | exact nv_end hx
          · rw [if_pos hkb] at h
            obtain ⟨b4, hh4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases hb4 : b4
            · rw [if_neg (by simp [hb4])] at h; exact srcTail_nv (ar1 := ar1) (f := f) (px := px) (ps := ps) (args := args) (takes := false) (w := w) _ (by
                unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail
                rw [hh4, hb4]; simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
                exact h)
            · rw [if_pos hb4] at h
              have e := congrArg (fun x => x.1) (Result.ok_injective h)
              dsimp only at e; rw [← e]; intro hc; injection hc with hx; exact nv_undef hx
      · rw [if_neg hlt] at h
        obtain ⟨hk, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases hkb : hk
        · rw [if_neg (by simp [hkb])] at h
          have e := congrArg (fun x => x.1) (Result.ok_injective h)
          dsimp only at e
          rw [← e]; intro hc; injection hc with hx
          first | exact nv_undef hx | exact nv_unlisted hx | exact nv_format hx | exact nv_end hx
        · rw [if_pos hkb] at h
          obtain ⟨b4, hh4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases hb4 : b4
          · rw [if_neg (by simp [hb4])] at h; exact srcTail_nv (ar1 := ar1) (f := f) (px := px) (ps := ps) (args := args) (takes := false) (w := w) _ (by
                unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail
                rw [hh4, hb4]; simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
                exact h)
          · rw [if_pos hb4] at h
            have e := congrArg (fun x => x.1) (Result.ok_injective h)
            dsimp only at e; rw [← e]; intro hc; injection hc with hx; exact nv_undef hx
    · simp only [↓reduceIte] at h
      obtain ⟨hk, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases hkb : hk
      · rw [if_neg (by simp [hkb])] at h
        have e := congrArg (fun x => x.1) (Result.ok_injective h)
        dsimp only at e
        rw [← e]; intro hc; injection hc with hx
        first | exact nv_undef hx | exact nv_unlisted hx | exact nv_format hx | exact nv_end hx
      · rw [if_pos hkb] at h
        obtain ⟨b4, hh4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases hb4 : b4
        · rw [if_neg (by simp [hb4])] at h; exact srcTail_nv (ar1 := ar1) (f := f) (px := px) (ps := ps) (args := args) (takes := true) (w := w) _ (by
                unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail
                rw [hh4, hb4]; simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
                exact h)
        · rw [if_pos hb4] at h
          have e := congrArg (fun x => x.1) (Result.ok_injective h)
          dsimp only at e; rw [← e]; intro hc; injection hc with hx; exact nv_undef hx
  case Prim => exact srcTail_nv _ h
  all_goals exact srcTail_nv _ h

theorem src_switch_nv {ar : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {val : ssa.ValId}
    {kind : ssa.SwitchKind} {cases : Slice ssa.SwitchCase} {dflt : ssa.BlockId}
    {dargs : Slice ssa.ValId} {arm : U32} {w : U64} :
    Res (BeamcCore.CertCheck.certcheck_mach.path_check.src_switch ar f px ps val kind cases dflt dargs arm w)
      (fun x => x.1 ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_switch
  nv_crawl

/-- `self_tail_entry`'s answer, which its caller returns, is no failure. -/
theorem res_self_tail {β : Type} {f : ssa.SsaFunction} {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym}
    {k : BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut → Result β} {p : β → Prop}
    (h : ∀ so, so ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID → Res (k so) p) :
    Res (Std.bind (BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry f ts) k) p := by
  refine res_bind (fun so hso => h so ?_)
  rcases self_tail_entry_out hso with rfl | ⟨vs, rfl⟩ <;> simp

/-- A dynamic tail apply or fun call does not fail with `VALID`. -/
theorem src_tail_apply_nv {ar : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {op : U32} {operands : alloc.vec.Vec ssa.ValId} {arm : U32} {w : U64} :
    Res (BeamcCore.CertCheck.certcheck_mach.path_check.src_tail_apply ar f px ps op operands arm w)
      (fun x => x.1 ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_tail_apply
  nv_crawl

set_option maxHeartbeats 2000000 in
theorem src_term_res {ar : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w : U64} :
    Res (BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w)
      (fun x => x.1 ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_term
  repeat' (first
    | nv_leaf
    | (with_reducible refine res_ok ?_; assumption)
    | (with_reducible exact src_switch_nv)
    | (with_reducible exact src_tail_apply_nv)
    | (with_reducible refine res_ite (fun _ => ?_) (fun _ => ?_))
    | (with_reducible refine res_uncurry (fun _ _ => ?_))
    | (with_reducible refine res_self_tail (fun _ _ => ?_))
    | (with_reducible refine res_bind (fun _ _ => ?_))
    | split
    | dsimp only)

/-- **A src terminator does not fail with `VALID`.** -/
theorem src_term_nv {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32}
    {w w' : U64} {o : BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut} (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (o, ar', ps', w')) :
    o ≠ .Bad BeamcCore.CertCheck.opt_verify.VALID := src_term_res _ h

end BeamcProofs.SsaSym.Ext
