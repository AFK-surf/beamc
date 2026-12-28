import BeamcProofs.SsaSym.SrcRowPair

/-!
# What an edge of the src walk does to the barrier pairs (EVENT-STEP's src side; LV)

* `src_row_not_left`: a row that is not the taken failure row never leaves the block;
* `src_taken_keep`: the taken failure row consumes no pair, except a raised `CallBif`, which consumes one;
* `src_term_edge`: an edge out of a block is a `Jump`'s / `Branch`'s / `Switch`'s or a self tail
  call's, and consumes no pair;
* `src_term_pair`: any other accepted terminator consumes no pair, except a `LeftTerm`, which
  consumes one.
-/

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt

namespace BeamcProofs.SsaSym.Ext


local macro "bindv " h:ident " as " x:rcasesPat " with " hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident)

local macro "bad_if " c:term " as " hc:ident " in " h:ident : tactic =>
  `(tactic| (cases $hc:ident : $c
             case true => exact absurd (iteB_t $hc:ident $h:ident) (fun e => by have e' := Result.ok_injective e; simp at e')
             replace $h:ident := iteB_f $hc:ident $h:ident))

local macro "bad_ifp " c:term " as " hc:ident " in " h:ident : tactic =>
  `(tactic| (by_cases $hc:ident : $c
             · exact absurd (iteP_t $hc:ident $h:ident) (fun e => by have e' := Result.ok_injective e; simp at e')
             replace $h:ident := iteP_f $hc:ident $h:ident))

/-- The two pairing cursors, the target's part of the record and the step counter are kept. -/
abbrev Kept (p q : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  (q.next_pair, q.next_bar, RowHeld q) = (p.next_pair, p.next_bar, RowHeld p)

theorem srcTail_not_left {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args false w = ok (.Left t a, ar', ps', w')) : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s0, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  kindv h as s0, s3 with es
  split at h
  · -- Pure
    replace h := iteB_f (c := false) rfl h
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bindv h as ⟨vi, i1⟩ with hx
    bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · -- Fallible
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bad_ifp s3.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE as hfn in h
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨just, ar3, w1⟩ with hj
    bad_if ar3.overflow as hov3 in h
    cases just
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as dv with hdv
    replace h := iteB_f (c := false) rfl h
    bindv h as ⟨vi, i1⟩ with hx
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · -- Raising
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps1x, w2⟩ with hex
    by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · exact absurd ((exc_decide_facts hex).1 hraised) (by simp)
    replace h := iteP_f hraised h
    bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
    bindv h as ps2 with hl
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · -- Effect
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps1x, w2⟩ with hex
    by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · exact absurd ((exc_decide_facts hex).1 hraised) (by simp)
    replace h := iteP_f hraised h
    bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
    bindv h as ps2 with hl
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · -- Marker
    replace h := iteB_f (c := false) rfl h
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')

theorem srcTailSend_not_left {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64} {t : U32} {a : alloc.vec.Vec U32} {dst msg : ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend ar1 f px ps ins dst msg args false w = ok (.Left t a, ar', ps', w')) : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s0, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  kindv h as s0, s3 with es
  split at h
  · -- Pure
    replace h := iteB_f (c := false) rfl h
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bindv h as ⟨vi, i1⟩ with hx
    bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · -- Fallible
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bad_ifp s3.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE as hfn in h
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨just, ar3, w1⟩ with hj
    bad_if ar3.overflow as hov3 in h
    cases just
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as dv with hdv
    replace h := iteB_f (c := false) rfl h
    bindv h as ⟨vi, i1⟩ with hx
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · -- Raising
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨v, ar4⟩ with hv
    bad_if ar4.overflow as hov4 in h
    bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as hvn in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · -- Effect
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨v, ar4⟩ with hv
    bad_if ar4.overflow as hov4 in h
    bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as hvn in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · -- Marker
    replace h := iteB_f (c := false) rfl h
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')

private theorem prim_branch_decide_false_ne_raised {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {flag : U32} {w w' : U64} {ex : U8}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.prim_branch_decide ar ps px flag false w =
      ok (ex, ar', ps', w')) :
    ex ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
  have v0 : BeamcCore.CertCheck.opt_verify.VALID ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    unfold BeamcCore.CertCheck.opt_verify.VALID BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED; decide
  have bad : ∀ {a : U8} {b : ssa_sym.sym.Arena} {p : BeamcCore.CertCheck.certcheck_mach.path_check.P} {c : U64},
      a ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED →
      (ok (a, b, p, c) : Result _) = ok (ex, ar', ps', w') →
      ex ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    intro a b p c hne e
    have e := Result.ok_injective e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -, -, -⟩ := e
    exact hne
  have y1 : BeamcCore.CertCheck.certcheck.CC_DECIDE ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    unfold BeamcCore.CertCheck.certcheck.CC_DECIDE BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED; decide
  have y2 : BeamcCore.CertCheck.opt_verify.REJECT_SIZE ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    unfold BeamcCore.CertCheck.opt_verify.REJECT_SIZE BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED; decide
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_branch_decide at h
  bindv h as ⟨zero, ar1⟩ with hz
  bindv h as i with hi
  bindv h as ⟨missed, ar2⟩ with hm
  cases hov2 : ar2.overflow
  · replace h := iteB_f hov2 h
    bindv h as ⟨o, ps1⟩ with hnd
    cases o with
    | none => exact bad y1 h
    | some x =>
      bindv h as b with hb
      cases b with
      | false => exact bad y1 (iteB_f rfl h)
      | true =>
        replace h := iteB_t rfl h
        bindv h as ⟨justified, ar3, w1⟩ with hj
        cases hov3 : ar3.overflow
        · replace h := iteB_f hov3 h
          cases justified with
          | false => exact bad y1 (iteB_f rfl h)
          | true => exact bad v0 (iteB_t rfl h)
        · exact bad y2 (iteB_t hov3 h)
  · exact bad y2 (iteB_t hov2 h)

/-- **A row that left the block ran one of the two row tails**, from the row's walk state. -/
theorem src_row_tail_left {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Left t a, ar', ps', w')) :
    ∃ ins args ar1, BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args false w = ok (.Left t a, ar', ps', w') ∨
      ∃ dst msg, BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend ar1 f px ps ins dst msg args false w =
        ok (.Left t a, ar', ps', w') := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row at h
  bindv h as blk with hb
  bindv h as ins with hi
  bindv h as uses with hu
  bindv h as ⟨args, ar1⟩ with hs
  bad_if ar1.overflow as hov1 in h
  bindv h as b1 with hb1
  bad_if b1 as hb1f in h
  clear hi hu hs hb1
  cases ins
  case CallBif =>
    bindv h as hk with hhk
    cases hkb : hk
    · exact absurd (iteB_f hkb h) (fun e => by have e' := Result.ok_injective e; simp at e')
    · exact ⟨_, args, ar1, Or.inl (iteB_t hkb h)⟩
  case Send => exact ⟨_, args, ar1, Or.inr ⟨_, _, h⟩⟩
  case Prim x0 x1 x2 x3 =>
    exfalso
    bindv h as b2 with hb2
    bad_if b2 as hb2f in h
    bindv h as ⟨s0, ar2⟩ with hq
    bad_if ar2.overflow as hov in h
    kindv h as s0, s3 with es
    split at h
    · replace h := iteB_f (c := false) rfl h
      bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
      bindv h as ⟨vi, i1⟩ with hx
      bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
      bindv h as i2 with hi2
      bindv h as ⟨z, back⟩ with hm
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    · bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
      bad_ifp s3.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE as hfn in h
      bindv h as ⟨o, ps1⟩ with hnd
      rcases o with _ | d
      · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
      bindv h as ⟨just, ar3, w1⟩ with hj
      bad_if ar3.overflow as hov3 in h
      cases just
      · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
      replace h := iteB_t rfl h
      bindv h as dv with hdv
      replace h := iteB_f (c := false) rfl h
      bindv h as ⟨vi, i1⟩ with hx
      bindv h as i2 with hi2
      bindv h as ⟨z, back⟩ with hm
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    · bindv h as handler with hh
      bindv h as bt with hbt
      bad_if bt as hbtf in h
      bindv h as o with ho
      rcases o with _ | key
      · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
      bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
      bad_if ar3.overflow as hov3 in h
      rcases paired with _ | r
      · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
      change Std.bind _ _ = _ at h
      rw [BeamcProofs.Ssa.bind_eq_ok] at h
      obtain ⟨⟨ps2, work2, b4⟩, hb4, hb⟩ := h
      clear h
      cases b4
      · bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in hb
        bindv hb as b3 with hb3
        cases b3
        · exact absurd (iteB_f rfl hb) (fun e => by have e' := Result.ok_injective e; simp at e')
        replace hb := iteB_t rfl hb
        bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hex
        by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
        · exact absurd ((exc_decide_facts hex).1 hraised) (by simp)
        replace hb := iteP_f hraised hb
        bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
        bindv hb as ps2' with hl
        exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
      · bindv hb as i2 with hi2
        bad_if (alloc.vec.Vec.len r != i2) as hlr in hb
        bindv hb as s5 with hs5
        bindv hb as b5 with hb5
        cases b5
        · exact absurd (iteB_f rfl hb) (fun e => by have e' := Result.ok_injective e; simp at e')
        replace hb := iteB_t rfl hb
        bindv hb as i3 with hi3
        bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hpd
        by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
        · exact absurd hraised (prim_branch_decide_false_ne_raised hpd)
        replace hb := iteP_f hraised hb
        bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
        bindv hb as ps2' with hl
        exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
    · bindv h as handler with hh
      bindv h as bt with hbt
      bad_if bt as hbtf in h
      bindv h as o with ho
      rcases o with _ | key
      · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
      bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
      bad_if ar3.overflow as hov3 in h
      rcases paired with _ | r
      · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
      change Std.bind _ _ = _ at h
      rw [BeamcProofs.Ssa.bind_eq_ok] at h
      obtain ⟨⟨ps2, work2, b4⟩, hb4, hb⟩ := h
      clear h
      cases b4
      · bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in hb
        bindv hb as b3 with hb3
        cases b3
        · exact absurd (iteB_f rfl hb) (fun e => by have e' := Result.ok_injective e; simp at e')
        replace hb := iteB_t rfl hb
        bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hex
        by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
        · exact absurd ((exc_decide_facts hex).1 hraised) (by simp)
        replace hb := iteP_f hraised hb
        bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
        bindv hb as ps2' with hl
        exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
      · bindv hb as i2 with hi2
        bad_if (alloc.vec.Vec.len r != i2) as hlr in hb
        bindv hb as s5 with hs5
        bindv hb as b5 with hb5
        cases b5
        · exact absurd (iteB_f rfl hb) (fun e => by have e' := Result.ok_injective e; simp at e')
        replace hb := iteB_t rfl hb
        bindv hb as i3 with hi3
        bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hpd
        by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
        · exact absurd hraised (prim_branch_decide_false_ne_raised hpd)
        replace hb := iteP_f hraised hb
        bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
        bindv hb as ps2' with hl
        exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  all_goals exact ⟨_, args, ar1, Or.inl h⟩

/-- **Only the taken failure row leaves the block.** -/
theorem src_row_not_left {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64} {t : U32} {a : alloc.vec.Vec U32} :
    BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w ≠ ok (.Left t a, ar', ps', w') := by
  intro h
  obtain ⟨_, _, _, h | ⟨_, _, h⟩⟩ := src_row_tail_left h
  · exact srcTail_not_left h
  · exact srcTailSend_not_left h

/-- **The taken failure row consumes no pair**, or it is a `CallBif` whose exception check decided it
raised (U1), which consumes one. -/
theorem src_taken_keep {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w')) :
    Kept ps ps' ∨ (ps'.next_pair.val = ps.next_pair.val + 1 ∧ ps'.next_bar.val = ps.next_bar.val + 1 ∧
      RowHeld ps' = RowHeld ps) := by
  obtain ⟨blk, ins, uses, args, ar1', -, -, -, -, -, -, -, s3, ar2, -, -, tk, -⟩ := src_row_taken h
  rcases tk with tk | tk | tk
  · obtain ⟨-, vi, i1, d, ps2, -, hnd, -, -, -, _, -, rfl⟩ := tk
    obtain ⟨n', rfl⟩ := next_dec_shape hnd
    exact .inl rfl
  · have h1 := takenExc_next tk
    obtain ⟨-, -, -, key, r, ar3, ps1, w1, ps2, -, hp, -, -, -, hex, ⟨⟨env, rd, rfl⟩, -⟩⟩ := tk
    obtain ⟨h2, h3⟩ := pair_barrier_next_bar hp
    obtain ⟨n, rfl⟩ := exc_decide_shape hex
    exact .inr ⟨h1, h2, h3⟩
  · have h1 := BeamcProofs.SsaSym.Ext.takenPrim_next tk
    obtain ⟨-, -, -, key, r, ar3, ps1, w1, ps2, -, hp, -, -, ⟨flag, -, hpd⟩, ⟨⟨env, rd, rfl⟩, -⟩⟩ := tk
    obtain ⟨h2, h3⟩ := pair_barrier_next_bar hp
    obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.prim_branch_decide_shape hpd
    exact .inr ⟨h1, h2, h3⟩

/-- The taken row, as the pairing cursors see it: like any row, they stay or both move by one. -/
theorem src_taken_cursors {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w')) :
    Cursors ps ps' := by
  rcases src_taken_keep h with e | ⟨h1, h2, h3⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e2, e3⟩ := Prod.mk.inj e2
    exact ⟨e3, .inl ⟨e1, e2⟩⟩
  · exact ⟨h3, .inr ⟨h1, h2⟩⟩

/-! ## The join rows of BRANCH-JOIN -/

theorem join_row_pair {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {ins : ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Usize × U32)} {r : Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_row ar f ps ins saved = ok (r, ar', ps', saved')) :
    Kept ps ps' := by
  have leaf : ∀ {r0 : Bool} {a0 : ssa_sym.sym.Arena} {s0 : alloc.vec.Vec (Usize × U32)},
      (ok (r0, a0, ps, s0) : Result (Bool × ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32))) =
        ok (r, ar', ps', saved') → Kept ps ps' := by
    intro r0 a0 s0 e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_row at h
  bindv h as uses with hu
  bindv h as ⟨args, ar1⟩ with hs
  cases c1 : ar1.overflow
  case true => exact leaf (iteB_t c1 h)
  replace h := iteB_f c1 h
  bindv h as b1 with hb1
  cases c2 : b1
  case true => exact leaf (iteB_t c2 h)
  replace h := iteB_f c2 h
  bindv h as b2 with hb2
  cases c3 : b2
  case true => exact leaf (iteB_t c3 h)
  replace h := iteB_f c3 h
  bindv h as ⟨s3, ar2⟩ with hq
  cases c4 : ar2.overflow
  case true => exact leaf (iteB_t c4 h)
  replace h := iteB_f c4 h
  split at h
  · cases c5 : (alloc.vec.Vec.len s3.defs != 1#usize)
    case true => exact leaf (iteB_t c5 h)
    replace h := iteB_f c5 h
    bindv h as ⟨vi, i1⟩ with hx
    by_cases c6 : i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE
    · exact leaf (iteP_t c6 h)
    replace h := iteP_f c6 h
    bindv h as u with hu2
    by_cases c7 : u >= alloc.vec.Vec.len ps.env
    · exact leaf (iteP_t c7 h)
    replace h := iteP_f c7 h
    by_cases c8 : u >= alloc.vec.Vec.len ps.readable
    · exact leaf (iteP_t c8 h)
    replace h := iteP_f c8 h
    bindv h as i4 with hi4
    bindv h as saved1 with hsv
    bindv h as ⟨z, back⟩ with hm
    bindv h as ⟨z1, back1⟩ with hm1
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
  all_goals exact leaf h

theorem join_loop0_pair {f : ssa.SsaFunction} {t : Usize} {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {saved saved' : alloc.vec.Vec (Usize × U32)} {ok1 ok2 : Bool} {k : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 ar f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types ps t saved ok1 k = ok (ar', ps', saved', ok2)) :
    Kept ps ps' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool × Usize) =>
      Kept ps st.2.1)
    (fun (r : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool) =>
      Kept ps r.2.1) ?_ ?_ _ _ rfl h
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ x' I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, ex, -, -, sb, si, -, -, hj⟩ | ⟨e, -⟩
    · cases ex
      exact (join_row_pair hj).trans I1
    · cases e
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ r I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, e, -⟩ | ⟨e, -⟩
    · cases e
    · cases e
      exact I1

theorem join_loop1_pair {saved : alloc.vec.Vec (Usize × U32)} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {j : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1 ps saved j = ok ps') : Kept ps ps' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1 at h
  exact loop_keeps_field _ (fun p => (p.next_pair, p.next_bar, RowHeld p)) (fun st rr hs => by
    rcases st with ⟨p1, d1⟩
    change BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1.body saved p1 d1 = ok rr at hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1.body at hs
    by_cases hlt : d1 < alloc.vec.Vec.len saved
    · replace hs := iteP_t hlt hs
      bindv hs as ⟨i1, z0⟩ with ha
      bindv hs as ⟨z, back⟩ with hm
      bindv hs as d1 with hd1
      cases Result.ok_injective hs
      rfl
    · replace hs := iteP_f hlt hs
      cases Result.ok_injective hs
      rfl) _ _ h

/-- Binding a block's parameters keeps the target's part of the record and the step counter. -/
theorem bind_params_held {f : ssa.SsaFunction} {p q : BeamcCore.CertCheck.certcheck_mach.path_check.P} {t : U32}
    {a : Slice U32} (h : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f p t a = ok (true, q)) :
    RowHeld q = RowHeld p := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params at h
  bindv h as i with hi
  bindv h as sb with hsb
  bad_if (alloc.vec.Vec.len sb.params != Slice.len a) as c1 in h
  bindv h as ps1 with hl1
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params_loop at hl1
  exact loop_keeps_field _ (fun p => RowHeld p) (fun st rr hs => by
    rcases st with ⟨p1, d1⟩
    dsimp only at hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params_loop.body at hs
    by_cases hlt : d1 < alloc.vec.Vec.len sb.params
    · replace hs := iteP_t hlt hs
      bindv hs as x with hx
      bindv hs as vi with hvi
      bindv hs as i2 with hi2
      bindv hs as ⟨z, back⟩ with hm
      bindv hs as d1 with hd1
      cases Result.ok_injective hs
      rfl
    · replace hs := iteP_f hlt hs
      cases Result.ok_injective hs
      rfl) _ _ hl1

/-! ## Terminators -/

/-- `self_tail_entry` makes an edge of a tail call to the function itself only. -/
theorem self_tail_entry_edge {f : ssa.SsaFunction} {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym}
    {t : U32} {a : alloc.vec.Vec U32} (h : BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry f ts = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a)) :
    ∃ vs, ts = .TailCall f.id vs := by
  cases ts
  case TailCall callee vs =>
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry at h
    dsimp only at h
    split at h
    · rename_i hc
      exact ⟨vs, by rw [hc]⟩
    · have e := Result.ok_injective h
      simp at e
  all_goals
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry at h
    have e := Result.ok_injective h
    simp at e

/-- `is_tuple`'s decision before a `TupleArity` switch (U2) consumes no pair. -/
theorem switch_is_tuple_keep {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {ta b : Bool} {v : U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.switch_is_tuple ar ps px ta v w = ok (b, ar', ps', w')) :
    Kept ps ps' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.switch_is_tuple at h
  cases ta
  · have e := Result.ok_injective (iteB_f (c := false) rfl h)
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
  replace h := iteB_t (c := true) rfl h
  bindv h as i with hi
  bindv h as ⟨cond, ar1⟩ with hc
  bindv h as ⟨o, ps1⟩ with hnd
  obtain ⟨n, rfl⟩ := next_dec_shape hnd
  cases o with
  | none =>
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
  | some d =>
    bindv h as ⟨jj, ar2, w1⟩ with hj
    cases jj
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      rw [← e.2.2.1]
    · bindv h as dv with hdv
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      rw [← e.2.2.1]

/-- `src_switch`'s decisions consume no pair. -/
theorem src_switch_pair {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {val : ssa.ValId}
    {kind : ssa.SwitchKind} {cases : Slice ssa.SwitchCase} {dflt : ssa.BlockId}
    {dargs : Slice ssa.ValId} {arm : U32} {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_switch ar f px ps val kind cases dflt dargs arm w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w')) : Kept ps ps' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_switch at h
  bindv h as ta with hta
  bindv h as vi0 with hvi0
  bad_ifp vi0 >= alloc.vec.Vec.len f.val_types as cv in h
  bindv h as vt0 with hvt0
  bindv h as b10 with hb10
  bad_if b10 as cb in h
  bindv h as i with hi
  bad_ifp i > Slice.len cases as c2 in h
  bindv h as ⟨v, ar1⟩ with hv
  bad_if ar1.overflow as c3 in h
  bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as c4 in h
  bindv h as ⟨t0, art, pst, wt⟩ with ht
  bad_if art.overflow as c4b in h
  bindv h as last with hl
  bindv h as ⟨v1, v2, i3, b1, ps1, w1, ok1⟩ with hlp
  bad_if b1 as c5 in h
  cases c6 : ok1
  · exact absurd (iteB_f c6 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t c6 h
  bindv h as ⟨tb, targs⟩ with htg
  bindv h as ⟨ea, ar2⟩ with hea
  bad_if ar2.overflow as c7 in h
  bindv h as b3 with hb3
  bad_if b3 as c8 in h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  rw [← e.2.2.1]
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_switch_loop at hlp
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : alloc.vec.Vec ssa_sym.sym.Node × alloc.vec.Vec U32 × U32 × Bool × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 ×
      Bool × Usize) => Kept ps st.2.2.2.2.1)
    (fun (r : alloc.vec.Vec ssa_sym.sym.Node × alloc.vec.Vec U32 × U32 × Bool × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 ×
      Bool) => Kept ps r.2.2.2.2.1) ?_ ?_ _ _ (switch_is_tuple_keep ht) hlp
  · rintro ⟨n1, t1, f1, o1, p1, w1, k1, j1⟩ x' I1 step
    dsimp only at step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_switch_loop.body at step
    cases k1
    · have e := Result.ok_injective (iteB_f (c := false) rfl step); simp at e
    replace step := iteB_t (c := true) rfl step
    by_cases hlt : j1 < last
    swap
    · have e := Result.ok_injective (iteP_f hlt step); simp at e
    replace step := iteP_t hlt step
    bindv step as sc with hsc
    bindv step as ⟨cd, a2⟩ with hcd
    bindv step as ⟨a3, p3, w3, o3⟩ with hmid
    bindv step as o4 with ho4
    bindv step as j2 with hj2
    cases ControlFlow.cont.inj (Result.ok_injective step)
    show Kept ps p3
    by_cases hcn : cd = BeamcCore.CertCheck.ssa_sym.sym.NONE
    · have e := Result.ok_injective (iteP_t hcn hmid)
      simp only [Prod.mk.injEq] at e
      rw [← e.2.1]; exact I1
    replace hmid := iteP_f hcn hmid
    bindv hmid as ⟨od, p2⟩ with hnd
    obtain ⟨n, rfl⟩ := next_dec_shape hnd
    cases od with
    | none =>
      have e := Result.ok_injective hmid
      simp only [Prod.mk.injEq] at e
      rw [← e.2.1]; exact I1
    | some d =>
      bindv hmid as ⟨jj, a4, w4⟩ with hjs
      bindv hmid as ⟨p4, b4⟩ with hp4
      have e := Result.ok_injective hmid
      simp only [Prod.mk.injEq] at e
      rw [← e.2.1]
      cases jj
      · have e4 := Result.ok_injective (iteB_f (c := false) rfl hp4)
        rw [← (Prod.mk.inj e4).1]; exact I1
      · replace hp4 := iteB_t (c := true) rfl hp4
        bindv hp4 as dv with hdv
        have e4 := Result.ok_injective hp4
        rw [← (Prod.mk.inj e4).1]; exact I1
  · rintro ⟨n1, t1, f1, o1, p1, w1, k1, j1⟩ r I1 step
    dsimp only at step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_switch_loop.body at step
    cases k1
    · cases ControlFlow.done.inj (Result.ok_injective (iteB_f (c := false) rfl step)); exact I1
    replace step := iteB_t (c := true) rfl step
    by_cases hlt : j1 < last
    swap
    · cases ControlFlow.done.inj (Result.ok_injective (iteP_f hlt step)); exact I1
    replace step := iteP_t hlt step
    bindv step as sc with hsc
    bindv step as ⟨cd, a2⟩ with hcd
    bindv step as ⟨a3, p3, w3, o3⟩ with hmid
    bindv step as o4 with ho4
    bindv step as j2 with hj2
    have e := Result.ok_injective step
    simp at e

/-- **An edge out of a block**: a `Jump`, a `Branch`, a `Switch`, or a self tail call; no pair is
consumed. -/
theorem src_term_edge {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {blk : ssa.SsaBlock}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) :
    Kept ps ps' ∧
      (((∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2) ∨
        (∃ val kind cases dflt dargs, blk.term = .Switch val kind cases dflt dargs) ∨
        ∃ args, blk.term = .TailCallDirect f.id args) := by
  by_cases hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2
  · refine ⟨?_, .inl hj⟩
    obtain ⟨uses, ops, ar1, cond, edges, hu, hs, nov1, hn, hts, e, he, het, hav, hcase⟩ :=
      src_term_goto h hb hj
    rcases hcase with ⟨-, -, rfl, -⟩ | ⟨-, -, d, ps1, hnd, -, -, _, -, rfl⟩ |
        ⟨-, -, d, ps1, ar2, w1, hnd, -, -, hbj, -⟩
    · rfl
    · obtain ⟨n, rfl⟩ := next_dec_shape hnd
      rfl
    · obtain ⟨n, rfl⟩ := next_dec_shape hnd
      obtain ⟨-, c2, arJ, hjc, hc2, -⟩ := branch_join_step_join hbj
      obtain ⟨t', arL, psL, saved, uses', ops', hl0, -, -, -, hl1⟩ := join_cond_some hjc hc2
      have h0 := join_loop0_pair (f := f) hl0
      have h1 := join_loop1_pair hl1
      exact h1.trans h0
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_term at h
  obtain ⟨sb, hsb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  obtain ⟨uses, hu, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨⟨ops, ar1⟩, hs, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h3) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h4 := iteB_f hov h3
  obtain ⟨b1, hb1, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h5) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h6 := iteB_f hb1f h5
  rw [eb] at h6 hu
  generalize blk.term = tm at h6 hu hj ⊢
  cases tm
  case Jump d a => exact absurd (.inl ⟨d, a, rfl⟩) hj
  case Branch c t1 a1 t2 a2 => exact absurd (.inr ⟨c, t1, a1, t2, a2, rfl⟩) hj
  case Switch val kind cases dflt dargs =>
    exact ⟨src_switch_pair h6, .inr (.inl ⟨_, _, _, _, _, rfl⟩)⟩
  case TailCallBif m fn args =>
    exfalso
    bad_if (arm != 0#u32) as c1 in h6
    bindv h6 as b2 with hb2
    cases c2 : b2
    · have e := Result.ok_injective (iteB_f c2 h6); simp at e
    replace h6 := iteB_t c2 h6
    bindv h6 as imm1 with himm1
    bindv h6 as v with hv
    bindv h6 as ⟨paired, ar2, ps1, w1⟩ with hpb
    bad_if ar2.overflow as c3 in h6
    cases paired with
    | none => have e := Result.ok_injective h6; simp at e
    | some res =>
      by_cases c4 : alloc.vec.Vec.len res = 1#usize
      · replace h6 := iteP_t c4 h6
        bindv h6 as i4 with hi4
        bindv h6 as vs with hvs
        have e := Result.ok_injective h6; simp at e
      · have e := Result.ok_injective (iteP_f c4 h6); simp at e
  case TailCallApply m fn args =>
    exfalso
    rcases src_tail_apply_out h6 with ⟨e, he⟩ | ⟨-, ts, _, _, _, he, -⟩ <;> cases he
  all_goals
    obtain ⟨ts0, hts, h7⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h6
    have heq := term_sym_eq hts
    cases ts0
    all_goals first
      | (simp [absTermSym, termSym] at heq; done)
      | (have e := Result.ok_injective h7; simp at e; done)
      | (cases ha : (arm != 0#u32)
         · replace h7 := iteB_f ha h7
           obtain ⟨so, hso, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
           have e := Result.ok_injective h8
           simp only [Prod.mk.injEq] at e
           obtain ⟨rfl, -, rfl, -⟩ := e
           obtain ⟨vs, hvs⟩ := self_tail_entry_edge hso
           first
             | (cases hvs; done)
             | (cases hvs
                have h0 := congrArg (fun x => match x with | TermSym.tailCall c _ => c | _ => 0) heq
                simp only [absTermSym, termSym] at h0
                exact ⟨rfl, .inr (.inr ⟨_, congrArg (fun x => ssa.SsaTerm.TailCallDirect x _)
                  (UScalar.eq_of_val_eq h0.symm)⟩)⟩)
         · have e := Result.ok_injective (iteB_t ha h7); simp at e)
      | (cases ha : (arm != 0#u32)
         · replace h7 := iteB_f ha h7
           cases hl : (alloc.vec.Vec.len ops != 1#usize)
           · replace h7 := iteB_f hl h7
             obtain ⟨i1, hi1, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
             have e := Result.ok_injective h8; simp at e
           · have e := Result.ok_injective (iteB_t hl h7); simp at e
         · have e := Result.ok_injective (iteB_t ha h7); simp at e)
      | (cases ha : (arm != 0#u32)
         · have e := Result.ok_injective (iteB_f ha h7); simp at e
         · have e := Result.ok_injective (iteB_t ha h7); simp at e)

/-- **An accepted terminator consumes no pair, or leaves by a barrier (`LeftTerm`), which consumes one.** -/
theorem src_term_pair {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {o : BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut} {blk : ssa.SsaBlock}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (o, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (nb : ∀ x, o ≠ .Bad x) :
    Kept ps ps' ∨
      (ps'.next_pair.val = ps.next_pair.val + 1 ∧ ps'.next_bar.val = ps.next_bar.val + 1 ∧
        RowHeld ps' = RowHeld ps ∧ (∃ ts, o = .Exit ts) ∧
        LeftTerm blk.term) := by
  cases o with
  | Bad x => exact absurd rfl (nb x)
  | Edge t a => exact .inl (src_term_edge h hb).1
  | Raise c r =>
    obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := src_term_raise h hb
    exact .inl rfl
  | Exit ts =>
    by_cases hbif : LeftTerm blk.term
    · obtain ⟨ar1, _, _, _, res, r, hpb, -⟩ := src_term_left h hb hbif
      exact .inr ⟨pair_barrier_next hpb, (pair_barrier_next_bar hpb).1,
        (pair_barrier_next_bar hpb).2, ⟨ts, rfl⟩, hbif⟩
    · obtain ⟨-, -, -, -, -, -, -, rfl, -⟩ := src_term_exit h hb hbif
      exact .inl rfl

end BeamcProofs.SsaSym.Ext
