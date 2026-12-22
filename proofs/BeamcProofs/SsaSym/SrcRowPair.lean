import BeamcProofs.SsaSym.SrcWalk

/-!
# What a src row does to the barrier pairs (EVENT-STEP's src side; LV)

`src_rows_sound` (rule 8) runs over rows that consume no barrier pair (`RowsNext`'s `noPair`) and
are not the block's taken failure row. This file reads both off the walk's state:

* `src_row_pair`: a `Next` row keeps `next_pair`, or consumes one pair (an effect row);
* `src_row_taken_ne_next`: the taken failure row never goes on to the next row.
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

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

theorem srcTail_pair {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args false w = ok (.Next, ar', ps', w')) :
    ps'.next_pair = ps.next_pair ∨ ps'.next_pair.val = ps.next_pair.val + 1 := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  split at h
  · -- Pure
    replace h := iteB_f (c := false) rfl h
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bindv h as ⟨vi, i1⟩ with hx
    bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨-, rfl, -⟩ := ok_next h
    exact Or.inl rfl
  · -- Fallible
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bad_ifp s3.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE as hfn in h
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · exact absurd h bad_ne
    bindv h as ⟨just, ar3, w1⟩ with hj
    bad_if ar3.overflow as hov3 in h
    cases just
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as dv with hdv
    replace h := iteB_f (c := false) rfl h
    bindv h as ⟨vi, i1⟩ with hx
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨-, rfl, -⟩ := ok_next h
    obtain ⟨n, rfl⟩ := next_dec_shape hnd
    exact Or.inl rfl
  · -- Raising
    replace h := iteB_f (c := false) rfl h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h bad_ne
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h bad_ne
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ps2 with hl
    obtain ⟨-, rfl, -⟩ := ok_next h
    have h2 := loop_keeps_pair (β := BeamcCore.CertCheck.certcheck_mach.path_check.P) _ (fun st rr hs => by
      rcases st with ⟨p1, d1⟩
      change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop0.body s3.defs r p1 d1 = ok rr at hs
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop0.body at hs
      by_cases hlt : d1 < alloc.vec.Vec.len s3.defs
      · replace hs := iteP_t hlt hs
        bindv hs as a with ha
        bindv hs as ⟨b, c⟩ with hbb
        bindv hs as i2 with hi2
        bindv hs as ⟨z, back⟩ with hm
        bindv hs as d1 with hd1
        cases Result.ok_injective hs
        rfl
      · replace hs := iteP_f hlt hs
        cases Result.ok_injective hs
        rfl) _ _ hl
    have h2v := congrArg (·.val) h2
    try simp only at h2v
    have h1 := pair_barrier_next hp
    exact Or.inr (by omega)
  · -- Effect
    replace h := iteB_f (c := false) rfl h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h bad_ne
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h bad_ne
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ps2 with hl
    obtain ⟨-, rfl, -⟩ := ok_next h
    have h2 := loop_keeps_pair (β := BeamcCore.CertCheck.certcheck_mach.path_check.P) _ (fun st rr hs => by
      rcases st with ⟨p1, d1⟩
      change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop1.body s3.defs r p1 d1 = ok rr at hs
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop1.body at hs
      by_cases hlt : d1 < alloc.vec.Vec.len s3.defs
      · replace hs := iteP_t hlt hs
        bindv hs as a with ha
        bindv hs as ⟨b, c⟩ with hbb
        bindv hs as i2 with hi2
        bindv hs as ⟨z, back⟩ with hm
        bindv hs as d1 with hd1
        cases Result.ok_injective hs
        rfl
      · replace hs := iteP_f hlt hs
        cases Result.ok_injective hs
        rfl) _ _ hl
    have h2v := congrArg (·.val) h2
    try simp only at h2v
    have h1 := pair_barrier_next hp
    exact Or.inr (by omega)
  · -- Marker
    replace h := iteB_f (c := false) rfl h
    obtain ⟨-, rfl, -⟩ := ok_next h
    exact Or.inl rfl
  · exact absurd h bad_ne

theorem srcTail_taken_ne_next {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args true w = ok (.Next, ar', ps', w')) :
    False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  split at h
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bad_ifp s3.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE as hfn in h
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · exact absurd h bad_ne
    bindv h as ⟨just, ar3, w1⟩ with hj
    bad_if ar3.overflow as hov3 in h
    cases just
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as dv with hdv
    replace h := iteB_t (c := true) rfl h
    cases hx : s3.exit with
    | none => rw [hx] at h; exact absurd h bad_ne
    | some tt =>
      rw [hx] at h
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd h bad_ne

theorem srcTailSend_pair {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64} {dst msg : ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend ar1 f px ps ins dst msg args false w = ok (.Next, ar', ps', w')) :
    ps'.next_pair = ps.next_pair ∨ ps'.next_pair.val = ps.next_pair.val + 1 := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  split at h
  · -- Pure
    replace h := iteB_f (c := false) rfl h
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bindv h as ⟨vi, i1⟩ with hx
    bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨-, rfl, -⟩ := ok_next h
    exact Or.inl rfl
  · -- Fallible
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bad_ifp s3.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE as hfn in h
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · exact absurd h bad_ne
    bindv h as ⟨just, ar3, w1⟩ with hj
    bad_if ar3.overflow as hov3 in h
    cases just
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as dv with hdv
    replace h := iteB_f (c := false) rfl h
    bindv h as ⟨vi, i1⟩ with hx
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨-, rfl, -⟩ := ok_next h
    obtain ⟨n, rfl⟩ := next_dec_shape hnd
    exact Or.inl rfl
  · -- Raising
    replace h := iteB_f (c := false) rfl h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h bad_ne
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h bad_ne
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨v, ar4⟩ with hv
    bad_if ar4.overflow as hov4 in h
    bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as hvn in h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨-, rfl, -⟩ := ok_next h
    have h1 := pair_barrier_next hp
    exact Or.inr h1
  · -- Effect
    replace h := iteB_f (c := false) rfl h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h bad_ne
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h bad_ne
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨v, ar4⟩ with hv
    bad_if ar4.overflow as hov4 in h
    bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as hvn in h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨-, rfl, -⟩ := ok_next h
    have h1 := pair_barrier_next hp
    exact Or.inr h1
  · -- Marker
    replace h := iteB_f (c := false) rfl h
    obtain ⟨-, rfl, -⟩ := ok_next h
    exact Or.inl rfl
  · exact absurd h bad_ne

theorem srcTailSend_taken_ne_next {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64} {dst msg : ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend ar1 f px ps ins dst msg args true w = ok (.Next, ar', ps', w')) :
    False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  split at h
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bad_ifp s3.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE as hfn in h
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · exact absurd h bad_ne
    bindv h as ⟨just, ar3, w1⟩ with hj
    bad_if ar3.overflow as hov3 in h
    cases just
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as dv with hdv
    replace h := iteB_t (c := true) rfl h
    cases hx : s3.exit with
    | none => rw [hx] at h; exact absurd h bad_ne
    | some tt =>
      rw [hx] at h
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd h bad_ne

/-- **A `Next` row ran one of the two row tails**, from the row's walk state. -/
theorem src_row_tail {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {takes : Bool}
    {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k takes w = ok (.Next, ar', ps', w')) :
    ∃ ins args ar1, BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args takes w = ok (.Next, ar', ps', w') ∨
      ∃ dst msg, BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend ar1 f px ps ins dst msg args takes w =
        ok (.Next, ar', ps', w') := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row at h
  bindv h as blk with hb
  bindv h as ins with hi
  bindv h as uses with hu
  bindv h as ⟨args, ar1⟩ with hs
  bad_if ar1.overflow as hov1 in h
  bindv h as b1 with hb1
  bad_if b1 as hb1f in h
  refine ⟨ins, args, ar1, ?_⟩
  clear hi hu hs hb1
  cases ins
  case CallBif x0 x1 x2 x3 x4 =>
    bindv h as hk with hhk
    cases hkb : hk
    · exact absurd (iteB_f hkb h) bad_ne
    · exact Or.inl (iteB_t hkb h)
  case Send => exact Or.inr ⟨_, _, h⟩
  all_goals exact Or.inl h

/-- **A `Next` row keeps the pair counter or consumes one pair.** -/
theorem src_row_pair {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w')) :
    ps'.next_pair = ps.next_pair ∨ ps'.next_pair.val = ps.next_pair.val + 1 := by
  obtain ⟨_, _, _, h | ⟨_, _, h⟩⟩ := src_row_tail h
  · exact srcTail_pair h
  · exact srcTailSend_pair h

/-- **The taken failure row leaves the block.** -/
theorem src_row_taken_ne_next {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64} :
    BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w ≠ ok (.Next, ar', ps', w') := by
  intro h
  obtain ⟨_, _, _, h | ⟨_, _, h⟩⟩ := src_row_tail h
  · exact srcTail_taken_ne_next h
  · exact srcTailSend_taken_ne_next h

end BeamcProofs.SsaSym.Ext
