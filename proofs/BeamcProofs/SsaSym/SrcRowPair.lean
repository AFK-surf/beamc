import BeamcProofs.SsaSym.SrcWalk

/-!
# What a src row does to the barrier pairs (EVENT-STEP's src side; LV)

`src_rows_sound` (rule 8) runs over rows that consume no barrier pair (`RowsNext`'s `noPair`) and
are not the block's taken failure row. This file reads both off the walk's state:

* `src_row_pair`: a `Next` row keeps the two pairing cursors, or advances both by one (an effect row);
* `src_row_taken_ne_next`: the taken failure row never goes on to the next row.
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result ControlFlow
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

/-- The target walk's log in the record: the barriers, the literals held, the logged ones, the closed
epochs', the alive tables, the epochs a collection opened. The src walk only reads it. -/
abbrev Log (p : BeamcCore.CertCheck.certcheck_mach.path_check.P) :=
  (p.bars, p.lits, p.lit_at, p.lits_ep, p.alive, p.gc_epochs)

/-- What the src walk only reads of the record: the target's log, and what `path` handed over from the target walk's
last state (its epoch, memory, heap words, room and the collections' names). -/
abbrev Held (p : BeamcCore.CertCheck.certcheck_mach.path_check.P) :=
  (Log p, p.epoch, p.mem, p.heap, p.heap0, p.room, p.moved, p.past, p.seed)

/-- What one row or terminator keeps of the record: the target's part and the step counter, which `src_block`
advances after each. -/
abbrev RowHeld (p : BeamcCore.CertCheck.certcheck_mach.path_check.P) := (Held p, p.step)

/-- **The target's part of the record and the step counter are kept (`RowHeld`), and the two pairing cursors**
(`next_pair`, `next_bar`) stay, or both advance by one. -/
def Cursors (p q : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  RowHeld q = RowHeld p ∧ ((q.next_pair = p.next_pair ∧ q.next_bar = p.next_bar) ∨
    (q.next_pair.val = p.next_pair.val + 1 ∧ q.next_bar.val = p.next_bar.val + 1))

/-- A paired barrier advances `next_bar` too, and keeps the target's part and the step counter. -/
theorem pair_barrier_next_bar {ar ar1 : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {key} {w w1 : U64}
    {r : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1)) :
    ps1.next_bar.val = ps.next_bar.val + 1 ∧ RowHeld ps1 = RowHeld ps := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier at h
  bad_ifp ps.next_pair >= alloc.vec.Vec.len px.pairs as c1 in h
  bad_ifp ps.next_bar >= alloc.vec.Vec.len ps.bars as c2 in h
  bindv h as ⟨ts, ss⟩ with h1
  bindv h as bar with h2
  bad_if (ts != bar.step) as c3 in h
  bad_if (ss != ps.step) as c4 in h
  rcases key with ⟨i2, v, v1⟩
  bad_if (bar.op != i2) as c5 in h
  bindv h as b with hb
  bad_if b as c6 in h
  bindv h as sa with hsa
  bindv h as al with hal
  bad_if (alloc.vec.Vec.len bar.args != al) as c7 in h
  bindv h as ⟨b1, ar1', w1'⟩ with hbo
  cases c8 : b1
  · exact absurd (iteB_f c8 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t c8 h
  bindv h as res with hres
  bindv h as i5 with hi5
  bindv h as i6 with hi6
  obtain ⟨-, -, rfl, -⟩ : some res = some r ∧ ar1' = ar1 ∧ _ = ps1 ∧ w1' = w1 := by
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2⟩
  have := UScalar.add_equiv ps.next_bar 1#usize
  rw [hi5] at this
  simp at this
  refine ⟨?_, rfl⟩
  simp only
  omega

/-- A loop whose body keeps a field of the walk state keeps it. -/
theorem loop_keeps_field {β : Type}
    (body : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize → Result (ControlFlow (BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize) BeamcCore.CertCheck.certcheck_mach.path_check.P)) (π : BeamcCore.CertCheck.certcheck_mach.path_check.P → β)
    (hb : ∀ st r, body st = ok r → match r with
      | .cont st' => π st'.1 = π st.1
      | .done p => π p = π st.1)
    (st : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize) (p : BeamcCore.CertCheck.certcheck_mach.path_check.P) (h : loop body st = ok p) : π p = π st.1 := by
  exact BeamcProofs.Opt.Escape.loop_success body (fun x => π x.1 = π st.1)
    (fun y => π y = π st.1)
    (fun x x' hx hs => by have := hb x _ hs; simp only at this; rw [this, hx])
    (fun x y hx hs => by have := hb x _ hs; simp only at this; rw [this, hx]) st p rfl h

/-- A `Send` row has no exception edge. -/
theorem send_no_exit {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {dst dest msg : ssa.ValId} {reds : Bool}
    {args : Slice U32} {s3 : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar f (.Send dst dest msg reds) args =
      ok (s3, ar')) : s3.exit = none := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym at h
  simp only [Std.bind_ok] at h
  bindv h as defs with hd
  cases Result.ok_injective h
  rfl

/-- A row taken past `takes_without_edge` has an exception edge. -/
theorem edge_of_taken {handler : U32} {bt : Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.takes_without_edge true handler = ok bt) (hf : bt = false) :
    handler ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE := by
  rintro rfl
  subst hf
  simp [BeamcCore.CertCheck.certcheck_mach.path_check.takes_without_edge] at h

theorem srcTail_pair {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args false w = ok (.Next, ar', ps', w')) :
    Cursors ps ps' := by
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
    obtain ⟨-, rfl, -⟩ := ok_next h
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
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
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · -- Raising
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h bad_ne
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h bad_ne
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps1x, w2⟩ with hex
    by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · replace h := iteP_t hraised h
      bindv h as ps3c with hcl
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteP_f hraised h
    bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
    bindv h as ps2 with hl
    obtain ⟨-, rfl, -⟩ := ok_next h
    have h2 := loop_keeps_field _ (fun p => (p.next_pair, p.next_bar, RowHeld p)) (fun st rr hs => by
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
    obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
    obtain ⟨h2b, h2c⟩ := Prod.mk.inj h2b
    obtain ⟨h3a, h3b⟩ := pair_barrier_next_bar hp
    have h3c := pair_barrier_next hp
    obtain ⟨nd, rfl⟩ := exc_decide_shape hex
    exact ⟨h2c.trans h3b, Or.inr ⟨by rw [h2a]; exact h3c, by rw [h2b]; exact h3a⟩⟩
  · -- Effect
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h bad_ne
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h bad_ne
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps1x, w2⟩ with hex
    by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · replace h := iteP_t hraised h
      bindv h as ps3c with hcl
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteP_f hraised h
    bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
    bindv h as ps2 with hl
    obtain ⟨-, rfl, -⟩ := ok_next h
    have h2 := loop_keeps_field _ (fun p => (p.next_pair, p.next_bar, RowHeld p)) (fun st rr hs => by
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
    obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
    obtain ⟨h2b, h2c⟩ := Prod.mk.inj h2b
    obtain ⟨h3a, h3b⟩ := pair_barrier_next_bar hp
    have h3c := pair_barrier_next hp
    obtain ⟨nd, rfl⟩ := exc_decide_shape hex
    exact ⟨h2c.trans h3b, Or.inr ⟨by rw [h2a]; exact h3c, by rw [h2b]; exact h3a⟩⟩
  · -- Marker
    replace h := iteB_f (c := false) rfl h
    obtain ⟨-, rfl, -⟩ := ok_next h
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd h bad_ne

theorem srcTail_taken_ne_next {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args true w = ok (.Next, ar', ps', w')) :
    False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s0, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  kindv h as s0, s3 with es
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
  · bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h bad_ne
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h bad_ne
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps1x, w2⟩ with hex
    by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · replace h := iteP_t hraised h
      bindv h as ps3c with hcl
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteP_f hraised h
    bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
    exact edge_of_taken hbt hbtf ((exc_decide_facts hex).2.1 (by simpa using hvalid) rfl)
  · bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h bad_ne
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h bad_ne
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps1x, w2⟩ with hex
    by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · replace h := iteP_t hraised h
      bindv h as ps3c with hcl
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteP_f hraised h
    bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
    exact edge_of_taken hbt hbtf ((exc_decide_facts hex).2.1 (by simpa using hvalid) rfl)
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd h bad_ne

theorem srcTailSend_pair {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64} {dst msg : ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend ar1 f px ps ins dst msg args false w = ok (.Next, ar', ps', w')) :
    Cursors ps ps' := by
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
    obtain ⟨-, rfl, -⟩ := ok_next h
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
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
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · -- Raising
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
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
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨-, rfl, -⟩ := ok_next h
    have h1 := pair_barrier_next hp
    obtain ⟨h2, h3⟩ := pair_barrier_next_bar hp
    exact ⟨h3, Or.inr ⟨h1, h2⟩⟩
  · -- Effect
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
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
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨-, rfl, -⟩ := ok_next h
    have h1 := pair_barrier_next hp
    obtain ⟨h2, h3⟩ := pair_barrier_next_bar hp
    exact ⟨h3, Or.inr ⟨h1, h2⟩⟩
  · -- Marker
    replace h := iteB_f (c := false) rfl h
    obtain ⟨-, rfl, -⟩ := ok_next h
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd h bad_ne

theorem srcTailSend_taken_ne_next {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64} {dst dest msg : ssa.ValId} {reds : Bool}
    (hins : ins = .Send dst dest msg reds)
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend ar1 f px ps ins dst msg args true w = ok (.Next, ar', ps', w')) :
    False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s0, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  kindv h as s0, s3 with es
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
  · -- a `Send` has no exception edge, so its row is never taken
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    rw [hins] at hq
    rw [es.2.2.1, send_no_exit hq] at hh
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.exit_block at hh
    exact edge_of_taken hbt hbtf (Result.ok_injective hh).symm
  · -- a `Send` has no exception edge, so its row is never taken
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    rw [hins] at hq
    rw [es.2.2.1, send_no_exit hq] at hh
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.exit_block at hh
    exact edge_of_taken hbt hbtf (Result.ok_injective hh).symm
  · exact absurd (iteB_t (c := true) rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd h bad_ne

/-- **The `Prim` row body keeps `RowHeld` and advances both pairing cursors by one on an effect row.** -/
private theorem prim_loop60_held {v : alloc.vec.Vec (ssa.ValId × U32)} {res : alloc.vec.Vec U32}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop60 ps v res d = ok ps') :
    (ps'.next_pair, ps'.next_bar, RowHeld ps') = (ps.next_pair, ps.next_bar, RowHeld ps) := by
  exact loop_keeps_field _ (fun p => (p.next_pair, p.next_bar, RowHeld p)) (fun st rr hs => by
    rcases st with ⟨p1, d1⟩
    change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop60.body v res p1 d1 = ok rr at hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop60.body at hs
    by_cases hlt : d1 < alloc.vec.Vec.len v
    · replace hs := iteP_t hlt hs
      bindv hs as i1 with hi1
      bindv hs as i2 with hi2
      bindv hs as ⟨vi, x⟩ with hvi
      bindv hs as i3 with hi3
      bindv hs as ⟨z, back⟩ with hm
      dsimp only at hs
      cases Result.ok_injective hs
      rfl
    · replace hs := iteP_f hlt hs
      cases Result.ok_injective hs
      rfl) _ _ h

private theorem prim_loop61_held {v : alloc.vec.Vec (ssa.ValId × U32)} {res : alloc.vec.Vec U32}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop61 ps v res d = ok ps') :
    (ps'.next_pair, ps'.next_bar, RowHeld ps') = (ps.next_pair, ps.next_bar, RowHeld ps) := by
  exact loop_keeps_field _ (fun p => (p.next_pair, p.next_bar, RowHeld p)) (fun st rr hs => by
    rcases st with ⟨p1, d1⟩
    change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop61.body v res p1 d1 = ok rr at hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop61.body at hs
    by_cases hlt : d1 < alloc.vec.Vec.len v
    · replace hs := iteP_t hlt hs
      bindv hs as i1 with hi1
      bindv hs as ⟨vi, x⟩ with hvi
      bindv hs as i2 with hi2
      bindv hs as ⟨z, back⟩ with hm
      dsimp only at hs
      cases Result.ok_injective hs
      rfl
    · replace hs := iteP_f hlt hs
      cases Result.ok_injective hs
      rfl) _ _ h

private theorem prim_loop62_held {v : alloc.vec.Vec (ssa.ValId × U32)} {res : alloc.vec.Vec U32}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop62 ps v res d = ok ps') :
    (ps'.next_pair, ps'.next_bar, RowHeld ps') = (ps.next_pair, ps.next_bar, RowHeld ps) := by
  exact loop_keeps_field _ (fun p => (p.next_pair, p.next_bar, RowHeld p)) (fun st rr hs => by
    rcases st with ⟨p1, d1⟩
    change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop62.body v res p1 d1 = ok rr at hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop62.body at hs
    by_cases hlt : d1 < alloc.vec.Vec.len v
    · replace hs := iteP_t hlt hs
      bindv hs as i1 with hi1
      bindv hs as i2 with hi2
      bindv hs as ⟨vi, x⟩ with hvi
      bindv hs as i3 with hi3
      bindv hs as ⟨z, back⟩ with hm
      dsimp only at hs
      cases Result.ok_injective hs
      rfl
    · replace hs := iteP_f hlt hs
      cases Result.ok_injective hs
      rfl) _ _ h

private theorem prim_loop63_held {v : alloc.vec.Vec (ssa.ValId × U32)} {res : alloc.vec.Vec U32}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop63 ps v res d = ok ps') :
    (ps'.next_pair, ps'.next_bar, RowHeld ps') = (ps.next_pair, ps.next_bar, RowHeld ps) := by
  exact loop_keeps_field _ (fun p => (p.next_pair, p.next_bar, RowHeld p)) (fun st rr hs => by
    rcases st with ⟨p1, d1⟩
    change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop63.body v res p1 d1 = ok rr at hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop63.body at hs
    by_cases hlt : d1 < alloc.vec.Vec.len v
    · replace hs := iteP_t hlt hs
      bindv hs as i1 with hi1
      bindv hs as ⟨vi, x⟩ with hvi
      bindv hs as i2 with hi2
      bindv hs as ⟨z, back⟩ with hm
      dsimp only at hs
      cases Result.ok_injective hs
      rfl
    · replace hs := iteP_f hlt hs
      cases Result.ok_injective hs
      rfl) _ _ h

private theorem prim_branch_decide_taken_ne_valid {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {flag : U32} {w w' : U64} {ex : U8}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.prim_branch_decide ar ps px flag true w =
      ok (ex, ar', ps', w')) :
    ex ≠ BeamcCore.CertCheck.opt_verify.VALID := by
  have v0 : BeamcCore.CertCheck.opt_verify.VALID ≠ BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED := by
    unfold BeamcCore.CertCheck.opt_verify.VALID BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED; decide
  have bad : ∀ {a : U8} {b : ssa_sym.sym.Arena} {p : BeamcCore.CertCheck.certcheck_mach.path_check.P} {c : U64},
      a ≠ BeamcCore.CertCheck.opt_verify.VALID →
      (ok (a, b, p, c) : Result _) = ok (ex, ar', ps', w') →
      ex ≠ BeamcCore.CertCheck.opt_verify.VALID := by
    intro a b p c hne e
    have e := Result.ok_injective e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -, -, -⟩ := e
    exact hne
  have y1 : BeamcCore.CertCheck.certcheck.CC_DECIDE ≠ BeamcCore.CertCheck.opt_verify.VALID := by
    unfold BeamcCore.CertCheck.certcheck.CC_DECIDE BeamcCore.CertCheck.opt_verify.VALID; decide
  have y2 : BeamcCore.CertCheck.certcheck.REJECT_SIZE ≠ BeamcCore.CertCheck.opt_verify.VALID := by
    unfold BeamcCore.CertCheck.certcheck.REJECT_SIZE BeamcCore.CertCheck.opt_verify.VALID; decide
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
          | true => exact bad v0.symm (iteB_t rfl h)
        · exact bad y2 (iteB_t hov3 h)
  · exact bad y2 (iteB_t hov2 h)

/-- Helper for the `Prim` `b4` pairing step: `ps2 = ps1`. -/
private theorem prim_b4_ps_eq {po : ssa.PrimOp} {o : Option ssa.BlockId}
    {ps1 ps2 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {work1 work2 : U64} {b4 : Bool}
    (h : (match po with
      | .MapGetElements => do
        let b5 ← match o with | none => ok false | some _ => ok true
        ok (ps1, work1, b5)
      | _ => ok (ps1, work1, false)) = ok (ps2, work2, b4)) :
    ps2 = ps1 := by
  cases po <;> try (simp only [Result.ok.injEq, Prod.mk.injEq] at h; exact h.1.symm)
  cases o <;> (simp only [Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at h; exact h.1.symm)

/-- **A `Next` row ran one of the two row tails**, from the row's walk state. -/
theorem src_row_tail {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {takes : Bool}
    {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k takes w = ok (.Next, ar', ps', w')) :
    (∃ ins args ar1, BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args takes w = ok (.Next, ar', ps', w') ∨
      ∃ dst dest msg reds, ins = .Send dst dest msg reds ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend ar1 f px ps ins dst msg args takes w =
          ok (.Next, ar', ps', w')) ∨
    (takes = false ∧ Cursors ps ps') := by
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
  case CallBif x0 x1 x2 x3 x4 =>
    refine Or.inl ⟨.CallBif x0 x1 x2 x3 x4, args, ar1, ?_⟩
    bindv h as hk with hhk
    cases hkb : hk
    · exact absurd (iteB_f hkb h) bad_ne
    · exact Or.inl (iteB_t hkb h)
  case Send => exact Or.inl ⟨_, args, ar1, Or.inr ⟨_, _, _, _, rfl, h⟩⟩
  case Prim x0 x1 x2 x3 =>
    cases takes
    · right
      refine ⟨rfl, ?_⟩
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
        obtain ⟨-, rfl, -⟩ := ok_next h
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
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
        replace h := iteB_f (c := false) rfl h
        bindv h as ⟨vi, i1⟩ with hx
        bindv h as i2 with hi2
        bindv h as ⟨z, back⟩ with hm
        obtain ⟨-, rfl, -⟩ := ok_next h
        obtain ⟨n, rfl⟩ := next_dec_shape hnd
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · bindv h as handler with hh
        bindv h as bt with hbt
        bad_if bt as hbtf in h
        bindv h as o with ho
        rcases o with _ | key
        · exact absurd h bad_ne
        bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
        bad_if ar3.overflow as hov3 in h
        rcases paired with _ | r
        · exact absurd h bad_ne
        change Std.bind _ _ = _ at h
        rw [BeamcProofs.Ssa.bind_eq_ok] at h
        obtain ⟨⟨ps2, work2, b4⟩, hb4, hb⟩ := h
        clear h
        have hps2 : ps2 = ps1 := by
          cases x1 <;> try (simp only [Result.ok.injEq, Prod.mk.injEq] at hb4; exact hb4.1.symm)
          cases x3 <;> (simp only [Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hb4; exact hb4.1.symm)
        subst hps2
        dsimp +zetaDelta only at hb
        cases b4
        · bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in hb
          bindv hb as b3 with hb3
          cases b3
          · exact absurd (iteB_f rfl hb) bad_ne
          replace hb := iteB_t rfl hb
          bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hex
          by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
          · replace hb := iteP_t hraised hb
            bindv hb as ps3c with hcl
            exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
          replace hb := iteP_f hraised hb
          bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
          bindv hb as ps2 with hl
          obtain ⟨-, rfl, -⟩ := ok_next hb
          obtain ⟨h2a, h2b⟩ := Prod.mk.inj (prim_loop61_held hl)
          obtain ⟨h2b, h2c⟩ := Prod.mk.inj h2b
          obtain ⟨h3a, h3b⟩ := pair_barrier_next_bar hp
          have h3c := pair_barrier_next hp
          obtain ⟨nd, rfl⟩ := exc_decide_shape hex
          exact ⟨h2c.trans h3b, Or.inr ⟨by rw [h2a]; exact h3c, by rw [h2b]; exact h3a⟩⟩
        · bindv hb as i2 with hi2
          bad_if (alloc.vec.Vec.len r != i2) as hlr in hb
          bindv hb as s5 with hs5
          bindv hb as b5 with hb5
          cases b5
          · exact absurd (iteB_f rfl hb) bad_ne
          replace hb := iteB_t rfl hb
          bindv hb as i3 with hi3
          bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hpd
          by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
          · replace hb := iteP_t hraised hb
            bindv hb as ps3c with hcl
            exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
          replace hb := iteP_f hraised hb
          bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
          bindv hb as ps2 with hl
          obtain ⟨-, rfl, -⟩ := ok_next hb
          obtain ⟨h2a, h2b⟩ := Prod.mk.inj (prim_loop60_held hl)
          obtain ⟨h2b, h2c⟩ := Prod.mk.inj h2b
          obtain ⟨h3a, h3b⟩ := pair_barrier_next_bar hp
          have h3c := pair_barrier_next hp
          obtain ⟨nd, rfl⟩ := prim_branch_decide_shape hpd
          exact ⟨h2c.trans h3b, Or.inr ⟨by rw [h2a]; exact h3c, by rw [h2b]; exact h3a⟩⟩
      · bindv h as handler with hh
        bindv h as bt with hbt
        bad_if bt as hbtf in h
        bindv h as o with ho
        rcases o with _ | key
        · exact absurd h bad_ne
        bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
        bad_if ar3.overflow as hov3 in h
        rcases paired with _ | r
        · exact absurd h bad_ne
        change Std.bind _ _ = _ at h
        rw [BeamcProofs.Ssa.bind_eq_ok] at h
        obtain ⟨⟨ps2, work2, b4⟩, hb4, hb⟩ := h
        clear h
        have hps2 : ps2 = ps1 := by
          cases x1 <;> try (simp only [Result.ok.injEq, Prod.mk.injEq] at hb4; exact hb4.1.symm)
          cases x3 <;> (simp only [Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hb4; exact hb4.1.symm)
        subst hps2
        dsimp +zetaDelta only at hb
        cases b4
        · bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in hb
          bindv hb as b3 with hb3
          cases b3
          · exact absurd (iteB_f rfl hb) bad_ne
          replace hb := iteB_t rfl hb
          bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hex
          by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
          · replace hb := iteP_t hraised hb
            bindv hb as ps3c with hcl
            exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
          replace hb := iteP_f hraised hb
          bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
          bindv hb as ps2 with hl
          obtain ⟨-, rfl, -⟩ := ok_next hb
          obtain ⟨h2a, h2b⟩ := Prod.mk.inj (prim_loop63_held hl)
          obtain ⟨h2b, h2c⟩ := Prod.mk.inj h2b
          obtain ⟨h3a, h3b⟩ := pair_barrier_next_bar hp
          have h3c := pair_barrier_next hp
          obtain ⟨nd, rfl⟩ := exc_decide_shape hex
          exact ⟨h2c.trans h3b, Or.inr ⟨by rw [h2a]; exact h3c, by rw [h2b]; exact h3a⟩⟩
        · bindv hb as i2 with hi2
          bad_if (alloc.vec.Vec.len r != i2) as hlr in hb
          bindv hb as s5 with hs5
          bindv hb as b5 with hb5
          cases b5
          · exact absurd (iteB_f rfl hb) bad_ne
          replace hb := iteB_t rfl hb
          bindv hb as i3 with hi3
          bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hpd
          by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
          · replace hb := iteP_t hraised hb
            bindv hb as ps3c with hcl
            exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
          replace hb := iteP_f hraised hb
          bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
          bindv hb as ps2 with hl
          obtain ⟨-, rfl, -⟩ := ok_next hb
          obtain ⟨h2a, h2b⟩ := Prod.mk.inj (prim_loop62_held hl)
          obtain ⟨h2b, h2c⟩ := Prod.mk.inj h2b
          obtain ⟨h3a, h3b⟩ := pair_barrier_next_bar hp
          have h3c := pair_barrier_next hp
          obtain ⟨nd, rfl⟩ := prim_branch_decide_shape hpd
          exact ⟨h2c.trans h3b, Or.inr ⟨by rw [h2a]; exact h3c, by rw [h2b]; exact h3a⟩⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl, -⟩ := h
        exact ⟨rfl, Or.inl rfl⟩
      · exact absurd h bad_ne
    · exfalso
      bindv h as b2 with hb2
      bad_if b2 as hb2f in h
      bindv h as ⟨s0, ar2⟩ with hq
      bad_if ar2.overflow as hov in h
      kindv h as s0, s3 with es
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
      · bindv h as handler with hh
        bindv h as bt with hbt
        bad_if bt as hbtf in h
        bindv h as o with ho
        rcases o with _ | key
        · exact absurd h bad_ne
        bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
        bad_if ar3.overflow as hov3 in h
        rcases paired with _ | r
        · exact absurd h bad_ne
        change Std.bind _ _ = _ at h
        rw [BeamcProofs.Ssa.bind_eq_ok] at h
        obtain ⟨⟨ps2, work2, b4⟩, hb4, hb⟩ := h
        clear h
        dsimp +zetaDelta only at hb
        cases b4
        · bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in hb
          bindv hb as b3 with hb3
          cases b3
          · exact absurd (iteB_f rfl hb) bad_ne
          replace hb := iteB_t rfl hb
          bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hex
          by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
          · replace hb := iteP_t hraised hb
            bindv hb as ps3c with hcl
            exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
          replace hb := iteP_f hraised hb
          bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
          bindv hb as ps2' with hl
          have hv : ex = BeamcCore.CertCheck.opt_verify.VALID := by
            have := beq_iff_eq.mp (by simpa [bne] using hvalid); exact this
          have hn := (exc_decide_facts hex).2.1 hv rfl
          simp only [BeamcCore.CertCheck.certcheck_mach.path_check.takes_without_edge, hn] at hbt
          simp at hbt; simp [hbt] at hbtf
        · bindv hb as i2 with hi2
          bad_if (alloc.vec.Vec.len r != i2) as hlr in hb
          bindv hb as s5 with hs5
          bindv hb as b5 with hb5
          cases b5
          · exact absurd (iteB_f rfl hb) bad_ne
          replace hb := iteB_t rfl hb
          bindv hb as i3 with hi3
          bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hpd
          by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
          · replace hb := iteP_t hraised hb
            bindv hb as ps3c with hcl
            exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
          replace hb := iteP_f hraised hb
          bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
          bindv hb as ps2' with hl
          have hv : ex = BeamcCore.CertCheck.opt_verify.VALID := by
            have := beq_iff_eq.mp (by simpa [bne] using hvalid); exact this
          exact absurd hv (prim_branch_decide_taken_ne_valid hpd)
      · bindv h as handler with hh
        bindv h as bt with hbt
        bad_if bt as hbtf in h
        bindv h as o with ho
        rcases o with _ | key
        · exact absurd h bad_ne
        bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
        bad_if ar3.overflow as hov3 in h
        rcases paired with _ | r
        · exact absurd h bad_ne
        change Std.bind _ _ = _ at h
        rw [BeamcProofs.Ssa.bind_eq_ok] at h
        obtain ⟨⟨ps2, work2, b4⟩, hb4, hb⟩ := h
        clear h
        dsimp +zetaDelta only at hb
        cases b4
        · bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in hb
          bindv hb as b3 with hb3
          cases b3
          · exact absurd (iteB_f rfl hb) bad_ne
          replace hb := iteB_t rfl hb
          bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hex
          by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
          · replace hb := iteP_t hraised hb
            bindv hb as ps3c with hcl
            exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
          replace hb := iteP_f hraised hb
          bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
          bindv hb as ps2' with hl
          have hv : ex = BeamcCore.CertCheck.opt_verify.VALID := by
            have := beq_iff_eq.mp (by simpa [bne] using hvalid); exact this
          have hn := (exc_decide_facts hex).2.1 hv rfl
          simp only [BeamcCore.CertCheck.certcheck_mach.path_check.takes_without_edge, hn] at hbt
          simp at hbt; simp [hbt] at hbtf
        · bindv hb as i2 with hi2
          bad_if (alloc.vec.Vec.len r != i2) as hlr in hb
          bindv hb as s5 with hs5
          bindv hb as b5 with hb5
          cases b5
          · exact absurd (iteB_f rfl hb) bad_ne
          replace hb := iteB_t rfl hb
          bindv hb as i3 with hi3
          bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hpd
          by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
          · replace hb := iteP_t hraised hb
            bindv hb as ps3c with hcl
            exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
          replace hb := iteP_f hraised hb
          bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
          bindv hb as ps2' with hl
          have hv : ex = BeamcCore.CertCheck.opt_verify.VALID := by
            have := beq_iff_eq.mp (by simpa [bne] using hvalid); exact this
          exact absurd hv (prim_branch_decide_taken_ne_valid hpd)
      · exact absurd h bad_ne
      · exact absurd h bad_ne
  all_goals exact Or.inl ⟨_, args, ar1, Or.inl h⟩

/-- **A `Next` row keeps the pair counter or consumes one pair.** -/
theorem src_row_pair {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w')) :
    Cursors ps ps' := by
  rcases src_row_tail h with ⟨_, _, _, h | ⟨_, _, _, _, hins, h⟩⟩ | ⟨-, hc⟩
  · exact srcTail_pair h
  · exact srcTailSend_pair h
  · exact hc

/-- **The taken failure row leaves the block.** -/
theorem src_row_taken_ne_next {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64} :
    BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w ≠ ok (.Next, ar', ps', w') := by
  intro h
  rcases src_row_tail h with ⟨_, _, _, h | ⟨_, _, _, _, hins, h⟩⟩ | ⟨ht, -⟩
  · exact srcTail_taken_ne_next h
  · exact srcTailSend_taken_ne_next hins h
  · cases ht

end BeamcProofs.SsaSym.Ext
