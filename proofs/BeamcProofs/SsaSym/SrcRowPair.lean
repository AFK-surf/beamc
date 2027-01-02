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
  (p.bars, p.lits, p.lit_at, p.lits_ep, p.alive, p.gc_epochs, p.lit_tuples)

/-- What the src walk only reads of the record: the target's log, and what `path` handed over from the target walk's
last state (its epoch, memory, heap words, room and the collections' names). -/
abbrev Held (p : BeamcCore.CertCheck.certcheck_mach.path_check.P) :=
  (Log p, p.epoch, p.mem, p.heap, p.heap0, p.room, p.moved, p.past, p.seed, p.stack_lo, p.stack_hi)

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

/-- A row taken past `takes_without_edge` has an exception edge. -/
theorem edge_of_taken {handler : U32} {bt : Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.takes_without_edge true handler = ok bt) (hf : bt = false) :
    handler ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE := by
  rintro rfl
  subst hf
  simp [BeamcCore.CertCheck.certcheck_mach.path_check.takes_without_edge] at h

/-- `prim_bo_row` never returns `RowOut.Next` when `takes = true`. -/
private theorem prim_bo_row_not_next {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (ssa.ValId × U32)} {res : Slice U32} {handler : U32} {work w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row ar ps px defs res handler true work =
      ok (.Next, ar', ps', w')) : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row at h
  bindv h as i2 with hi2
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  · bindv h as ⟨zero, ar1⟩ with h0
    bindv h as i3 with h3
    bindv h as i4 with h4
    bindv h as ⟨raised, ar2⟩ with hr
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · exact absurd (Result.ok_injective h) (by simp)
    · bindv h as ⟨o, ps1⟩ with ho
      cases o with
      | none => exact absurd (Result.ok_injective h) (by simp)
      | some x =>
        bindv h as b with hb
        split at h
        · bindv h as ⟨j, ar3, w1⟩ with hj
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · exact absurd (Result.ok_injective h) (by simp)
          · split at h
            · simp only [↓reduceIte] at h
              bindv h as s with hs
              bindv h as b1 with hb1
              split at h
              · bindv h as ps2 with hps2
                exact absurd (Result.ok_injective h) (by simp)
              · exact absurd (Result.ok_injective h) (by simp)
            · exact absurd (Result.ok_injective h) (by simp)
        · exact absurd (Result.ok_injective h) (by simp)

/-- `prim_bo_row` returning `RowOut.Next` with `takes = false` keeps `next_pair`, `next_bar`, and `RowHeld`. -/
private theorem prim_bo_row_next_held {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (ssa.ValId × U32)} {res : Slice U32} {handler : U32} {work w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row ar ps px defs res handler false work =
      ok (.Next, ar', ps', w')) :
    ps'.next_pair = ps.next_pair ∧ ps'.next_bar = ps.next_bar ∧ RowHeld ps' = RowHeld ps := by
  have hloop : ∀ (p0 p1 : BeamcCore.CertCheck.certcheck_mach.path_check.P) (d0 : Usize),
      BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row_loop p0 defs res d0 = ok p1 →
      p1.next_pair = p0.next_pair ∧ p1.next_bar = p0.next_bar ∧ RowHeld p1 = RowHeld p0 := by
    intro p0 p1 d0 hl
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize =>
        x.1.next_pair = p0.next_pair ∧ x.1.next_bar = p0.next_bar ∧ RowHeld x.1 = RowHeld p0)
      (fun y : BeamcCore.CertCheck.certcheck_mach.path_check.P =>
        y.next_pair = p0.next_pair ∧ y.next_bar = p0.next_bar ∧ RowHeld y = RowHeld p0)
      ?_ ?_ (p0, d0) p1 ⟨rfl, rfl, rfl⟩ hl
    · rintro ⟨p, d⟩ x' inv step
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row_loop.body at step
      dsimp only at step inv
      split at step
      · bindv step as i1 with h1
        bindv step as i2 with h2
        bindv step as ⟨vi, _⟩ with h3
        bindv step as i3 with h4
        bindv step as ⟨_, back⟩ with h5
        cases ControlFlow.cont.inj (Result.ok_injective step)
        exact inv
      · cases Result.ok_injective step
    · rintro ⟨p, d⟩ y inv step
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row_loop.body at step
      dsimp only at step inv
      split at step
      · bindv step as i1 with h1
        bindv step as i2 with h2
        bindv step as ⟨vi, _⟩ with h3
        bindv step as i3 with h4
        bindv step as ⟨_, back⟩ with h5
        cases Result.ok_injective step
      · cases ControlFlow.done.inj (Result.ok_injective step)
        exact inv
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row at h
  bindv h as i2 with hi2
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  · bindv h as ⟨zero, ar1⟩ with h0
    bindv h as i3 with h3
    bindv h as i4 with h4
    bindv h as ⟨raised, ar2⟩ with hr
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · exact absurd (Result.ok_injective h) (by simp)
    · bindv h as ⟨o, ps1⟩ with hnd
      obtain ⟨n1, hp1⟩ := next_dec_shape hnd
      have e1 : ps1.next_pair = ps.next_pair ∧ ps1.next_bar = ps.next_bar ∧ RowHeld ps1 = RowHeld ps := by
        rw [hp1]; exact ⟨rfl, rfl, rfl⟩
      cases o with
      | none => exact absurd (Result.ok_injective h) (by simp)
      | some x =>
        bindv h as b with hb
        split at h
        · bindv h as ⟨j, ar3, w1⟩ with hj
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · exact absurd (Result.ok_injective h) (by simp)
          · split at h
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              bindv h as ps2 with hlp
              have e := Result.ok_injective h
              simp only [Prod.mk.injEq] at e
              obtain ⟨-, -, rfl, -⟩ := e
              obtain ⟨ha, hb, hc⟩ := hloop ps1 ps2 0#usize hlp
              exact ⟨ha.trans e1.1, hb.trans e1.2.1, hc.trans e1.2.2⟩
            · exact absurd (Result.ok_injective h) (by simp)
        · exact absurd (Result.ok_injective h) (by simp)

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
    bindv h as b3 with hb3
    cases b3
    · replace h := iteB_f rfl h
      bindv h as ⟨vi, i1⟩ with hx
      bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
      bindv h as i2 with hi2
      bindv h as ⟨z, back⟩ with hm
      obtain ⟨-, rfl, -⟩ := ok_next h
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · replace h := iteB_t rfl h
      bindv h as b4 with hft
      cases b4
      · exact absurd (iteB_f rfl h) bad_ne
      replace h := iteB_t rfl h
      bad_if (alloc.vec.Vec.len args != 2#usize) as hlen2 in h
      bindv h as i2 with hi2
      bad_ifp i2 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne2 in h
      bindv h as i3 with hi3
      bad_ifp i3 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne3 in h
      bindv h as ⟨i4, ar3⟩ with hin
      bindv h as ⟨vi, u0⟩ with hx
      bindv h as i5 with hi5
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
    bindv h as bt0 with hbt0
    cases bt0
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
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
    bindv h as b4bo with hb4bo
    cases b4bo
    case true =>
      replace h := iteB_t rfl h
      obtain ⟨h2a, h2b, h2c⟩ := prim_bo_row_next_held h
      obtain ⟨h3a, h3b⟩ := pair_barrier_next_bar hp
      have h3c := pair_barrier_next hp
      exact ⟨h2c.trans h3b, Or.inr ⟨by rw [h2a]; exact h3c, by rw [h2b]; exact h3a⟩⟩
    replace h := iteB_f rfl h
    bindv h as b5bo with hb5bo
    cases b5bo
    case true =>
      replace h := iteB_t rfl h
      have h2 : ps'.next_pair = ps1.next_pair ∧ ps'.next_bar = ps1.next_bar ∧ RowHeld ps1 ps' := by
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row at h
        dsimp only at h
        by_cases hlen : (r.deref.len != 1#usize) = true
        · rw [if_pos hlen] at h; exact absurd (Result.ok_injective h) (by simp)
        · rw [if_neg hlen] at h
          obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨⟨atom_true, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨⟨failed, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar2.overflow = true then _ else _) = _ at h
          split at h
          · exact absurd (Result.ok_injective h) (by simp)
          · obtain ⟨⟨o, ps1d⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            obtain ⟨n1, hp1⟩ := next_dec_shape hnd
            cases o with
            | none => exact absurd (Result.ok_injective h) (by simp)
            | some x =>
              obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              split at h
              · obtain ⟨⟨j, ar3d, w1d⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                change (if ar3d.overflow = true then _ else _) = _ at h
                split at h
                · exact absurd (Result.ok_injective h) (by simp)
                · split at h
                  · simp only [Bool.false_eq_true, ↓reduceIte] at h
                    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
                    rw [← e.2.2.1, hp1]; exact ⟨rfl, rfl, by simp [RowHeld]⟩
                  · exact absurd (Result.ok_injective h) (by simp)
              · exact absurd (Result.ok_injective h) (by simp)
      obtain ⟨h2a, h2b, h2c⟩ := h2
      obtain ⟨h3a, h3b⟩ := pair_barrier_next_bar hp
      have h3c := pair_barrier_next hp
      exact ⟨h2c.trans h3b, Or.inr ⟨by rw [h2a]; exact h3c, by rw [h2b]; exact h3a⟩⟩
    replace h := iteB_f rfl h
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
    bindv h as bt0 with hbt0
    cases bt0
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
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
    bindv h as b4bo with hb4bo
    cases b4bo
    case true =>
      replace h := iteB_t rfl h
      obtain ⟨h2a, h2b, h2c⟩ := prim_bo_row_next_held h
      obtain ⟨h3a, h3b⟩ := pair_barrier_next_bar hp
      have h3c := pair_barrier_next hp
      exact ⟨h2c.trans h3b, Or.inr ⟨by rw [h2a]; exact h3c, by rw [h2b]; exact h3a⟩⟩
    replace h := iteB_f rfl h
    bindv h as b5bo with hb5bo
    cases b5bo
    case true =>
      replace h := iteB_t rfl h
      have h2 : ps'.next_pair = ps1.next_pair ∧ ps'.next_bar = ps1.next_bar ∧ RowHeld ps1 ps' := by
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row at h
        dsimp only at h
        by_cases hlen : (r.deref.len != 1#usize) = true
        · rw [if_pos hlen] at h; exact absurd (Result.ok_injective h) (by simp)
        · rw [if_neg hlen] at h
          obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨⟨atom_true, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨⟨failed, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar2.overflow = true then _ else _) = _ at h
          split at h
          · exact absurd (Result.ok_injective h) (by simp)
          · obtain ⟨⟨o, ps1d⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            obtain ⟨n1, hp1⟩ := next_dec_shape hnd
            cases o with
            | none => exact absurd (Result.ok_injective h) (by simp)
            | some x =>
              obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              split at h
              · obtain ⟨⟨j, ar3d, w1d⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                change (if ar3d.overflow = true then _ else _) = _ at h
                split at h
                · exact absurd (Result.ok_injective h) (by simp)
                · split at h
                  · simp only [Bool.false_eq_true, ↓reduceIte] at h
                    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
                    rw [← e.2.2.1, hp1]; exact ⟨rfl, rfl, by simp [RowHeld]⟩
                  · exact absurd (Result.ok_injective h) (by simp)
              · exact absurd (Result.ok_injective h) (by simp)
      obtain ⟨h2a, h2b, h2c⟩ := h2
      obtain ⟨h3a, h3b⟩ := pair_barrier_next_bar hp
      have h3c := pair_barrier_next hp
      exact ⟨h2c.trans h3b, Or.inr ⟨by rw [h2a]; exact h3c, by rw [h2b]; exact h3a⟩⟩
    replace h := iteB_f rfl h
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
  · bindv h as bt0 with hbt0
    cases bt0
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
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
    bindv h as b4bo with hb4bo
    cases b4bo
    case true => exact absurd (iteB_t rfl h) prim_bo_row_not_next
    replace h := iteB_f rfl h
    bindv h as b5bo with hb5bo
    cases b5bo
    case true =>
      replace h := iteB_t rfl h
      exfalso
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row at h
      dsimp only at h
      by_cases hlen : (r.deref.len != 1#usize) = true
      · rw [if_pos hlen] at h; exact absurd (Result.ok_injective h) (by simp)
      · rw [if_neg hlen] at h
        obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨atom_true, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨failed, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if ar2.overflow = true then _ else _) = _ at h
        split at h
        · exact absurd (Result.ok_injective h) (by simp)
        · obtain ⟨⟨o, ps1d⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases o with
          | none => exact absurd (Result.ok_injective h) (by simp)
          | some x =>
            obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            split at h
            · obtain ⟨⟨j, ar3d, w1d⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              change (if ar3d.overflow = true then _ else _) = _ at h
              split at h
              · exact absurd (Result.ok_injective h) (by simp)
              · split at h
                · simp only [↓reduceIte] at h
                  obtain ⟨ps2d, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                  exact absurd (Result.ok_injective h) (by simp)
                · exact absurd (Result.ok_injective h) (by simp)
            · exact absurd (Result.ok_injective h) (by simp)
    replace h := iteB_f rfl h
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
  · bindv h as bt0 with hbt0
    cases bt0
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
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
    bindv h as b4bo with hb4bo
    cases b4bo
    case true => exact absurd (iteB_t rfl h) prim_bo_row_not_next
    replace h := iteB_f rfl h
    bindv h as b5bo with hb5bo
    cases b5bo
    case true =>
      replace h := iteB_t rfl h
      exfalso
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row at h
      dsimp only at h
      by_cases hlen : (r.deref.len != 1#usize) = true
      · rw [if_pos hlen] at h; exact absurd (Result.ok_injective h) (by simp)
      · rw [if_neg hlen] at h
        obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨atom_true, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨failed, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if ar2.overflow = true then _ else _) = _ at h
        split at h
        · exact absurd (Result.ok_injective h) (by simp)
        · obtain ⟨⟨o, ps1d⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases o with
          | none => exact absurd (Result.ok_injective h) (by simp)
          | some x =>
            obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            split at h
            · obtain ⟨⟨j, ar3d, w1d⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              change (if ar3d.overflow = true then _ else _) = _ at h
              split at h
              · exact absurd (Result.ok_injective h) (by simp)
              · split at h
                · simp only [↓reduceIte] at h
                  obtain ⟨ps2d, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                  exact absurd (Result.ok_injective h) (by simp)
                · exact absurd (Result.ok_injective h) (by simp)
            · exact absurd (Result.ok_injective h) (by simp)
    replace h := iteB_f rfl h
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

/-- **A `Next` row ran the row tail**, from the row's walk state. -/
theorem call_bif_apply_row_cursors {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {dst : BeamcCore.Opt.ssa.ValId} {mod_atom fun_atom : U32}
    {bargs : Slice BeamcCore.Opt.ssa.ValId} {args : Slice U32}
    {ins : ssa.SsaInstr} {takes : Bool} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row
      ar f px ps dst mod_atom fun_atom bargs args ins takes w = ok (.Next, ar', ps', w')) :
    Cursors ps ps' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row at h
  by_cases hnp : ps.next_pair ≥ px.pairs.len
  · rw [if_pos hnp] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hnp] at h
  by_cases hnb : ps.next_bar ≥ ps.bars.len
  · rw [if_pos hnb] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hnb] at h
  bindv h as ⟨ts, ss⟩  with htmp1
  bindv h as b  with htmp2
  bindv h as imm_empty  with htmp3
  bad_if (ts != b.step) as hbf1 in h
  bad_if (ss != ps.step) as hbf2 in h
  bad_if (b.op != BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY) as hbf3 in h
  cases himm : imm_empty
  · exact absurd (iteB_f himm h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t himm h
  bindv h as i3  with htmp4
  bad_if (b.args.len != i3) as hbf4 in h
  bindv h as _  with htmp5
  bindv h as ⟨m_want, ar1⟩  with htmp6
  bindv h as _  with htmp7
  bindv h as ⟨f_want, ar2⟩  with htmp8
  have h : (if ar2.overflow = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE, ar2, ps, w)
    else do
      let m_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 0#usize
      let f_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 1#usize
      if (m_got != m_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else if (f_got != f_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else do
        let (ar3, work1, ok1) ← BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row_loop
          ar2 f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs w b.epoch true 0#usize
        if ok1 = true then do
          let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
          let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
          let i6 ← ps.next_bar + 1#usize
          let i7 ← ps.next_pair + 1#usize
          let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
          if ar4.overflow = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else if (s.defs.len != res.len) = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else do
            let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
            if b2 = true then do
              let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
              let i11 ← lift (UScalar.cast .Usize dst)
              let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
                { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
            else
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
                ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar3, ps, work1)) = _ := h
  bad_if ar2.overflow as hbf5 in h
  bindv h as m_got  with htmp9
  bindv h as f_got  with htmp10
  bad_if (m_got != m_want) as hbf6 in h
  bad_if (f_got != f_want) as hbf7 in h
  bindv h as ⟨ar3, work1, ok1⟩  with htmp11
  have h : (if ok1 = true then do
      let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
      let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
      let i6 ← ps.next_bar + 1#usize
      let i7 ← ps.next_pair + 1#usize
      let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
      if ar4.overflow = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else if (s.defs.len != res.len) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else do
        let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
        if b2 = true then do
          let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
          let i11 ← lift (UScalar.cast .Usize dst)
          let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
            { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
        ar3, ps, work1)) = _ := h
  cases hok1 : ok1
  · exact absurd (iteB_f hok1 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hok1 h
  bindv h as b1  with htmp12
  bindv h as res  with htmp13
  bindv h as i6 with hi6
  bindv h as i7 with hi7
  bindv h as ⟨s, ar4⟩  with htmp14
  have h : (if ar4.overflow = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
        ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else if (s.defs.len != res.len) = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
        ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else do
      let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
      if b2 = true then do
        let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
        let i11 ← lift (UScalar.cast .Usize dst)
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
          { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
      else
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)) = _ := h
  bad_if ar4.overflow as hbf8 in h
  bad_if (s.defs.len != res.len) as hbf9 in h
  bindv h as b2  with htmp15
  cases hb2 : b2
  · exact absurd (iteB_f hb2 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t hb2 h
  bindv h as i10  with htmp16
  bindv h as i11  with htmp17
  bindv h as ⟨_, back⟩  with htmp18
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl, -⟩ := e
  have h6v : i6.val = ps.next_bar.val + 1 := by
    have := UScalar.add_equiv ps.next_bar 1#usize; rw [hi6] at this; simp at this; simpa using this.2.1
  have h7v : i7.val = ps.next_pair.val + 1 := by
    have := UScalar.add_equiv ps.next_pair 1#usize; rw [hi7] at this; simp at this; simpa using this.2.1
  exact ⟨rfl, Or.inr ⟨h7v, h6v⟩⟩

theorem src_row_tail {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {takes : Bool}
    {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k takes w = ok (.Next, ar', ps', w')) :
    (∃ ins args ar1, BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args takes w = ok (.Next, ar', ps', w')) ∨
      (takes = false ∧ ∃ (dst : ssa.ValId) (m_at f_at : U32) (bargs : alloc.vec.Vec ssa.ValId) (exc : Option ssa.BlockId) (args : alloc.vec.Vec U32) (ar1 : ssa_sym.sym.Arena),
        BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row
          ar1 f px ps dst m_at f_at bargs.deref args.deref (.CallBif dst m_at f_at bargs exc) false w = ok (.Next, ar', ps', w')) := by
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
    cases takes
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : ps.next_bar < ps.bars.len
      · rw [if_pos hlt] at h
        bindv h as b2  with htmp19
        by_cases hop : b2.op = BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY
        · rw [if_pos hop] at h
          bindv h as i1  with htmp20
          by_cases he : i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE
          · rw [if_pos he] at h
            exact Or.inr ⟨rfl, _, _, _, _, _, args, ar1, h⟩
          · rw [if_neg he] at h
            bindv h as hk with hhk
            cases hkb : hk
            · exact absurd (iteB_f hkb h) bad_ne
            · exact Or.inl ⟨_, args, ar1, iteB_t hkb h⟩
        · rw [if_neg hop] at h
          bindv h as hk with hhk
          cases hkb : hk
          · exact absurd (iteB_f hkb h) bad_ne
          · exact Or.inl ⟨_, args, ar1, iteB_t hkb h⟩
      · rw [if_neg hlt] at h
        bindv h as hk with hhk
        cases hkb : hk
        · exact absurd (iteB_f hkb h) bad_ne
        · exact Or.inl ⟨_, args, ar1, iteB_t hkb h⟩
    · simp only [↓reduceIte] at h
      bindv h as hk with hhk
      cases hkb : hk
      · exact absurd (iteB_f hkb h) bad_ne
      · exact Or.inl ⟨_, args, ar1, iteB_t hkb h⟩
  all_goals exact Or.inl ⟨_, args, ar1, h⟩

/-- **A `Next` row keeps the pair counter or consumes one pair.** -/
theorem src_row_pair {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w')) :
    Cursors ps ps' := by
  rcases src_row_tail h with ⟨_, _, _, h⟩ | ⟨-, _, _, _, _, _, _, _, h⟩
  · exact srcTail_pair h
  · exact call_bif_apply_row_cursors h

/-- **The taken failure row leaves the block.** -/
theorem src_row_taken_ne_next {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64} :
    BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w ≠ ok (.Next, ar', ps', w') := by
  intro h
  rcases src_row_tail h with ⟨_, _, _, h⟩ | ⟨ht, -⟩
  · exact srcTail_taken_ne_next h
  · cases ht

end BeamcProofs.SsaSym.Ext
