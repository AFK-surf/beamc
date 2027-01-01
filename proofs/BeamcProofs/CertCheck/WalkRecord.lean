import BeamcProofs.CertCheck.WalkEpoch
import BeamcProofs.CertCheck.WalkPrefix
import BeamcProofs.CertCheck.TgtBarrier
import BeamcProofs.RouteB.Checker.EpochFacts

/-!
# What the target walk's record keeps of an epoch (EVENT-STEP; LV)

The src walk reads a path's record at the end of its target walk, the cut walk's invariant knows it at a
sync point. This file relates the two for the epoch a boundary closes: the record's literals of that
epoch are those the walk held at the boundary.

* `MStep`: the target walk as one relation on (state, record), deterministic (`MStep.det`), so what
  follows a reached state is the rest of the accepted walk (`rtg_rest`).
* `EvEp y e`: `y`'s record is in epoch `e` (at a `Gc` event the state is already in the next one).
* `RecOk e ps`: every recorded literal is of an epoch up to `e`, those of `e` are among the literals
  held, and the closed epochs are below `e`. `RecLater`: the record only grows, by entries of the
  current epoch or later. Both along the walk: `run_rec`.
* `litsAt_closed` / `litEp_closed`: after a boundary (`Gc` or `Barrier`) with literals `ps.lits`, the
  final record's literals of the closed epoch are `ps.lits`; `bar_final`: the barrier is the final
  record's entry at its index.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.WalkRecord

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (WalkRun iter_running)
open BeamcProofs.CertCheck.WalkEpoch
open BeamcProofs.RouteB.Checker.Walk (WState Iter)

theorem push_val {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [← Result.ok_injective h]; simp
  · simp at h

/-! ## The walk as one relation -/

/-- A walk state with its record. -/
abbrev RState := WState × certcheck_mach.path_check.P

/-- One step of the target walk: an iteration, or an accepted event that does not end it. -/
inductive MStep (s : opt_verify.seg.Segment) (choices : Slice Std.U32) : RState → RState → Prop
  | iter {y z ps} : Iter s choices y z → MStep s choices (y, ps) (z, ps)
  | event {ar st cur ev ps ar2 st2 ps1 cur2} :
      certcheck_mach.path_check.tgt_event ar s st ps cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2) →
      MStep s choices ((ar, st, cur, ev, false), ps)
        ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps1)

variable {s : opt_verify.seg.Segment} {choices : Slice Std.U32}

theorem rtg_of_walkRun {x0 : WState} {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : WState}
    {ps : certcheck_mach.path_check.P} (h : WalkRun s choices x0 ps0 n y ps) :
    Relation.ReflTransGen (MStep s choices) (x0, ps0) (y, ps) := by
  induction h with
  | refl => exact .refl
  | iter _ hi ih => exact ih.tail (.iter hi)
  | event _ ht ih => exact ih.tail (.event ht)

theorem MStep.det {a b c : RState} (h1 : MStep s choices a b) (h2 : MStep s choices a c) : b = c := by
  cases h1 with
  | iter h =>
    cases h2 with
    | iter h' =>
      have e := Result.ok_injective (h.symm.trans h')
      simp only [ControlFlow.cont.injEq] at e
      rw [e]
    | event _ => have := iter_running h; cases this
  | event h =>
    cases h2 with
    | iter h' => have := iter_running h'; cases this
    | event h' =>
      have e := Result.ok_injective (h.symm.trans h')
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      rfl

/-- The `End` event ends the walk. -/
theorem end_stuck {ar st cur stp e ps} (d : RState) :
    ¬ MStep s choices ((ar, st, cur, .End stp e, false), ps) d := by
  intro h
  cases h with
  | iter h => have := iter_running h; cases this
  | event h =>
    unfold certcheck_mach.path_check.tgt_event at h
    have e := Result.ok_injective h
    simp at e

/-- **The rest of the walk** from a state it reached. -/
theorem rtg_rest {a b c : RState} (h1 : Relation.ReflTransGen (MStep s choices) a b)
    (h2 : Relation.ReflTransGen (MStep s choices) a c) (stuck : ∀ d, ¬ MStep s choices c d) :
    Relation.ReflTransGen (MStep s choices) b c := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact h2
  | head hs _ ih =>
    apply ih
    rcases Relation.ReflTransGen.cases_head h2 with e | ⟨d', h', r'⟩
    · subst e; exact absurd hs (stuck _)
    · rw [MStep.det hs h']; exact r'

/-! ## What an event does to the record -/

/-- The record's literal entries. -/
abbrev LitAt := Std.U32 × Std.U32 × Bool × Std.U32

/-- **An accepted event on the record**: a literal of the state's epoch joins the literals held and the
log; or nothing changes; or an epoch closes with the literals held: at a `Gc` event the epoch before the
state's, at a `Barrier` the state's, which the barrier is logged with; some of the literals held
stay (`filter_lits`). -/
inductive RecStep (st st2 : certcheck_mach.MState) (ps ps1 : certcheck_mach.path_check.P) :
    certcheck_mach.Ev → Prop
  | same {ev} : (∀ k, ev ≠ .Gc k) → (∀ a b c d, ev ≠ .Barrier a b c d) → st2.epoch = st.epoch → ps1 = ps → RecStep st st2 ps ps1 ev
  | lit {ev} (stp l : Std.U32) (p : Bool) : (∀ k, ev ≠ .Gc k) →
      (∀ a b c d, ev ≠ .Barrier a b c d) → st2.epoch = st.epoch →
      ps1.lit_at.val = ps.lit_at.val ++ [(stp, l, p, st.epoch)] →
      ps1.lits.v.val = ps.lits.v.val ++ [(l, p)] → ps1.lits_ep = ps.lits_ep → ps1.bars = ps.bars →
      ps1.alive = ps.alive → RecStep st st2 ps ps1 ev
  | gc {k} (ep : Std.U32) (L : alloc.vec.Vec (Std.U32 × Bool)) (nw : alloc.vec.Vec Std.U32) : ep.val + 1 = st.epoch.val →
      st2.epoch = st.epoch → L.val = ps.lits.v.val → ps1.lits_ep.val = ps.lits_ep.val ++ [(ep, L)] →
      ps1.lit_at = ps.lit_at → ps1.bars = ps.bars → (∀ p ∈ ps1.lits.v.val, p ∈ ps.lits.v.val) →
      ps1.alive.val = ps.alive.val ++ [(st.epoch, nw)] → RecStep st st2 ps ps1 (.Gc k)
  | barrier {step op imm args} (res : alloc.vec.Vec Std.U32) (L : alloc.vec.Vec (Std.U32 × Bool))
      (prev nw : alloc.vec.Vec Std.U32) :
      st2.epoch.val = st.epoch.val + 1 → L.val = ps.lits.v.val →
      ps1.lits_ep.val = ps.lits_ep.val ++ [(st.epoch, L)] → ps1.lit_at = ps.lit_at →
      ps1.bars.val = ps.bars.val ++ [{ step, op, imm, args, results := res, epoch := st.epoch }] →
      (∀ p ∈ ps1.lits.v.val, p ∈ ps.lits.v.val) →
      certcheck_mach.path_check.alive_at ps st.epoch = ok prev →
      ps1.alive.val = ps.alive.val ++ [(st2.epoch, nw)] → RecStep st st2 ps ps1 (.Barrier step op imm args)

/-- `filter_lits` keeps some of the literals. -/
theorem filter_lits_sub {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {lits l : certcheck_word.Lits}
    {ep : Std.U32} {unb : Slice Bool}
    (h : certcheck_mach.path_check.filter_lits ar lits ep unb = ok l) :
    ∀ p ∈ l.v.val, p ∈ lits.v.val := by
  unfold certcheck_mach.path_check.filter_lits at h
  peel_bind h as kept with hk
  have e := Result.ok_injective h
  subst e
  unfold certcheck_mach.path_check.filter_lits_loop at hk
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : alloc.vec.Vec (Std.U32 × Bool) × Std.Usize => ∀ p ∈ x.1.val, p ∈ lits.v.val)
    (fun y => ∀ p ∈ y.val, p ∈ lits.v.val) ?_ ?_ _ _ (by simp) hk
  · rintro ⟨kp, ii⟩ x' hI step
    unfold certcheck_mach.path_check.filter_lits_loop.body at step
    dsimp only at step hI
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · obtain ⟨⟨n, b⟩, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      have hin : ∀ {v}, alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) lits.v ii = ok v →
          v ∈ lits.v.val := by
        intro v hv
        obtain ⟨hlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hv
        rw [hget]
        exact List.getElem_mem hlt
      have hadd : ∀ {k2 : alloc.vec.Vec (Std.U32 × Bool)}, (do
          let v ← alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) lits.v ii
          alloc.vec.Vec.push kp v) = ok k2 → ∀ p ∈ k2.val, p ∈ lits.v.val := by
        intro k2 h2 p hp
        obtain ⟨v, hv, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
        rw [push_val h2] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hI p hp
        · rw [List.mem_singleton] at hp; subst hp; exact hin hv
      have hadd' : ∀ {k2 : alloc.vec.Vec (Std.U32 × Bool)}, alloc.vec.Vec.push kp (n, b) = ok k2 →
          ∀ p ∈ k2.val, p ∈ lits.v.val := by
        intro k2 h2 p hp
        rw [push_val h2] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hI p hp
        · rw [List.mem_singleton] at hp; subst hp; exact hin hx
      show ∀ p ∈ k1.val, p ∈ lits.v.val
      split at hk1
      · first | exact hadd hk1 | exact hadd' hk1
      · obtain ⟨b2, -, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
        split at hk1
        · first | exact hadd hk1 | exact hadd' hk1
        · rw [← Result.ok_injective hk1]; exact hI
    · simp at step
  · rintro ⟨kp, ii⟩ y hI step
    unfold certcheck_mach.path_check.filter_lits_loop.body at step
    dsimp only at step hI
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · obtain ⟨⟨n, b⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      simp at step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact hI

/-- `tgt_event`'s first loop hands back the record's log. -/
theorem loop0_log {ps : certcheck_mach.path_check.P} {step : Std.U32}
    {vals : alloc.vec.Vec Std.U32} {j : Std.Usize} {r}
    (h : certcheck_mach.path_check.tgt_event_loop0 ps step vals j = ok r) :
    r.2.2.1 = ps.lits ∧ r.2.2.2.1 = ps.lit_at ∧ r.2.2.2.2.1 = ps.lits_ep ∧ r.2.2.2.2.2.1 = ps.bars ∧
      r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.alive := by
  unfold certcheck_mach.path_check.tgt_event_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun r => r.2.2.1 = ps.lits ∧ r.2.2.2.1 = ps.lit_at ∧ r.2.2.2.2.1 = ps.lits_ep ∧
      r.2.2.2.2.2.1 = ps.bars ∧ r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.alive)
    (fun _ _ _ _ => trivial) ?_ _ _ trivial h
  rintro ⟨v, k⟩ y - step
  unfold certcheck_mach.path_check.tgt_event_loop0.body at step
  dsimp only at step
  rw [ite_eq_iff] at step
  rcases step with ⟨-, step⟩ | ⟨-, step⟩
  · peel_bind step as ⟨i1, v1⟩
    change (Std.bind _ _) = _ at step
    peel_bind step
    peel_bind step
    simp at step
  · rw [← ControlFlow.done.inj (Result.ok_injective step)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 3000000 in
/-- **An accepted event's record step.** -/
private theorem apply_src_projs_epoch {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P} {at_ : Std.U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar', st', ps')) :
    st'.epoch = st.epoch := by
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨_, _, _⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e
  unfold certcheck_mach.path_check.apply_src_projs_loop at hl
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => y.2.1.epoch = st.epoch) (fun y => y.2.1.epoch = st.epoch) ?_ ?_ _ _ rfl hl
  · rintro ⟨a, s, ws, kl, i⟩ x' hep step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as p
      peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr
      peel_bind step as i1
      ok_inj step; subst step
      split at hbr
      · peel_bind hbr as bk
        peel_bind hbr as ⟨s2, w1⟩ with hw1
        have es2 : s2 = s := by
          split at hw1
          · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
          · peel_bind hw1 as w_p
            split at hw1
            · peel_bind hw1 as w2; exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
        change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, ws1, kl1) at hbr
        split at hbr
        · peel_bind hbr as b; peel_bind hbr as v3; peel_bind hbr as b1
          peel_bind hbr as v4; peel_bind hbr as v5; peel_bind hbr as i1'
          peel_bind hbr as ⟨k, a2⟩; peel_bind hbr as ⟨ad, a3⟩
          peel_bind hbr as ⟨l, a4⟩; peel_bind hbr as v6
          have e3 := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
          show s2.epoch = st.epoch; rw [es2]; exact hep
        · peel_bind hbr as kl2
          have e3 := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
          show s2.epoch = st.epoch; rw [es2]; exact hep
      · have e3 := Result.ok_injective hbr
        simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
        exact hep
    · simp at step
  · rintro ⟨a, s, ws, kl, i⟩ y hep step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as p; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as i1; simp at step
    · ok_inj step; subst step; exact hep

theorem tgt_event_rec (R : BeamcProofs.SsaSym.W.Reads) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) : RecStep st st2 ps ps1 ev := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h as i
    peel_bind h as ss
    peel_bind h as nres
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, isLo, isHi, v11a, vmv, vps, vsd, vals⟩ with h0
    have k := loop0_log h0
    simp only at k
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := k
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as prev with hprev
    have hpv : certcheck_mach.path_check.alive_at ps st.epoch = ok prev := by
      rw [← hprev]; exact (BeamcProofs.RouteB.Cut.Word.alive_at_congr rfl _).symm
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨hb, h⟩ | ⟨-, h⟩
    · subst hb
      have he := finishBarrier_epoch R hf
      peel_bind h as st1' with hrec
      obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.TgtBarrier.record_ctx_slots_eq hrec
      peel_bind h as ⟨ar4, st4, ps4⟩ with hasp
      have hasp_k : st4.epoch = st1.epoch ∧ ps4.lits = ps.lits ∧ ps4.lits_ep = ps.lits_ep ∧
          ps4.gc_epochs = ps.gc_epochs ∧ ps4.alive = ps.alive ∧ ps4.bars = ps.bars := by
        unfold certcheck_mach.path_check.apply_src_projs at hasp
        obtain ⟨⟨a2, s2, v5⟩, hl', hasp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hasp
        have e2 := Result.ok_injective hasp
        simp only [Prod.mk.injEq] at e2; obtain ⟨-, rfl, rfl⟩ := e2
        unfold certcheck_mach.path_check.apply_src_projs_loop at hl'
        have hep : s2.epoch = st1.epoch :=
          BeamcProofs.Opt.Escape.loop_success _
            (fun y => y.2.1.epoch = st1.epoch)
            (fun y => y.2.1.epoch = st1.epoch)
            (by
              rintro ⟨a, s, ws, kl, i⟩ x' h0 step
              unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
              dsimp only at step
              split at step
              · peel_bind step as p; peel_bind step as ⟨a1', s1', ws1, kl1⟩ with hbr; peel_bind step as i1
                ok_inj step; subst step
                split at hbr
                · peel_bind hbr as bk; peel_bind hbr as ⟨s2', w1⟩
                  have es2 : s2' = s := by
                    split at hbr
                    · have e' := Result.ok_injective hbr; simp at e'
                    · peel_bind hbr as w2
                      split at hbr
                      · peel_bind hbr as w3; ok_inj hbr; exact (Prod.mk.inj hbr).1.symm
                      · ok_inj hbr; exact (Prod.mk.inj hbr).1.symm
                  change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1', s1', ws1, kl1) at hbr
                  split at hbr
                  · peel_bind hbr; peel_bind hbr; peel_bind hbr; peel_bind hbr; peel_bind hbr; peel_bind hbr
                    peel_bind hbr; peel_bind hbr; peel_bind hbr; peel_bind hbr
                    have e3 := Result.ok_injective hbr
                    simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
                    simpa [es2] using h0
                  · peel_bind hbr
                    have e3 := Result.ok_injective hbr
                    simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
                    rw [es2]; exact h0
                · have e3 := Result.ok_injective hbr
                  simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
                  exact h0
              · simp at step)
            (by
              rintro ⟨a, s, ws, kl, i⟩ y h0 step
              unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
              dsimp only at step
              split at step
              · peel_bind step as p; peel_bind step as ⟨a1', s1', ws1, kl1⟩; peel_bind step as i1; simp at step
              · ok_inj step; subst step; exact h0)
            _ _ rfl hl'
        exact ⟨hep, rfl, rfl, rfl, rfl, rfl⟩
      rcases hasp_k with ⟨hep4, hlits4, hlitsep4, hgc4, halive4, hbars4⟩
      peel_bind h as L with hL
      peel_bind h as v13 with h13
      peel_bind h
      peel_bind h as b1
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h as l1 with hfl
        peel_bind h as now
        peel_bind h as v12 with h12
        peel_bind h as v16 with h16
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq, true_and] at e
        obtain ⟨-, rfl, rfl, -⟩ := e
        refine .barrier res L prev now (hep4.trans he) (by rw [hlits4] at hL; exact BeamcProofs.CertCheck.ApplyGcSpec.clone_val hL) ?_ ?_ ?_ ?_ hpv ?_
        · rw [hlitsep4] at h13; exact push_val h13
        · exact hgc4
        · rw [hbars4] at h16; exact push_val h16
        · intro x hx; rw [hlits4] at hfl; exact filter_lits_sub hfl x hx
        · rw [halive4, hep4] at h12; exact push_val h12
      · peel_bind h as now
        peel_bind h as now1
        peel_bind h as v11 with h12
        peel_bind h as v16 with h16
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq, true_and] at e
        obtain ⟨-, rfl, rfl, -⟩ := e
        refine .barrier res L prev now1 (hep4.trans he) (by rw [hlits4] at hL; exact BeamcProofs.CertCheck.ApplyGcSpec.clone_val hL) ?_ ?_ ?_ ?_ hpv ?_
        · rw [hlitsep4] at h13; exact push_val h13
        · exact hgc4
        · rw [hbars4] at h16; exact push_val h16
        · intro x hx; rw [hlits4]; exact hx
        · rw [halive4, hep4] at h12; exact push_val h12
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact absurd e.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])
  | Branch step cond taken =>
    simp only at h
    peel_bind h as l with hl
    peel_bind h as v with hv
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    unfold certcheck_word.Lits.push at hl
    peel_bind hl as v1 with h1
    have e1 := Result.ok_injective hl
    subst e1
    exact .lit step cond taken (by simp) (by simp) rfl (push_val hv) (push_val h1) rfl rfl rfl
  | Fails step fails failed =>
    simp only at h
    peel_bind h as l with hl
    peel_bind h as v with hv
    unfold certcheck_word.Lits.push at hl
    peel_bind hl as v1 with h1
    have e1 := Result.ok_injective hl
    subst e1
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact absurd e.1.1 (by simp [certcheck.CC_END, opt_verify.VALID])
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨-, rfl, rfl, -⟩ := e
      exact .lit step fails failed (by simp) (by simp) rfl (push_val hv) (push_val h1) rfl rfl rfl
  | Gc k =>
    try simp only at h
    peel_bind h as ep with hep
    peel_bind h as L with hL
    peel_bind h as v1 with h1
    peel_bind h as l with hfl
    peel_bind h as b
    peel_bind h as v
    peel_bind h as prev
    peel_bind h as now
    peel_bind h as v3 with h3
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    have hs := UScalar.sub_equiv st.epoch 1#u32
    rw [hep] at hs
    simp at hs
    exact .gc ep L _ (by omega) rfl (BeamcProofs.CertCheck.ApplyGcSpec.clone_val hL) (push_val h1) rfl rfl
      (filter_lits_sub hfl) (push_val h3)
  | End _ e =>
    simp only at h
    have e := Result.ok_injective h
    simp at e
  | Bad x =>
    simp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl, rfl, -⟩ := e
    exact .same (by simp) (by simp) rfl rfl

/-- `tgt_event`'s first loop hands back the record's collections. -/
theorem loop0_gcs {ps : certcheck_mach.path_check.P} {step : Std.U32}
    {vals : alloc.vec.Vec Std.U32} {j : Std.Usize} {r}
    (h : certcheck_mach.path_check.tgt_event_loop0 ps step vals j = ok r) :
    r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.gc_epochs := by
  unfold certcheck_mach.path_check.tgt_event_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun r => r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.gc_epochs)
    (fun _ _ _ _ => trivial) ?_ _ _ trivial h
  rintro ⟨v, k⟩ y - step
  unfold certcheck_mach.path_check.tgt_event_loop0.body at step
  dsimp only at step
  rw [ite_eq_iff] at step
  rcases step with ⟨-, step⟩ | ⟨-, step⟩
  · peel_bind step as ⟨i1, v1⟩
    change (Std.bind _ _) = _ at step
    peel_bind step
    peel_bind step
    simp at step
  · rw [← ControlFlow.done.inj (Result.ok_injective step)]

set_option maxHeartbeats 3000000 in
/-- **An accepted event on the record's collections**: none is dropped, the epoch a collection opens (a `Gc` event
that is no comparison's) or a barrier does is appended, and a comparison's adds none. -/
theorem tgt_event_gcs {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    (∀ g ∈ ps.gc_epochs.val, g ∈ ps1.gc_epochs.val) ∧
      (∀ k, ev = .Gc k → certcheck_mach.path_check.bifcmp_step s k = ok false →
        ps1.gc_epochs.val = ps.gc_epochs.val ++ [st2.epoch]) ∧
      (∀ step op imm args, ev = .Barrier step op imm args →
        ps1.gc_epochs.val = ps.gc_epochs.val ++ [st2.epoch]) ∧
      ∀ k, ev = .Gc k → certcheck_mach.path_check.bifcmp_step s k = ok true → ps1.gc_epochs = ps.gc_epochs := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h as i
    peel_bind h as ss
    peel_bind h as nres
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, isLo, isHi, v11a, vmv, vps, vsd, vals⟩ with h0
    have k := loop0_gcs h0
    simp only at k
    subst k
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as prev
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar3, st1, cur1⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h as st1' with hrec
      obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.TgtBarrier.record_ctx_slots_eq hrec
      peel_bind h as ⟨ar4, st4, ps4⟩ with hasp
      have hasp_k : st4.epoch = st1.epoch ∧ ps4.gc_epochs = ps.gc_epochs := by
        unfold certcheck_mach.path_check.apply_src_projs at hasp
        obtain ⟨⟨a2, s2, v5⟩, hl', hasp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hasp
        have e2 := Result.ok_injective hasp
        simp only [Prod.mk.injEq] at e2; obtain ⟨-, rfl, rfl⟩ := e2
        unfold certcheck_mach.path_check.apply_src_projs_loop at hl'
        have hep : s2.epoch = st1.epoch :=
          BeamcProofs.Opt.Escape.loop_success _
            (fun y => y.2.1.epoch = st1.epoch)
            (fun y => y.2.1.epoch = st1.epoch)
            (by
              rintro ⟨a, s, ws, kl, i⟩ x' h0 step
              unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
              dsimp only at step
              split at step
              · peel_bind step as p; peel_bind step as ⟨a1', s1', ws1, kl1⟩ with hbr; peel_bind step as i1
                ok_inj step; subst step
                split at hbr
                · peel_bind hbr as bk; peel_bind hbr as ⟨s2', w1⟩
                  have es2 : s2' = s := by
                    split at hbr
                    · have e' := Result.ok_injective hbr; simp at e'
                    · peel_bind hbr as w2
                      split at hbr
                      · peel_bind hbr as w3; ok_inj hbr; exact (Prod.mk.inj hbr).1.symm
                      · ok_inj hbr; exact (Prod.mk.inj hbr).1.symm
                  change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1', s1', ws1, kl1) at hbr
                  split at hbr
                  · peel_bind hbr; peel_bind hbr; peel_bind hbr; peel_bind hbr; peel_bind hbr; peel_bind hbr
                    peel_bind hbr; peel_bind hbr; peel_bind hbr; peel_bind hbr
                    have e3 := Result.ok_injective hbr
                    simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
                    simpa [es2] using h0
                  · peel_bind hbr
                    have e3 := Result.ok_injective hbr
                    simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
                    rw [es2]; exact h0
                · have e3 := Result.ok_injective hbr
                  simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
                  exact h0
              · simp at step)
            (by
              rintro ⟨a, s, ws, kl, i⟩ y h0 step
              unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
              dsimp only at step
              split at step
              · peel_bind step as p; peel_bind step as ⟨a1', s1', ws1, kl1⟩; peel_bind step as i1; simp at step
              · ok_inj step; subst step; exact h0)
            _ _ rfl hl'
        exact ⟨hep, rfl⟩
      rcases hasp_k with ⟨hep4, hgc4⟩
      peel_bind h as L
      peel_bind h as v13
      peel_bind h as v11 with hg
      peel_bind h as b1
      rw [hgc4, hep4] at hg
      have hv := push_val hg
      have fin : (∀ g ∈ ps.gc_epochs.val, g ∈ v11.val) ∧ st1.epoch ∈ v11.val := by
        rw [hv]
        exact ⟨fun g hm => List.mem_append_left _ hm, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h as l1
        peel_bind h as now
        peel_bind h as v12
        peel_bind h as v16
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq, true_and] at e
        obtain ⟨-, rfl, rfl, -⟩ := e
        exact ⟨fin.1, fun _ he => by (cases he), fun _ _ _ _ _ => hv, fun _ he => by (cases he)⟩
      · peel_bind h as now
        peel_bind h as now1
        peel_bind h as v12
        peel_bind h as v16
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq, true_and] at e
        obtain ⟨-, rfl, rfl, -⟩ := e
        exact ⟨fin.1, fun _ he => by (cases he), fun _ _ _ _ _ => hv, fun _ he => by (cases he)⟩
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact absurd e.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])
  | Branch step cond taken =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    exact ⟨fun g hm => hm, fun _ he => by (cases he), fun _ _ _ _ he => by (cases he),
      fun _ he => by (cases he)⟩
  | Fails step fails failed =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact absurd e.1.1 (by simp [certcheck.CC_END, opt_verify.VALID])
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨-, rfl, rfl, -⟩ := e
      exact ⟨fun g hm => hm, fun _ he => by (cases he), fun _ _ _ _ he => by (cases he),
      fun _ he => by (cases he)⟩
  | Gc k =>
    try simp only at h
    peel_bind h as ep
    peel_bind h as L
    peel_bind h as v1
    peel_bind h as l
    peel_bind h as b with hb
    peel_bind h as v with hv
    peel_bind h as prev
    peel_bind h as now
    peel_bind h as v3
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    have hg : (b = true ∧ v = ps.gc_epochs) ∨ (b = false ∧ v.val = ps.gc_epochs.val ++ [st.epoch]) := by
      cases b with
      | true => exact .inl ⟨rfl, (Result.ok_injective (by simpa using hv)).symm⟩
      | false => exact .inr ⟨rfl, push_val (by simpa using hv)⟩
    refine ⟨fun g hm => ?_, fun _ he hf => ?_, fun _ _ _ _ he => by (cases he), fun _ he ht => ?_⟩
    · show g ∈ v.val
      rcases hg with ⟨-, hg⟩ | ⟨-, hg⟩
      · rw [hg]; exact hm
      · rw [hg]; exact List.mem_append_left _ hm
    · cases he
      rcases hg with ⟨rfl, -⟩ | ⟨-, hg⟩
      · rw [hf] at hb
        exact absurd (Result.ok_injective hb) (by simp)
      · exact hg
    · cases he
      rcases hg with ⟨-, hg⟩ | ⟨rfl, -⟩
      · exact hg
      · rw [ht] at hb
        exact absurd (Result.ok_injective hb) (by simp)
  | End _ e =>
    simp only at h
    have e := Result.ok_injective h
    simp at e
  | Bad x =>
    simp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl, rfl, -⟩ := e
    exact ⟨fun g hm => hm, fun _ he => by (cases he), fun _ _ _ _ he => by (cases he),
      fun _ he => by (cases he)⟩

/-- The record's collections along the walk: none is dropped. -/
theorem run_gcs {a b : RState} (h : Relation.ReflTransGen (MStep s choices) a b) :
    ∀ g ∈ a.2.gc_epochs.val, g ∈ b.2.gc_epochs.val := by
  induction h with
  | refl => exact fun _ hg => hg
  | tail _ hs ih =>
    cases hs with
    | iter _ => exact ih
    | event ht => exact fun g hg => (tgt_event_gcs ht).1 g (ih g hg)

/-- A barrier adds no literal. -/
theorem barrier_lits_sub (R : BeamcProofs.SsaSym.W.Reads) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∀ p ∈ ps1.lits.v.val, p ∈ ps.lits.v.val := by
  cases tgt_event_rec R h with
  | same _ nb _ _ => exact absurd rfl (nb _ _ _ _)
  | lit _ _ _ _ nb _ _ _ _ _ _ => exact absurd rfl (nb _ _ _ _)
  | barrier _ _ _ _ _ _ _ _ _ h _ _ => exact h

/-! ## The record along the walk -/

/-- A state the accepted walk passes: running, or stopped at something other than a failure. -/
def Good (y : WState) : Prop :=
  y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID

/-- **The epoch `y`'s record is in**: the state's; at a `Gc` event, which the state has already passed
and the record has not, the one before. -/
def EvEp (y : WState) (e : Nat) : Prop :=
  ((y.2.2.2.2 = false ∧ ∃ k, y.2.2.2.1 = .Gc k) ∧ y.2.1.epoch.val = e + 1) ∨
    ((y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 ≠ .Gc k) ∧ y.2.1.epoch.val = e)

theorem EvEp.of_run {y : WState} {e : Nat} (h : EvEp y e) (hr : y.2.2.2.2 = true) :
    y.2.1.epoch.val = e := by
  rcases h with ⟨⟨hf, -⟩, -⟩ | ⟨-, h⟩
  · rw [hr] at hf; cases hf
  · exact h

set_option maxHeartbeats 1000000 in
/-- An iteration at a cursor with no step stops at a failure. -/
theorem iter_nostep_bad {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev ev' : certcheck_mach.Ev} {run' : Bool}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (cont (ar', st', cur', ev', run')))
    (hn : s.steps.val[cur.step.val]? = none) : st' = st ∧ ∃ k, ev' = .Bad k := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact ⟨e.2.1.symm, _, e.2.2.2.1.symm⟩
  split at h
  · have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact ⟨e.2.1.symm, _, e.2.2.2.1.symm⟩
  obtain ⟨stp', hidx, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, -⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  rw [hcv] at hlt
  rw [List.getElem?_eq_getElem hlt] at hn
  cases hn

/-- An iteration keeps the record's epoch. -/
theorem iter_evEp (R : BeamcProofs.SsaSym.W.Reads) {y z : WState} {e : Nat} (h : Iter s choices y z)
    (g : Good z) (he : EvEp y e) : EvEp z e := by
  have hr := iter_running h
  have hy := he.of_run hr
  rcases y with ⟨ar, st, cur, ev, run⟩
  rcases z with ⟨ar', st', cur', ev', run'⟩
  simp only at hr hy
  subst hr
  unfold Iter at h
  rcases hs : s.steps.val[cur.step.val]? with _ | stp
  · obtain ⟨rfl, k, rfl⟩ := iter_nostep_bad h hs
    exact .inr ⟨.inr (by simp), hy⟩
  · have nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k := by
      intro hf k hk
      subst hk
      rcases g with g | g
      · simp only at g; rw [g] at hf; cases hf
      · exact BeamcProofs.CertCheck.CutEndLabel.body_bad h hf (g k rfl)
    rcases iter_epoch R s choices stp h hs nobad with ⟨e1, ng⟩ | ⟨g1, e1⟩
    · refine .inr ⟨?_, by simp only [e1]; exact hy⟩
      cases run'
      · exact .inr (ng rfl)
      · exact .inl rfl
    · exact .inl ⟨g1, by simp only [e1]; omega⟩

/-- **The record in epoch `e`**: its literals are of epochs up to `e`, those of `e` are held, and the
closed epochs are below `e`; the alive tables are of epochs up to `e`. -/
def RecOk (e : Nat) (ps : certcheck_mach.path_check.P) : Prop :=
  (∀ x ∈ ps.lit_at.val, x.2.2.2.val ≤ e ∧ (x.2.2.2.val = e → (x.2.1, x.2.2.1) ∈ ps.lits.v.val)) ∧
    (∀ x ∈ ps.lits_ep.val, x.1.val < e) ∧ ∀ x ∈ ps.alive.val, x.1.val ≤ e

/-- **The record later on**: grown by entries of epoch `e` or later; a new alive table is of a later one. -/
def RecLater (e : Nat) (ps ps' : certcheck_mach.path_check.P) : Prop :=
  (∃ A, ps'.lit_at.val = ps.lit_at.val ++ A ∧ ∀ x ∈ A, e ≤ x.2.2.2.val) ∧
    (∃ B, ps'.lits_ep.val = ps.lits_ep.val ++ B ∧ ∀ x ∈ B, e ≤ x.1.val) ∧
    (∃ C, ps'.bars.val = ps.bars.val ++ C) ∧
    ∃ D, ps'.alive.val = ps.alive.val ++ D ∧ ∀ x ∈ D, e < x.1.val

theorem RecLater.refl (e : Nat) (ps : certcheck_mach.path_check.P) : RecLater e ps ps :=
  ⟨⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩, ⟨[], by simp⟩, [], by simp, by simp⟩

theorem RecLater.trans {e e' : Nat} {a b c : certcheck_mach.path_check.P} (le : e ≤ e')
    (h1 : RecLater e a b) (h2 : RecLater e' b c) : RecLater e a c := by
  obtain ⟨⟨A, a1, a2⟩, ⟨B, b1, b2⟩, ⟨C, c1⟩, D, d1, d2⟩ := h1
  obtain ⟨⟨A', a1', a2'⟩, ⟨B', b1', b2'⟩, ⟨C', c1'⟩, D', d1', d2'⟩ := h2
  refine ⟨⟨A ++ A', by rw [a1', a1, List.append_assoc], fun x hx => ?_⟩,
    ⟨B ++ B', by rw [b1', b1, List.append_assoc], fun x hx => ?_⟩,
    ⟨C ++ C', by rw [c1', c1, List.append_assoc]⟩,
    D ++ D', by rw [d1', d1, List.append_assoc], fun x hx => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact a2 x hx
    · exact le.trans (a2' x hx)
  · rcases List.mem_append.mp hx with hx | hx
    · exact b2 x hx
    · exact le.trans (b2' x hx)
  · rcases List.mem_append.mp hx with hx | hx
    · exact d2 x hx
    · exact Nat.lt_of_le_of_lt le (d2' x hx)

/-- One event on the record. -/
theorem event_rec {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {e : Nat}
    (h : RecStep st st2 ps ps1 ev) (he : EvEp (ar, st, cur, ev, false) e) (ok : RecOk e ps) :
    ∃ e', e ≤ e' ∧
      EvEp (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) e' ∧
      RecOk e' ps1 ∧ RecLater e ps ps1 := by
  have cure : (∀ k, ev ≠ .Gc k) → st.epoch.val = e := by
    intro ng
    rcases he with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
    · exact absurd hk (ng k)
    · exact h
  cases h with
  | same ng _ e2 e3 =>
    subst e3
    exact ⟨e, le_rfl, .inr ⟨.inl rfl, by simp only [e2]; exact cure ng⟩, ok, RecLater.refl _ _⟩
  | lit stp l p ng _ e2 h1 h2 h3 h4 h5 =>
    have hc := cure ng
    refine ⟨e, le_rfl, .inr ⟨.inl rfl, by simp only [e2]; exact hc⟩, ⟨fun x hx => ?_, ?_⟩,
      ⟨_, h1, ?_⟩, ⟨[], by simp [h3], by simp⟩, ⟨[], by simp [h4]⟩, [], by simp [h5], by simp⟩
    · rw [h1] at hx
      rw [h2]
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨(ok.1 x hx).1, fun hh => List.mem_append_left _ ((ok.1 x hx).2 hh)⟩
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨hc.le, fun _ => List.mem_append_right _ (by simp)⟩
    · rw [h3, h5]; exact ok.2
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact hc.ge
  | gc ep L nw h0 e2 h1 h2 h3 h4 _ h5 =>
    have hc : st.epoch.val = e + 1 := by
      rcases he with ⟨-, h⟩ | ⟨h | h, -⟩
      · exact h
      · cases h
      · exact absurd rfl (h _)
    have hep : ep.val = e := by omega
    refine ⟨e + 1, by omega, .inr ⟨.inl rfl, by simp only [e2]; exact hc⟩, ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
      ⟨[], by simp [h3], by simp⟩, ⟨_, h2, ?_⟩, ⟨[], by simp [h4]⟩, _, h5, ?_⟩
    · rw [h3] at hx
      have := (ok.1 x hx).1
      exact ⟨by omega, fun hh => by omega⟩
    · rw [h2] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have := ok.2.1 x hx; omega
      · rw [List.mem_singleton] at hx; subst hx; simp only; omega
    · rw [h5] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have := ok.2.2 x hx; omega
      · rw [List.mem_singleton] at hx; subst hx; simp only; omega
    · intro x hx
      rw [List.mem_singleton] at hx; subst hx; simp only; omega
    · intro x hx
      rw [List.mem_singleton] at hx; subst hx; simp only; omega
  | barrier res L prev nw e2 h1 h2 h3 h4 _ _ h5 =>
    have hc := cure (by simp)
    refine ⟨e + 1, by omega, .inr ⟨.inl rfl, by simp only [e2]; omega⟩, ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
      ⟨[], by simp [h3], by simp⟩, ⟨_, h2, ?_⟩, ⟨_, h4⟩, _, h5, ?_⟩
    · rw [h3] at hx
      have := (ok.1 x hx).1
      exact ⟨by omega, fun hh => by omega⟩
    · rw [h2] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have := ok.2.1 x hx; omega
      · rw [List.mem_singleton] at hx; subst hx; simp only; omega
    · rw [h5] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have := ok.2.2 x hx; omega
      · rw [List.mem_singleton] at hx; subst hx; simp only; omega
    · intro x hx
      rw [List.mem_singleton] at hx; subst hx; simp only; omega
    · intro x hx
      rw [List.mem_singleton] at hx; subst hx; simp only; omega

/-- **The record along the walk**, from a state whose record is in epoch `e0`. -/
theorem run_rec (R : BeamcProofs.SsaSym.W.Reads) {a b : RState}
    (h : Relation.ReflTransGen (MStep s choices) a b) (g : Good b.1) {e0 : Nat} (h0 : EvEp a.1 e0)
    (r0 : RecOk e0 a.2) :
    ∃ e, e0 ≤ e ∧ EvEp b.1 e ∧ RecOk e b.2 ∧ RecLater e0 a.2 b.2 := by
  induction h with
  | refl => exact ⟨e0, le_rfl, h0, r0, RecLater.refl _ _⟩
  | tail _ hs ih =>
    cases hs with
    | iter hi =>
      obtain ⟨e, le, he, hr, hl⟩ := ih (.inl (iter_running hi))
      exact ⟨e, le, iter_evEp R hi g he, hr, hl⟩
    | @event ar st cur ev ps ar2 st2 ps1 cur2 ht =>
      have hb : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
        intro k hk
        subst hk
        unfold certcheck_mach.path_check.tgt_event at ht
        have e := Result.ok_injective ht
        simp only [Prod.mk.injEq] at e
        exact e.1.1
      obtain ⟨e, le, he, hr, hl⟩ := ih (.inr hb)
      obtain ⟨e', le', he', hr', hl'⟩ := event_rec (ar2 := ar2) (cur2 := cur2) (tgt_event_rec R ht) he hr
      exact ⟨e', le.trans le', he', hr', hl.trans le hl'⟩

/-! ## Reading the final record -/

/-- The last entry of an epoch, or `d`. -/
def lastOf (ep : Std.U32) (d : alloc.vec.Vec (Std.U32 × Bool))
    (l : List (Std.U32 × alloc.vec.Vec (Std.U32 × Bool))) : alloc.vec.Vec (Std.U32 × Bool) :=
  l.foldl (fun v x => if x.1 = ep then x.2 else v) d

theorem lastOf_none {ep : Std.U32} {d} {l : List (Std.U32 × alloc.vec.Vec (Std.U32 × Bool))}
    (h : ∀ x ∈ l, x.1 ≠ ep) : lastOf ep d l = d := by
  induction l generalizing d with
  | nil => rfl
  | cons x t ih =>
    unfold lastOf
    rw [List.foldl_cons, ite_eq_right (h x (by simp))]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem lastOf_append {ep : Std.U32} {d} {a b : List (Std.U32 × alloc.vec.Vec (Std.U32 × Bool))} :
    lastOf ep d (a ++ b) = lastOf ep (lastOf ep d a) b := by
  unfold lastOf; rw [List.foldl_append]

/-- **`lits_at` reads the epoch's last entry**, or the literals held when it has none. -/
theorem lits_at_val {q : certcheck_mach.path_check.P} {ep : Std.U32} {now : certcheck_word.Lits}
    (h : certcheck_mach.path_check.lits_at q ep = ok now) :
    now.v.val = (lastOf ep q.lits.v q.lits_ep.val).val := by
  unfold certcheck_mach.path_check.lits_at at h
  peel_bind h
  peel_bind h as v with hv
  peel_bind h as v1 with hl
  have e := Result.ok_injective h
  subst e
  have hv' := BeamcProofs.CertCheck.ApplyGcSpec.clone_val hv
  have key : ∀ (l : List (Std.U32 × alloc.vec.Vec (Std.U32 × Bool))) (d d' : alloc.vec.Vec (Std.U32 × Bool)),
      d.val = d'.val → (lastOf ep d l).val = (lastOf ep d' l).val := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons x t ih =>
      intro d d' h
      unfold lastOf
      rw [List.foldl_cons, List.foldl_cons]
      by_cases hx : x.1 = ep
      · rw [ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx]; exact ih d d' h
  rw [← key q.lits_ep.val v q.lits.v hv']
  unfold certcheck_mach.path_check.lits_at_loop at hl
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : alloc.vec.Vec (Std.U32 × Bool) × Std.Usize =>
      x.1.val = (lastOf ep v (q.lits_ep.val.take x.2.val)).val)
    (fun y => y.val = (lastOf ep v q.lits_ep.val).val) ?_ ?_ _ _ (by simp [lastOf]) hl
  · rintro ⟨w, i⟩ x' hI hb
    unfold certcheck_mach.path_check.lits_at_loop.body at hb
    dsimp only at hb hI
    rw [ite_eq_iff] at hb
    rcases hb with ⟨-, hb⟩ | ⟨-, hb⟩
    · peel_bind hb as ⟨i2, v2⟩ with hx
      change (Std.bind _ _) = _ at hb
      peel_bind hb as v3 with h3
      peel_bind hb as i3 with hi
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      have hs := UScalar.add_equiv i 1#usize
      rw [hi] at hs; simp at hs
      have hi' : i3.val = i.val + 1 := hs.2.1
      simp only
      rw [hi', List.take_succ_eq_append_getElem hlt, lastOf_append]
      unfold lastOf
      rw [List.foldl_cons, List.foldl_nil, ← hget]
      simp only
      by_cases hh : i2 = ep
      · rw [ite_eq_left hh] at h3 ⊢
        exact BeamcProofs.CertCheck.ApplyGcSpec.clone_val h3
      · rw [ite_eq_right hh] at h3 ⊢
        rw [← Result.ok_injective h3]
        exact hI
    · simp at hb
  · rintro ⟨w, i⟩ y hI hb
    unfold certcheck_mach.path_check.lits_at_loop.body at hb
    dsimp only at hb hI
    rw [ite_eq_iff] at hb
    rcases hb with ⟨-, hb⟩ | ⟨hge, hb⟩
    · peel_bind hb as ⟨i2, v2⟩
      change (Std.bind _ _) = _ at hb
      peel_bind hb
      peel_bind hb
      simp at hb
    · have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      rw [hI, List.take_of_length_le]
      have hge' : ¬ (i.val < q.lits_ep.val.length) := hge
      omega

/-- **The final literals of a closed epoch** are those held when it closed. -/
theorem litsAt_closed {e : Nat} {ps ps1 q : certcheck_mach.path_check.P} {ep : Std.U32}
    {L : alloc.vec.Vec (Std.U32 × Bool)} (hep : ep.val = e) (hL : L.val = ps.lits.v.val)
    (hc : ps1.lits_ep.val = ps.lits_ep.val ++ [(ep, L)]) (later : RecLater (e + 1) ps1 q)
    {now : certcheck_word.Lits} (h : certcheck_mach.path_check.lits_at q ep = ok now) :
    now.v.val = ps.lits.v.val := by
  obtain ⟨-, ⟨B, hB, lB⟩, -, -⟩ := later
  rw [lits_at_val h, hB, hc, lastOf_append, lastOf_none, lastOf_append]
  · unfold lastOf
    rw [List.foldl_cons, List.foldl_nil, ite_eq_left rfl, hL]
  · intro x hx hh
    have := lB x hx
    rw [hh] at this
    omega

/-- **The final log's literals of a closed epoch** are among those held when it closed. -/
theorem litEp_closed {e : Nat} {ps ps1 q : certcheck_mach.path_check.P} {ep : Std.U32} (hep : ep.val = e)
    (r : RecOk e ps) (hc : ps1.lit_at = ps.lit_at) (later : RecLater (e + 1) ps1 q)
    {step lit : Std.U32} {pol : Bool}
    (hm : (step, lit, pol, ep) ∈ q.lit_at.val) :
    (lit, pol) ∈ ps.lits.v.val := by
  obtain ⟨⟨A, hA, lA⟩, -, -, -⟩ := later
  rw [hA, hc] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact (r.1 _ hm).2 hep
  · have := lA _ hm
    simp only at this
    omega

/-- **The last epoch's literals** are those held. -/
theorem litsAt_open {e : Nat} {ps : certcheck_mach.path_check.P} {ep : Std.U32} (hep : ep.val = e)
    (r : RecOk e ps) {now : certcheck_word.Lits}
    (h : certcheck_mach.path_check.lits_at ps ep = ok now) : now.v.val = ps.lits.v.val := by
  rw [lits_at_val h, lastOf_none]
  intro x hx hh
  have := r.2.1 x hx
  rw [hh] at this
  omega

/-- The last alive table of an epoch, or `d`. -/
def lastAl (ep : Std.U32) (d : alloc.vec.Vec Std.U32)
    (l : List (Std.U32 × alloc.vec.Vec Std.U32)) : alloc.vec.Vec Std.U32 :=
  l.foldl (fun v x => if x.1 = ep then x.2 else v) d

theorem lastAl_none {ep : Std.U32} {d} {l : List (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : ∀ x ∈ l, x.1 ≠ ep) : lastAl ep d l = d := by
  induction l generalizing d with
  | nil => rfl
  | cons x t ih =>
    unfold lastAl
    rw [List.foldl_cons, ite_eq_right (h x (by simp))]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem lastAl_append {ep : Std.U32} {d} {a b : List (Std.U32 × alloc.vec.Vec Std.U32)} :
    lastAl ep d (a ++ b) = lastAl ep (lastAl ep d a) b := by
  unfold lastAl; rw [List.foldl_append]

/-- **`alive_at` reads the epoch's last table.** -/
theorem alive_at_val {q : certcheck_mach.path_check.P} {ep : Std.U32} {alv : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.alive_at q ep = ok alv) :
    alv = lastAl ep (alloc.vec.Vec.new Std.U32) q.alive.val := by
  unfold certcheck_mach.path_check.alive_at certcheck_mach.path_check.alive_at_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : alloc.vec.Vec Std.U32 × Std.Usize =>
      x.1 = lastAl ep (alloc.vec.Vec.new Std.U32) (q.alive.val.take x.2.val))
    (fun y => y = lastAl ep (alloc.vec.Vec.new Std.U32) q.alive.val) ?_ ?_ _ _ (by simp [lastAl]) h
  · rintro ⟨w, i⟩ x' hI hb
    unfold certcheck_mach.path_check.alive_at_loop.body at hb
    dsimp only at hb hI
    rw [ite_eq_iff] at hb
    rcases hb with ⟨-, hb⟩ | ⟨-, hb⟩
    · peel_bind hb as ⟨i2, v2⟩ with hx
      change (Std.bind _ _) = _ at hb
      peel_bind hb as v3 with h3
      peel_bind hb as i3 with hi
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      have hs := UScalar.add_equiv i 1#usize
      rw [hi] at hs; simp at hs
      have hi' : i3.val = i.val + 1 := hs.2.1
      simp only
      rw [hi', List.take_succ_eq_append_getElem hlt, lastAl_append]
      unfold lastAl
      rw [List.foldl_cons, List.foldl_nil, ← hget]
      simp only
      by_cases hh : i2 = ep
      · rw [ite_eq_left hh] at h3 ⊢
        rw [BeamcProofs.SsaSym.Ext.clone_u32] at h3
        exact (Result.ok_injective h3).symm
      · rw [ite_eq_right hh] at h3 ⊢
        rw [← Result.ok_injective h3]
        exact hI
    · simp at hb
  · rintro ⟨w, i⟩ y hI hb
    unfold certcheck_mach.path_check.alive_at_loop.body at hb
    dsimp only at hb hI
    rw [ite_eq_iff] at hb
    rcases hb with ⟨-, hb⟩ | ⟨hge, hb⟩
    · peel_bind hb as ⟨i2, v2⟩
      change (Std.bind _ _) = _ at hb
      peel_bind hb
      peel_bind hb
      simp at hb
    · have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      rw [hI, List.take_of_length_le]
      have hge' : ¬ (i.val < q.alive.val.length) := hge
      omega

/-- **The final alive table of a closed epoch** is the one it had when it closed. -/
theorem aliveAt_closed {e : Nat} {ps ps1 q : certcheck_mach.path_check.P} {ep nep : Std.U32}
    {nw prev alv : alloc.vec.Vec Std.U32} (hep : ep.val = e) (hn : nep.val = e + 1)
    (hc : ps1.alive.val = ps.alive.val ++ [(nep, nw)]) (later : RecLater (e + 1) ps1 q)
    (h0 : certcheck_mach.path_check.alive_at ps ep = ok prev)
    (h : certcheck_mach.path_check.alive_at q ep = ok alv) : alv = prev := by
  obtain ⟨-, -, -, D, hD, lD⟩ := later
  rw [alive_at_val h, alive_at_val h0, hD, hc, lastAl_append, lastAl_none, lastAl_append, lastAl_none]
  · intro x hx hh
    rw [List.mem_singleton] at hx
    subst hx
    simp only at hh
    rw [hh] at hn
    omega
  · intro x hx hh
    have := lD x hx
    rw [hh] at this
    omega

/-- **The barrier at the final record**: its index is the number of barriers passed before it. -/
theorem bar_final {e : Nat} {ps ps1 q : certcheck_mach.path_check.P} {bar : certcheck_mach.path_check.Bar}
    (hc : ps1.bars.val = ps.bars.val ++ [bar]) (later : RecLater e ps1 q) :
    q.bars.val[ps.bars.val.length]? = some bar := by
  obtain ⟨-, -, ⟨C, hC⟩, -⟩ := later
  rw [hC, hc, List.append_assoc, List.getElem?_append_right le_rfl]
  simp

end BeamcProofs.CertCheck.WalkRecord

/-- `CohAtP` at fewer literals. -/
theorem BeamcProofs.CertCheck.Walk.CohAtP.lits_sub {P : BeamcProofs.SsaSym.W.WEnv → Prop}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : BeamcProofs.SsaSym.W.Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits lits' : BeamcCore.CertCheck.certcheck_word.Lits}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.MState}
    (c : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn pin lits a)
    (sub : ∀ p ∈ lits'.v.val, p ∈ lits.v.val) :
    BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn pin lits' a :=
  let ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  ⟨ba, bm, rb, fun p h => lb p (sub p h), E, ρ, φ, hc, opq, cv, fun p h => lt p (sub p h),
    fun p h => ll p (sub p h), vw, ci, ecm, ema, evn, pn, hp⟩
