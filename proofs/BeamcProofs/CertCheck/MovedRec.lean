import BeamcProofs.CertCheck.SyncRecord
import BeamcProofs.CertCheck.TagsWalk

/-!
# The record of closed epochs along the target walk (MOVED-OK; G7)

`MState.moved` and `MState.past` are written only by a collection (`Collected`: a `Gc` step, or a barrier that
collects), which adds the closed epoch's snapshot and names of the epoch it opens. So the record only grows, by entries
of the current epoch or later (`Later`), and speaks of no later epoch (`UpTo`). What the src walk is handed is the record
at the walk's end (`srcStart_rec`), hence, of the epochs up to a state's, the state's own.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.MovedRec

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Coh (Step step_trans)
open BeamcProofs.CertCheck.SubstState (Below sstep_same)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds wArena)
open BeamcProofs.CertCheck.Rebuild (step_of_grows reg_get_holds)
open BeamcProofs.CertCheck.LiveWalk (Cov below_next)
open BeamcProofs.CertCheck.Walk (Grow)
open BeamcProofs.CertCheck.ApplyGcSpec (ClosedAt NameOf Recorded apply_gc_spec gc_boundary_spec)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.TagsWalk (RecEq)
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.WalkEpoch (iter_epoch applyGc_epoch)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W (Reads)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev MState := certcheck_mach.MState

/-! ## One move -/

/-- **What a collection from `(ar, st)` adds to the record**: the snapshot of its base `(ar1, st1)`, which only read
nodes into `st`, and names of root registers' words there. `b` is an arena the base's grew into. -/
def Collected (ar : Arena) (st : MState) (b : Arena) (st' : MState) : Prop :=
  ∃ (ar1 : Arena) (st1 : MState) (regs : List (U32 × U32)) (roots : Slice opt_verify.seg.Loc),
    Step (ar, st) (ar1, st1) ∧
    (ar1.nodes.val <+: b.nodes.val ∧ (ar1.overflow = true → b.overflow = true)) ∧
    ((ar.overflow = false → Below (ar, st)) → ar1.overflow = false → Below (ar1, st1)) ∧
    Recorded st1 regs roots st'.moved st'.past (fun m => m.1.val = st1.epoch.val + 1)

/-- The arena grows on and the record stays. -/
theorem Collected.next {ar b c : Arena} {st st' st2 : MState} (h : Collected ar st b st')
    (g : b.nodes.val <+: c.nodes.val ∧ (b.overflow = true → c.overflow = true)) (k : RecEq st' st2) :
    Collected ar st c st2 := by
  obtain ⟨ar1, st1, regs, roots, hs, g1, bl, r⟩ := h
  exact ⟨ar1, st1, regs, roots, hs, ⟨g1.1.trans g.1, fun e => g.2 (g1.2 e)⟩, bl, by rw [k.1, k.2]; exact r⟩

/-- The arena had grown before. -/
theorem Collected.back {ar0 ar b : Arena} {st st' : MState}
    (g : ar0.nodes.val <+: ar.nodes.val ∧ (ar0.overflow = true → ar.overflow = true)) (h : Collected ar st b st') :
    Collected ar0 st b st' := by
  obtain ⟨ar1, st1, regs, roots, hs, g1, bl, r⟩ := h
  have s0 : Step (ar0, st) (ar, st) := step_of_grows g
  exact ⟨ar1, st1, regs, roots, step_trans _ _ _ s0 hs, g1, fun ba => bl (below_next ba (sstep_same s0 rfl)), r⟩

theorem cov_true {ar : Arena} {st : MState} : Cov (fun _ => True) ar st :=
  fun _ _ _ _ _ _ _ _ _ _ => trivial

/-- **An accepted collection step.** -/
theorem applyGc_collected (R : Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF)) : Collected ar st arF stF := by
  obtain ⟨saved, ar1, st1, ar2, st2, sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, ⟨-, cov⟩, -, hst2, ⟨-, recd⟩, ch, -, -, -,
    fg, -, -, -, -, -, -, -, -, hfin⟩ := apply_gc_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h
  have c2 : Collected ar st ar2 st2 := by
    subst hst2
    exact ⟨ar1, st1, v.val, roots, ch.1, ⟨fg.1, fg.2.1⟩, fun ba => (cov _ ba cov_true).1,
      ⟨recd.1, recd.2.imp fun _ ⟨h1, h2⟩ => ⟨h1, fun m hm => (h2 m hm).imp_right fun hs => hs.1⟩⟩⟩
  rcases hfin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
  · exact c2
  · have s4 := (reg_get_holds hg).1
    exact c2.next s4.1 (BeamcProofs.CertCheck.TagsWalk.step_facts s4).2

/-- A barrier's collection step. -/
theorem barrierGcStep_rec (R : Reads) {ar ar1 : Arena} {st st1 : MState}
    {kind : opt_verify.seg.StepKind} {ws : Slice opt_verify.seg.Write} {o}
    (hbg : certcheck_mach.barrier_gc_step ar st kind ws = ok (o, ar1, st1)) :
    RecEq st st1 ∨ Collected ar st ar1 st1 := by
  unfold certcheck_mach.barrier_gc_step at hbg
  cases kind with
  | Barrier op imm args roots =>
    try dsimp only at hbg
    obtain ⟨b, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
    split at hbg
    · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
      split at hbg
      swap
      · have e := Result.ok_injective hbg
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact .inl ⟨rfl, rfl⟩
      obtain ⟨sv, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
      rcases gc_boundary_spec (lits := ⟨alloc.vec.Vec.new _⟩) R hbg with
        ⟨-, -, rfl⟩ | ⟨cy, okb, arA, stA, -, v, T, G, Z, Mv, Pa, C, rfl, ⟨-, recd⟩, ch, -, -, -, fg, -, -, -, -, -, -, cov⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨arA, stA, v.val, _, ch.1, ⟨fg.1, fg.2.1⟩, fun ba => (cov _ ba cov_true).1,
          ⟨recd.1, recd.2.imp fun _ ⟨h1, h2⟩ => ⟨h1, fun m hm => (h2 m hm).imp_right fun hs => hs.2.1⟩⟩⟩
    · obtain ⟨b1, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
      split at hbg
      · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
        have e := Result.ok_injective hbg
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact .inl ⟨rfl, rfl⟩
      · have e := Result.ok_injective hbg
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact .inl ⟨rfl, rfl⟩
  | _ =>
    try dsimp only at hbg
    have e := Result.ok_injective hbg
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    exact .inl ⟨rfl, rfl⟩

/-- **`finish_barrier`.** -/
theorem finishBarrier_rec (R : Reads) {ar ar' : Arena} {s : opt_verify.seg.Segment} {st st' : MState} {step : Std.U32}
    {results terms : Slice Std.U32} {cur cur' : certcheck_mach.Cursor} {b : Bool}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (b, ar', st', cur')) :
    RecEq st st' ∨ Collected ar st ar' st' := by
  unfold certcheck_mach.finish_barrier at h
  peel_bind h as i
  peel_bind h as stp
  peel_bind h as bw
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · peel_bind h as ⟨ws, k, ok1⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h as ⟨o, ar1, st1⟩ with hg
        have g1 := barrierGcStep_rec R hg
        rcases o with _ | c
        · have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl, -⟩ := e
          exact g1
        · change (Std.bind _ _) = _ at h
          peel_bind h as st2 with hne
          peel_bind h as cm
          peel_bind h as v
          peel_bind h as ⟨ar2, st3⟩ with hl
          peel_bind h as v1
          ok_inj h
          obtain ⟨-, rfl, rfl, -⟩ := h
          have e2 := BeamcProofs.CertCheck.TagsWalk.newEpoch_facts hne
          have e3 := BeamcProofs.CertCheck.TagsWalk.finishBarrierLoop2_facts hl
          have k : RecEq st1 st3 := ⟨e3.2.1.trans e2.2.1, e3.2.2.trans e2.2.2⟩
          rcases g1 with e1 | c1
          · exact .inl ⟨k.1.trans e1.1, k.2.trans e1.2⟩
          · exact .inr (c1.next (finishBarrier_loop2_grow hl) k)
      · ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .inl ⟨rfl, rfl⟩
    · ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .inl ⟨rfl, rfl⟩
  · ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .inl ⟨rfl, rfl⟩

/-- **An accepted event**: only a barrier may add to the record. -/
theorem event_rec' (R : Reads) {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev = ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    RecEq st st2 ∨ (Collected ar st ar2 st2 ∧ ∃ a b c d, ev = .Barrier a b c d) := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h as i
    peel_bind h as ss
    peel_bind h as nres
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, isLo, isHi, v11a, vmv, vps, vsd, vals⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩ with hl
    change (Std.bind _ _) = _ at h
    peel_bind h as prev
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨hb, h⟩ | ⟨-, h⟩
    · peel_bind h as L
      peel_bind h as v13
      peel_bind h
      peel_bind h as b1
      obtain ⟨ear, est⟩ : ar3 = ar2 ∧ st1 = st2 := by
        change (ite _ _ _) = _ at h
        rw [ite_eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · peel_bind h as l1'
          peel_bind h as now
          peel_bind h as v12
          peel_bind h as v16
          have e := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2)
          exact ⟨e.1, (Prod.mk.inj e.2).1⟩
        · peel_bind h as now
          peel_bind h as now1
          peel_bind h as v11
          peel_bind h as v16
          have e := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2)
          exact ⟨e.1, (Prod.mk.inj e.2).1⟩
      rw [← ear, ← est]
      exact (finishBarrier_rec R hf).imp id fun c =>
        ⟨c.back (tgt_event_loop1_grow (st := st) hl), _, _, _, _, rfl⟩
    · ok_inj h
      exact absurd h.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])
  | Branch step cond taken =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .inl ⟨rfl, rfl⟩
  | Fails step fails failed =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      (ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .inl ⟨rfl, rfl⟩)
  | Gc _ =>
    try simp only at h
    peel_bind h as ep
    peel_bind h as L
    peel_bind h as v1
    peel_bind h as l
    peel_bind h as b
    peel_bind h as v
    peel_bind h as prev
    peel_bind h as now
    peel_bind h as v3
    ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .inl ⟨rfl, rfl⟩
  | End _ e => simp only at h; ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .inl ⟨rfl, rfl⟩
  | Bad x => simp only at h; ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; exact .inl ⟨rfl, rfl⟩

/-! ## Along the walk -/

/-- The record speaks of no epoch later than the state's, and closed ones are over. -/
def UpTo (st : MState) : Prop :=
  (∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) ∧ ∀ p ∈ st.past.val, p.epoch.val < st.epoch.val

/-- **The record later on**: grown by names of later epochs and snapshots of this epoch or later ones. -/
def Later (st st' : MState) : Prop :=
  st.epoch.val ≤ st'.epoch.val ∧
  (∃ nm, st'.moved.val = st.moved.val ++ nm ∧ ∀ m ∈ nm, st.epoch.val < m.1.val) ∧
  ∃ np, st'.past.val = st.past.val ++ np ∧ ∀ p ∈ np, st.epoch.val ≤ p.epoch.val

theorem Later.refl (st : MState) : Later st st := ⟨le_rfl, ⟨[], by simp, by simp⟩, [], by simp, by simp⟩

theorem Later.trans {a b c : MState} (h1 : Later a b) (h2 : Later b c) : Later a c := by
  obtain ⟨l1, ⟨m1, e1, f1⟩, p1, g1, k1⟩ := h1
  obtain ⟨l2, ⟨m2, e2, f2⟩, p2, g2, k2⟩ := h2
  refine ⟨l1.trans l2, ⟨m1 ++ m2, by rw [e2, e1, List.append_assoc], fun m hm => ?_⟩,
    p1 ++ p2, by rw [g2, g1, List.append_assoc], fun p hp => ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact f1 m hm
    · exact lt_of_le_of_lt l1 (f2 m hm)
  · rcases List.mem_append.mp hp with hp | hp
    · exact k1 p hp
    · exact l1.trans (k2 p hp)

/-- A move that keeps the record. -/
theorem later_of_eq {a b : MState} (k : RecEq a b) (le : a.epoch.val ≤ b.epoch.val) :
    Later a b ∧ (UpTo a → UpTo b) :=
  ⟨⟨le, ⟨[], by simp [k.1], by simp⟩, [], by simp [k.2], by simp⟩,
    fun h => ⟨fun m hm => (h.1 m (by rw [← k.1]; exact hm)).trans le,
      fun p hp => lt_of_lt_of_le (h.2 p (by rw [← k.2]; exact hp)) le⟩⟩

/-- A collection, which opens the next epoch. -/
theorem later_of_collected {ar b : Arena} {st st' : MState} (h : Collected ar st b st')
    (e : st'.epoch.val = st.epoch.val + 1) : Later st st' ∧ (UpTo st → UpTo st') := by
  obtain ⟨ar1, st1, regs, roots, hs, -, -, ⟨c, hc, ep⟩, nw, em, hn⟩ := h
  have k := (BeamcProofs.CertCheck.TagsWalk.step_facts hs).2
  have e1 : st1.epoch = st.epoch := hs.2.2.2.2.1
  simp only at k
  rw [k.2] at ep
  rw [k.1] at em
  have ce : c.epoch.val = st.epoch.val := by rw [hc.1, e1]
  have ne : ∀ m ∈ nw, m.1.val = st.epoch.val + 1 := fun m hm => by
    rcases hn m hm with h1 | h2
    · rw [h1.1, e1]
    · rw [h2, e1]
  refine ⟨⟨by omega, ⟨nw, em, fun m hm => by rw [ne m hm]; omega⟩, [c], ep, fun p hp => ?_⟩, fun h =>
    ⟨fun m hm => ?_, fun p hp => ?_⟩⟩
  · rw [List.mem_singleton] at hp; subst hp; omega
  · rw [em] at hm
    rcases List.mem_append.mp hm with hm | hm
    · have := h.1 m hm; omega
    · have := ne m hm; omega
  · rw [ep] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have := h.2 p hp; omega
    · rw [List.mem_singleton] at hp; subst hp; omega

variable {s : opt_verify.seg.Segment} {choices : Slice Std.U32}

/-- **An iteration**: only one that opens an epoch may add to the record. -/
theorem iter_rec (R : Reads) {y z : WState} (h : Iter s choices y z) (g : Good z) :
    RecEq y.2.1 z.2.1 ∧ y.2.1.epoch.val ≤ z.2.1.epoch.val ∨
      Collected y.1 y.2.1 z.1 z.2.1 ∧ z.2.1.epoch.val = y.2.1.epoch.val + 1 := by
  have hr := iter_running h
  rcases y with ⟨ar, st, cur, ev, run⟩
  rcases z with ⟨ar', st', cur', ev', run'⟩
  simp only at hr
  subst hr
  unfold Iter at h
  rcases hs : s.steps.val[cur.step.val]? with _ | stp
  · obtain ⟨rfl, -⟩ := iter_nostep_bad h hs
    exact .inl ⟨⟨rfl, rfl⟩, le_rfl⟩
  · have nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k := by
      intro hf k hk
      subst hk
      rcases g with g | g
      · simp only at g; rw [g] at hf; cases hf
      · exact BeamcProofs.CertCheck.CutEndLabel.body_bad h hf (g k rfl)
    have le : st.epoch.val ≤ st'.epoch.val := by
      rcases iter_epoch R s choices stp h hs nobad with ⟨e1, -⟩ | ⟨-, e1⟩
      · rw [e1]
      · have e2 : st'.epoch.val = st.epoch.val + 1 := e1
        omega
    rcases BeamcProofs.CertCheck.TagsWalk.iter_facts R s choices stp h hs nobad with
      ⟨-, k | ⟨_, _, _, _, -, hg⟩⟩ | ⟨k, -⟩
    · exact .inl ⟨k, le⟩
    · exact .inr ⟨applyGc_collected R hg, applyGc_epoch R hg⟩
    · exact .inl ⟨k, le⟩

theorem step_later (R : Reads) {f : BeamcCore.Opt.ssa.SsaFunction}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)} {smf_allow : Slice Bool} {a b : RState}
    (h : MStep s choices f bar_cont smf_allow a b) (g : Good b.1) :
    Later a.1.2.1 b.1.2.1 ∧ (UpTo a.1.2.1 → UpTo b.1.2.1) := by
  cases h with
  | iter hi =>
    rcases iter_rec R hi g with ⟨k, le⟩ | ⟨c, e⟩
    · exact later_of_eq k le
    · exact later_of_collected c e
  | @event ar st cur ev ps ar2 st2 st3 ps1 cur2 ht hp =>
    have hof := (BeamcProofs.CertCheck.SrcMustFacts.postEv_pbf hp).frame
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hof
    rw [hof]
    have rs := tgt_event_rec R ht
    have le : st.epoch.val ≤ st2.epoch.val := by
      cases rs with
      | same _ _ e _ => rw [e]
      | lit _ _ _ _ _ e => rw [e]
      | gc _ _ _ _ e => rw [e]
      | barrier _ _ _ _ e => omega
    rcases event_rec' R ht with k | ⟨c, _, _, _, _, rfl⟩
    · exact later_of_eq k le
    · cases rs with
      | same _ nb _ _ => exact absurd rfl (nb _ _ _ _)
      | lit _ _ _ _ nb => exact absurd rfl (nb _ _ _ _)
      | barrier _ _ _ _ e => exact later_of_collected c e

/-- An accepted event is not a failure. -/
theorem good_event {ar ar2 : Arena} {st st2 : MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (ht : certcheck_mach.path_check.tgt_event ar s st ps cur ev = ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    Good (ar, st, cur, ev, false) := by
  refine .inr fun k hk => ?_
  simp only at hk
  subst hk
  unfold certcheck_mach.path_check.tgt_event at ht
  have e := Result.ok_injective ht
  simp only [Prod.mk.injEq] at e
  exact e.1.1

/-- **The record along the walk.** -/
theorem run_later (R : Reads) {f : BeamcCore.Opt.ssa.SsaFunction}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)} {smf_allow : Slice Bool} {a b : RState}
    (h : Relation.ReflTransGen (MStep s choices f bar_cont smf_allow) a b) (g : Good b.1) :
    Later a.1.2.1 b.1.2.1 ∧ (UpTo a.1.2.1 → UpTo b.1.2.1) := by
  induction h with
  | refl => exact ⟨.refl _, id⟩
  | tail _ hs ih =>
    have gb := step_later R hs g
    have ga := ih (by
      cases hs with
      | iter hi => exact .inl (iter_running hi)
      | event ht _ => exact good_event ht)
    exact ⟨ga.1.trans gb.1, fun h => gb.2 (ga.2 h)⟩

/-- The arena along the walk. -/
theorem run_grow (R : Reads) (gcG : GcGrows) {f : BeamcCore.Opt.ssa.SsaFunction}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)} {smf_allow : Slice Bool} {a b : RState}
    (h : Relation.ReflTransGen (MStep s choices f bar_cont smf_allow) a b)
    (g : Good b.1) : Grow (a.1.1, a.1.2.1) (b.1.1, b.1.2.1) := by
  have key : ∃ m, WalkRun s choices f bar_cont smf_allow a.1 a.2 m b.1 b.2 := by
    clear g
    induction h with
    | refl => exact ⟨0, .refl⟩
    | tail _ hs ih =>
      cases hs with
      | iter hi =>
        obtain ⟨m, hm⟩ := ih
        exact ⟨m + 1, .iter hm hi⟩
      | event ht hp =>
        obtain ⟨m, hm⟩ := ih
        exact ⟨m, .event hm ht hp⟩
  obtain ⟨m, hm⟩ := key
  exact walkRun_grow R gcG (barGrows gcG) hm g

/-! ## What the src walk is handed -/

variable {World : Type}

/-- **The src walk's record** of the epochs up to that of a state `z` the target walk reaches is `z`'s: it is the record
of the walk's last state `stE`. The arena at `z` is part of the src walk's first. -/
theorem srcStart_rec (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64}
    {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true) {arS0 : Arena}
    {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {z : RState}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)} {smf_allow : Slice Bool}
    (hz : Relation.ReflTransGen (MStep X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) X.f bar_cont smf_allow) (y, psT) z) (gz : Good z.1)
    (hbc_eq : ∃ bv : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize),
      certcheck_mach.path_check.barrier_conts X.f X.cert.cut.paths.val[pi.val]
        X.cert.paths.val[pi.val] = ok bv ∧ bar_cont = alloc.vec.Vec.deref bv)
    (hsa_eq : ∃ sa : alloc.vec.Vec Bool, ∃ w1 ar3 st env rd lits,
      StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st env rd lits ∧
      certcheck_mach.path_check.smf_allow_vals X.f X.cert.cut.paths.val[pi.val]
        (alloc.vec.Vec.deref rd) = ok sa ∧
      smf_allow = alloc.vec.Vec.deref sa) :
    UpTo y.2.1 ∧ UpTo z.1.2.1 ∧ (∃ stE : MState, Later z.1.2.1 stE ∧ psS0.moved = stE.moved ∧ psS0.past = stE.past ∧
      psS0.epoch = stE.epoch) ∧ z.1.1.nodes.val <+: arS0.nodes.val ∧ (z.1.1.overflow = true → arS0.overflow = true) := by
  unfold TgtAt at ht
  obtain ⟨hpc1, hpx, hsg1, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, al, bar_cont0, smf_allow0, hsr, hal, hpr, htr, hsm, hbf, hbc, hsmf, hw⟩ := ht
  obtain ⟨bv, hbv, rfl⟩ := hbc_eq
  rw [hbc] at hbv; obtain rfl := Result.ok_injective hbv
  obtain ⟨sa, w1_s, ar3_s, st_s, env_s, rd_s, lits_s, hsr_s, hsa, rfl⟩ := hsa_eq
  obtain ⟨-, -, -, -, rfl, -⟩ := startRun_det hsr_s hsr
  rw [hsmf] at hsa; obtain rfl := Result.ok_injective hsa
  obtain ⟨hpc', hpx', hsg', w1', ar3', st', stM', env', rd', lits', ar4', br', bf', tr', ar5, st3, ps, cur,
    tend, mem, ar6, st4, heap, st5, heap0, st0, st6, room, al', bar_cont', smf_allow', hsr', hal', hpr', htr', hsm', hbc', hsmf', hbf', hloop, hmem, hh1,
    hst0, hh2, hrm, rfl, rfl⟩ := hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := startRun_det hsr' hsr
  obtain rfl := AliveRun.det hal hal'
  rw [hpr] at hpr'
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htr] at htr'; obtain rfl := Result.ok_injective htr'
  rw [hsm] at hsm'; obtain rfl := Result.ok_injective hsm'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [hbc] at hbc'; obtain rfl := Result.ok_injective hbc'
  rw [hsmf] at hsmf'; obtain rfl := Result.ok_injective hsmf'
  obtain ⟨n, stp, e, -, hw2⟩ := path_loop1_walk hloop
  have r1 := rtg_of_walkRun hw
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  have up0 : UpTo stM := by
    obtain ⟨-, h1, h2⟩ := BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
    rw [hmf]
    exact ⟨by rw [h1]; simp, by rw [h2]; simp⟩
  have upy := (run_later R r1 (.inl hy)).2 up0
  have rest := rtg_rest (r1.trans hz) (rtg_of_walkRun hw2) end_stuck
  have gE : Good (ar5, st3, cur, certcheck_mach.Ev.End stp e, false) := .inr fun k hk => by cases hk
  have lat := (run_later R rest gE).1
  have gr := run_grow R gcG rest gE
  have g6 : ar5.nodes.val <+: arS0.nodes.val ∧ (ar5.overflow = true → arS0.overflow = true) := by
    split at hh1
    · have e := Result.ok_injective hh1
      simp only [Prod.mk.injEq] at e
      rw [← e.1]
      exact ⟨List.prefix_refl _, id⟩
    · obtain ⟨⟨i8, ar8, s8⟩, hg, hh1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hh1
      have e := Result.ok_injective hh1
      simp only [Prod.mk.injEq] at e
      rw [← e.1]
      exact (reg_get_holds hg).1.1
  exact ⟨upy, (run_later R hz gz).2 upy, ⟨st3, lat, rfl, rfl, rfl⟩, gr.1.trans g6.1, fun e => g6.2 (gr.2 e)⟩

/-- From an accepted target walk at `i` stopping at an event `hte`, `postEv` holds for the walk's `bar_cont`. -/
theorem postEv_of_tgt_event {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64}
    {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {arS0 : Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hsg : ci.val < X.segs.val.length)
    {ar ar2 : Arena} {st st2 : MState} {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    {ps' : certcheck_mach.path_check.P}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    ∃ (bv : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)) (sa : alloc.vec.Vec Bool) (st3 : MState),
      certcheck_mach.path_check.barrier_conts X.f X.cert.cut.paths.val[pi.val]
        X.cert.paths.val[pi.val] = ok bv ∧
      (∃ w1 ar3 st0 env rd lits,
        StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st0 env rd lits ∧
        certcheck_mach.path_check.smf_allow_vals X.f X.cert.cut.paths.val[pi.val]
          (alloc.vec.Vec.deref rd) = ok sa) ∧
      BeamcProofs.CertCheck.SrcMustFacts.postEv X.f (alloc.vec.Vec.deref bv) (alloc.vec.Vec.deref sa) ar2 st st2 ev st3 ∧
      (∀ (d : certcheck_mach.MState),
        BeamcProofs.CertCheck.SrcMustFacts.postEv X.f (alloc.vec.Vec.deref bv) (alloc.vec.Vec.deref sa) ar2 st st2 ev d → d = st3) := by
  unfold TgtAt at ht
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, bv, sa, hsr, hal, hpr, htr, hsm, hbf, hbc, hsa, hw⟩ := ht
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bv', sa', hsr', hal', hpr', htr', hsm', hbc', hsa', hbf', hloop, -, -, -, -, -, -, -⟩ := hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := startRun_det hsr' hsr
  obtain rfl := AliveRun.det hal hal'
  rw [hpr] at hpr'; simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htr] at htr'; obtain rfl := Result.ok_injective htr'
  rw [hsm] at hsm'; obtain rfl := Result.ok_injective hsm'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [hbc] at hbc'; obtain rfl := Result.ok_injective hbc'
  rw [hsa] at hsa'; obtain rfl := Result.ok_injective hsa'
  obtain ⟨_, _, _, -, hw2⟩ := path_loop1_walk hloop
  have r1 := (rtg_of_walkRun hw).tail (.iter hi)
  have rest := rtg_rest r1 (rtg_of_walkRun hw2) end_stuck
  rcases Relation.ReflTransGen.cases_head rest with heq | ⟨d, hd, -⟩
  · have hev : ∀ stp e, ev = .End stp e → False := by
      rintro stp e rfl
      unfold certcheck_mach.path_check.tgt_event at hte
      have := Result.ok_injective hte
      simp at this
    have hval := congrArg (fun x => x.1.2.2.2.1) heq
    dsimp only at hval
    cases ev <;> simp at hval
    exact (hev _ _ rfl).elim
  · cases hd with
    | iter hi' => cases BeamcProofs.RouteB.Checker.Walk.iter_running hi'
    | event hte' hp =>
      have e := Result.ok_injective (hte.symm.trans hte')
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨bv, sa, _, hbc, ⟨_, _, _, _, _, _, hsr, hsa⟩, hp, fun d hd => BeamcProofs.CertCheck.SrcMustFacts.postEv_det hd hp⟩

end BeamcProofs.CertCheck.MovedRec
