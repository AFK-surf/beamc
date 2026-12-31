import BeamcProofs.CertCheck.HeapRegFrom
import BeamcProofs.CertCheck.WalkPrefix
import BeamcProofs.CertCheck.CutEndLabel
import BeamcProofs.CertCheck.FinishBarrier

/-!
# The epoch along the target walk (EVENT-STEP; LV)

`iter_epoch`: an iteration of the tgt walk keeps the epoch, except the one that stops at a `Gc` event (a
collection, or `B_BIFCMP`'s boundary), which opens the next epoch (`EpStep`); `finishBarrier_epoch`: an
accepted barrier opens the next one. After `HomesWalk` (#2110), which follows `csr_homes` through the
same moves.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.WalkEpoch

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Region
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Live

theorem step_epoch {a b : Arena × MState} (h : Step a b) : b.2.epoch = a.2.epoch := h.2.2.2.2.1

/-- `reg_set` changes only the register table. -/
theorem regSet_epoch {st st' : MState} {r x : U32} (h : certcheck_mach.reg_set st r x = ok st') :
    st'.epoch = st.epoch := by
  unfold certcheck_mach.reg_set at h
  obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if k = r then _ else _) = _ at h
    split at h
    · obtain ⟨⟨⟨k3, _⟩, back⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rw [← Result.ok_injective h]
    · obtain ⟨w, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rw [← Result.ok_injective h]
  · obtain ⟨w, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [← Result.ok_injective h]

/-- `new_epoch` opens the next one. -/
theorem newEpoch_epoch {st st' : MState} (h : certcheck_mach.new_epoch st = ok st') :
    st'.epoch.val = st.epoch.val + 1 := by
  obtain ⟨i, v, hi, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq h
  have := UScalar.add_equiv st.epoch 1#u32
  rw [hi] at this; simp at this; simpa using this.2.1

/-- Loop 1 of `apply_writes` keeps the epoch. -/
theorem loop1_epoch {st1 st2 : MState} {ws : Slice SegWrite} {vals addrs : alloc.vec.Vec U32}
    {ok1 : Bool} (h : certcheck_mach.apply_writes_loop1 st1 ws vals addrs ok1 0#usize = ok st2) :
    st2.epoch = st1.epoch := by
  unfold certcheck_mach.apply_writes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : MState × Usize => x.1.epoch = st1.epoch)
    (fun st => st.epoch = st1.epoch) ?cont ?done _ _ rfl h
  case done =>
    rintro ⟨st, i⟩ y hinv hb
    unfold certcheck_mach.apply_writes_loop1.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        ok_inj hb
      · ok_inj hb; subst hb; exact hinv
    · ok_inj hb; subst hb; exact hinv
  case cont =>
    rintro ⟨st, i⟩ x' hinv hb
    unfold certcheck_mach.apply_writes_loop1.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨w, -, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨st3, hst3, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
        obtain ⟨i2, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        ok_inj hb
        subst hb
        show st3.epoch = _
        rw [← hinv]
        cases hloc : w.loc with
        | Reg rr =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨x, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          exact regSet_epoch hst3
        | Mem an wd =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          obtain ⟨m, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          ok_inj hst3
          subst hst3
          rfl
        | Flags =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          ok_inj hst3
          subst hst3
          rfl
      · ok_inj hb
    · ok_inj hb

/-- `apply_writes` keeps the epoch. -/
theorem applyWrites_epoch (R : BeamcProofs.SsaSym.W.Reads) {ar ar' : Arena} {st st' : MState}
    {ws : Slice SegWrite} {b : Bool} (h : certcheck_mach.apply_writes ar st ws = ok (b, ar', st')) :
    st'.epoch = st.epoch := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl⟩ := e
  have e1 : st1.epoch = st.epoch :=
    step_epoch (a := (ar, st)) (b := (ar1, st1)) (BeamcProofs.CertCheck.ApplyWrites.loop0_sstep R h0).1
  exact (loop1_epoch h1).trans e1

/-- An accepted collection opens the next epoch. -/
theorem applyGc_epoch (R : BeamcProofs.SsaSym.W.Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF)) :
    stF.epoch.val = st.epoch.val + 1 := by
  obtain ⟨saved, ar1, st1, ar2, st2, sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, hst2, -, ch, -, -, -, -,
    -, -, -, -, -, -, -, hep, hfin⟩ :=
    BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h
  have eh1 : st1.epoch = st.epoch := step_epoch (a := (ar, st)) (b := (ar1, st1)) ch.1
  have e2 : st2.epoch.val = st.epoch.val + 1 := by rw [hst2, ← eh1]; exact hep
  rcases hfin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
  · exact e2
  · have e4 := step_epoch (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
    show st4.epoch.val = _
    rw [show st4.epoch = st2.epoch from e4]; exact e2

/-- `finish_barrier`'s write loop keeps the epoch. -/
theorem finishBarrierLoop2_epoch {ws : alloc.vec.Vec opt_verify.seg.Write}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState} {ok1 : Bool}
    {j : Std.Usize}
    (h : certcheck_mach.finish_barrier_loop2 ar st ws ok1 j = ok (ar', st')) :
    st'.epoch = st.epoch := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.2.1.epoch = st.epoch)
    (fun y => y.2.epoch = st.epoch) ?_ ?_ _ _ rfl h
  · rintro ⟨a, s, k⟩ x' hp step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · peel_bind step as w
        peel_bind step as ⟨a1, v⟩
        change (Std.bind _ _) = _ at step
        peel_bind step as s1 with hm
        peel_bind step as j1
        ok_inj step; subst step
        have g : s1.epoch = s.epoch := by
          split at hm
          · exact regSet_epoch hm
          · ok_inj hm; subst hm
            rfl
          · ok_inj hm; subst hm
            rfl
        exact g.trans hp
      · simp at step
    · simp at step
  · rintro ⟨a, s, k⟩ y hp step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · peel_bind step
        peel_bind step
        change (Std.bind _ _) = _ at step
        peel_bind step
        peel_bind step
        simp at step
      · ok_inj step; subst step; exact hp
    · ok_inj step; subst step; exact hp

/-- A barrier's collection step (`barrier_gc_step`, `gc_boundary` or none) keeps the epoch. -/
theorem barrierGcStep_epoch (R : BeamcProofs.SsaSym.W.Reads) {ar ar1 : Arena} {st st1 : MState}
    {kind : opt_verify.seg.StepKind} {ws : Slice opt_verify.seg.Write} {o}
    (hbg : certcheck_mach.barrier_gc_step ar st kind ws = ok (o, ar1, st1)) :
    st1.epoch = st.epoch := by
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
        rfl
      obtain ⟨sv, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
      rcases BeamcProofs.CertCheck.ApplyGcSpec.gc_boundary_spec
          (lits := ⟨alloc.vec.Vec.new _⟩) R hbg with
        ⟨-, -, rfl⟩ | ⟨-, -, arA, stA, -, v, T, G, Z, Mv, Pa, C, rfl, -, ch, -⟩
      · rfl
      · exact step_epoch (a := (ar, st)) (b := (arA, stA)) ch.1
    · obtain ⟨b1, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
      split at hbg
      · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
        have e := Result.ok_injective hbg
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        rfl
      · have e := Result.ok_injective hbg
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        rfl
  | _ =>
    try dsimp only at hbg
    have e := Result.ok_injective hbg
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    rfl

/-- **An accepted `finish_barrier` opens the next epoch.** -/
theorem finishBarrier_epoch (R : BeamcProofs.SsaSym.W.Reads)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    {st st' : certcheck_mach.MState} {step : Std.U32} {results terms : Slice Std.U32}
    {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur')) :
    st'.epoch.val = st.epoch.val + 1 := by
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
        have g1 := barrierGcStep_epoch R hg
        rcases o with _ | c
        · have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          exact absurd e.1 (by simp)
        · change (Std.bind _ _) = _ at h
          peel_bind h as nc
          peel_bind h as st2a with hnk
          have est2a : st2a.epoch = st1.epoch := by
            split at hnk
            · obtain ⟨T', -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hnk; rfl
            · cases Result.ok_injective hnk; rfl
          peel_bind h as st2 with hne
          peel_bind h as cm
          peel_bind h as v
          peel_bind h as ⟨ar2, st3⟩ with hl
          peel_bind h as v1
          ok_inj h
          obtain ⟨-, -, rfl, -⟩ := h
          rw [finishBarrierLoop2_epoch hl, newEpoch_epoch hne, est2a, g1]
      · ok_inj h; exact absurd h.1 (by simp)
    · ok_inj h; exact absurd h.1 (by simp)
  · ok_inj h; exact absurd h.1 (by simp)

/-- What an iteration does to the epoch: the `Gc` event has the next one open, every other outcome
keeps it. -/
def EpStep (st st' : MState) (ev' : certcheck_mach.Ev) (run' : Bool) : Prop :=
  (st'.epoch = st.epoch ∧ (run' = false → ∀ k, ev' ≠ .Gc k)) ∨
    ((run' = false ∧ ∃ k, ev' = .Gc k) ∧ st'.epoch.val = st.epoch.val + 1)

set_option hygiene false in
macro "ep_nogc" : tactic => `(tactic| (
  intro hf k hk
  first
    | (rw [← eev] at hk; cases hk; done)
    | (rw [← erun] at hf; cases hf; done)))

/-- A `Gc` step of the segment stops at the `Gc` event. -/
theorem iter_gc_ev (s : opt_verify.seg.Segment)
    (choices : Slice U32) {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    {k ro ke rm} (hk : stp.kind = .Gc k ro ke rm) : run' = false ∧ ∃ k, ev' = .Gc k := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est, hk] at h
  dsimp only at h
  obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
  split at h
  · have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact ⟨e.2.2.2.2.symm, _, e.2.2.2.1.symm⟩
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))

set_option maxHeartbeats 3000000 in
/-- **One walk iteration keeps the epoch**, unless it stops at a collection or a `B_BIFCMP` boundary
(the `Gc` event), which opens the next one. -/
theorem iter_epoch (R : BeamcProofs.SsaSym.W.Reads) (s : opt_verify.seg.Segment)
    (choices : Slice U32) {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k) :
    EpStep st st' ev' run' := by
  have viaStep : ∀ {a : Arena} {t : MState}, Step (ar, st) (a, t) → a = ar' → t = st' →
      st'.epoch = st.epoch := by
    intro a t hs ea et
    subst ea et
    exact step_epoch hs
  by_cases hgc : ∃ k ro ke rm, stp.kind = .Gc k ro ke rm
  · obtain ⟨k, ro, ke, rm, hk⟩ := hgc
    exact .inr ⟨iter_gc_ev s choices stp h hstp nobad hk, applyGc_epoch R
      (BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp h hstp nobad hk)⟩
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  have viaWrites : ∀ {ws : Slice SegWrite}, certcheck_mach.apply_writes ar st ws = ok (true, ar', st') →
      st'.epoch = st.epoch := fun hw => applyWrites_epoch R hw
  split at h
  case h_1 hk =>
    -- Float
    split at h
    · split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨e1, e2, -, eev, erun⟩ := e
        exact .inl ⟨viaStep (substS R hs).1.1 e1 e2, by ep_nogc⟩
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, eev, erun⟩ := e
          have s1 := (substS R hs).1
          exact .inl ⟨(applyWrites_epoch R hw).trans (step_epoch s1.1), by ep_nogc⟩
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, eev, erun⟩ := e
        exact .inl ⟨applyWrites_epoch R hw, by ep_nogc⟩
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, eev, erun⟩ := e
      exact .inl ⟨applyWrites_epoch R hw, by ep_nogc⟩
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_3 op imm args hk =>
    -- Barrier
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP`: the writes, then `new_epoch`
      obtain ⟨⟨a, ar0, st0⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨hb, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      -- CMP-OPERANDS: both operands are terms
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · obtain ⟨carry, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st2a, hnk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨T', -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hnk
        obtain ⟨st2, hne, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, eev, erun⟩ := e
        have s0 := (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1
        refine .inr ⟨⟨erun.symm, _, eev.symm⟩, ?_⟩
        have e1 := newEpoch_epoch hne
        have e2 : st1.epoch = st0.epoch := applyWrites_epoch R hw
        have e3 : st0.epoch = st.epoch := step_epoch s0
        show st2.epoch.val = _
        rw [e1]
        show st1.epoch.val + 1 = _
        rw [e2, e3]
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, eev, erun⟩ := e
    exact .inl ⟨viaStep (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1 e1 e2, by ep_nogc⟩
  case h_4 k ro ke rm hk =>
    exact (hgc ⟨k, ro, ke, rm, by first | exact hk | simpa using hk⟩).elim
  case h_5 cond th el hk =>
    -- Branch
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have fin : ar' = ar2 ∧ st' = st2 ∧ ∀ k, ev' ≠ .Gc k := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.1.symm, fun k hk => by rw [← e.2.2.2.1] at hk; cases hk⟩
    obtain ⟨rfl, rfl, nogc⟩ := fin
    obtain ⟨e21, t, z, tm, crb, rfl, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hb
    subst e21
    exact .inl ⟨step_epoch (substS R hs).1.1, fun _ => nogc⟩
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, eev, erun⟩ := e
      exact .inl ⟨applyWrites_epoch R hw, by ep_nogc⟩
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_7 hk =>
    -- End
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, eev, erun⟩ := e
    exact .inl ⟨viaStep (BeamcProofs.CertCheck.Walk.chain_resolveEnd (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1 e1 e2, by ep_nogc⟩

end BeamcProofs.CertCheck.WalkEpoch
