import BeamcProofs.CertCheck.HeapRegFrom
import BeamcProofs.CertCheck.WalkPrefix
import BeamcProofs.CertCheck.SlotAddrNoVal
import BeamcProofs.CertCheck.CutEndLabel
import BeamcProofs.CertCheck.FinishBarrier

/-!
# The CSR homes and the stack window along the target walk (`CSR-HOME-STABLE` / `SLOT-ADDR-NOVAL` wiring, LV)

`csr_homes` is set once, at the path start (`csr_home_nodes`), and every later move of the target
walk keeps it: a `Step` (`Step.homes`), `apply_writes` (only registers, memory and flags), a
collection (`gcState` keeps it, `ApplyGcSpec`), `new_epoch`, `finish_barrier` and `tgt_event`.

* `walkRun_fixed`: a `WalkRun` keeps `csr_homes`, `stack_lo` and `stack_hi` (`fixedPart`) from its start to every
  state it passes (`walkRun_homes`, `walkRun_window`);
* `homesInv_run`: with `walkRun_grow`, P3's `HomesSp.HomesInv` at the run's start holds at every
  state the run passes (running, or a stop the path accepts);
* `homesStable_run` / `addrNoVal_run`: at such a state without overflow, `GcPremPin`'s
  `HomesStable` (CSR-HOME-STABLE) and, at a collection the state starts, `gcMach_of_site`'s
  `addrNoVal` (SLOT-ADDR-NOVAL, `SlotAddrNoVal.addrNoVal_of_out`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.HomesWalk

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Region
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.YoungBelowHeap0 (newEpoch_shape)

/-- What the walk never changes in the state after a path's start: the CSR home slots and the stack window. -/
abbrev fixedPart (st : MState) : alloc.vec.Vec (U32 × U32) × Std.I64 × Std.I64 :=
  (st.csr_homes, st.stack_lo, st.stack_hi)

theorem step_fixed {a b : Arena × MState} (h : Step a b) : fixedPart b.2 = fixedPart a.2 :=
  have rs := h.2.2.2.2.2
  Prod.ext rs.2.2.2.2.2.2.2.2.2.2.1 (Prod.ext rs.1 rs.2.1)

/-- `reg_set` changes only the register table. -/
theorem regSet_fixed {st st' : MState} {r x : U32} (h : certcheck_mach.reg_set st r x = ok st') :
    fixedPart st' = fixedPart st := by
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

/-- A move keeps the CSR home slots. -/
theorem step_homes {a b : Arena × MState} (h : Step a b) : b.2.csr_homes = a.2.csr_homes :=
  congrArg Prod.fst (step_fixed h)

/-- `reg_set` keeps the CSR home slots. -/
theorem regSet_homes {st st' : MState} {r x : U32} (h : certcheck_mach.reg_set st r x = ok st') :
    st'.csr_homes = st.csr_homes := congrArg Prod.fst (regSet_fixed h)

/-- `new_epoch` keeps the fixed part. -/
theorem newEpoch_fixed {st st' : MState} (h : certcheck_mach.new_epoch st = ok st') :
    fixedPart st' = fixedPart st := by
  unfold certcheck_mach.new_epoch at h
  peel_bind h
  peel_bind h
  ok_inj h
  rw [← h]

/-- Loop 1 of `apply_writes` keeps the fixed part. -/
theorem loop1_fixed {st1 st2 : MState} {ws : Slice SegWrite} {vals addrs : alloc.vec.Vec U32}
    {ok1 : Bool} (h : certcheck_mach.apply_writes_loop1 st1 ws vals addrs ok1 0#usize = ok st2) :
    fixedPart st2 = fixedPart st1 := by
  unfold certcheck_mach.apply_writes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : MState × Usize => fixedPart x.1 = fixedPart st1)
    (fun st => fixedPart st = fixedPart st1) ?cont ?done _ _ rfl h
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
        show fixedPart st3 = _
        rw [← hinv]
        cases hloc : w.loc with
        | Reg rr =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨x, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          exact regSet_fixed hst3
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

/-- `apply_writes` keeps the fixed part. -/
theorem applyWrites_fixed (R : BeamcProofs.SsaSym.W.Reads) {ar ar' : Arena} {st st' : MState}
    {ws : Slice SegWrite} {b : Bool} (h : certcheck_mach.apply_writes ar st ws = ok (b, ar', st')) :
    fixedPart st' = fixedPart st := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl⟩ := e
  have e1 : fixedPart st1 = fixedPart st :=
    step_fixed (a := (ar, st)) (b := (ar1, st1)) (BeamcProofs.CertCheck.ApplyWrites.loop0_sstep R h0).1
  exact (loop1_fixed h1).trans e1

/-- An accepted collection keeps the fixed part (`gcState`). -/
theorem applyGc_fixed (R : BeamcProofs.SsaSym.W.Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF)) :
    fixedPart stF = fixedPart st := by
  obtain ⟨saved, ar1, st1, ar2, st2, sv, carry, v, ep, er, T, G, Z, Mv, Pa, -, -, hst2, -, ch, -, -, -, -,
    -, -, -, -, -, -, -, hfin⟩ :=
    BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h
  have eh1 : fixedPart st1 = fixedPart st := step_fixed (a := (ar, st)) (b := (ar1, st1)) ch.1
  subst hst2
  rcases hfin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
  · exact eh1
  · have e4 := step_fixed (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
    exact e4.trans eh1

/-- `finish_barrier`'s write loop keeps the fixed part. -/
theorem finishBarrierLoop2_fixed {ws : alloc.vec.Vec opt_verify.seg.Write}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState} {ok1 : Bool}
    {j : Std.Usize}
    (h : certcheck_mach.finish_barrier_loop2 ar st ws ok1 j = ok (ar', st')) :
    fixedPart st' = fixedPart st := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => fixedPart x.2.1 = fixedPart st)
    (fun y => fixedPart y.2 = fixedPart st) ?_ ?_ _ _ rfl h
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
        have g : fixedPart s1 = fixedPart s := by
          split at hm
          · exact regSet_fixed hm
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

/-- A barrier's collection step (`barrier_gc_step`, `gc_boundary` or none) keeps the fixed part. -/
theorem barrierGcStep_fixed (R : BeamcProofs.SsaSym.W.Reads) {ar ar1 : Arena} {st st1 : MState}
    {kind : opt_verify.seg.StepKind} {ws : Slice opt_verify.seg.Write} {o}
    (hbg : certcheck_mach.barrier_gc_step ar st kind ws = ok (o, ar1, st1)) :
    fixedPart st1 = fixedPart st := by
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
        ⟨-, -, rfl⟩ | ⟨-, -, arA, stA, -, v, T, G, Z, Mv, Pa, rfl, -, ch, -⟩
      · rfl
      · exact step_fixed (a := (ar, st)) (b := (arA, stA)) ch.1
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

/-- **`finish_barrier` keeps the fixed part.** -/
theorem finishBarrier_fixed (R : BeamcProofs.SsaSym.W.Reads)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    {st st' : certcheck_mach.MState} {step : Std.U32} {results terms : Slice Std.U32}
    {cur cur' : certcheck_mach.Cursor} {b : Bool}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (b, ar', st', cur')) :
    fixedPart st' = fixedPart st := by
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
        have g1 := barrierGcStep_fixed R hg
        rcases o with _ | c
        · have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, -, rfl, -⟩ := e
          exact g1
        · change (Std.bind _ _) = _ at h
          peel_bind h as nc
          peel_bind h as st2a with hnk
          have hst2a : fixedPart st2a = fixedPart st1 := by
            split at hnk
            · obtain ⟨T', -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hnk
              rfl
            · cases Result.ok_injective hnk; rfl
          peel_bind h as st2 with hne
          peel_bind h as cm
          peel_bind h as v
          peel_bind h as ⟨ar2, st3⟩ with hl
          peel_bind h as v1
          ok_inj h
          obtain ⟨-, -, rfl, -⟩ := h
          exact (finishBarrierLoop2_fixed hl).trans ((newEpoch_fixed hne).trans (hst2a.trans g1))
      · ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; rfl
    · ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; rfl
  · ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; rfl

set_option maxHeartbeats 3000000 in
/-- **One walk iteration keeps the fixed part** (a collection by `applyGc_fixed`; `B_BIFCMP`'s writes
and `new_epoch`; every other step along `Step` and `apply_writes`). -/
theorem iter_fixed (R : BeamcProofs.SsaSym.W.Reads) (s : opt_verify.seg.Segment)
    (choices : Slice U32) {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k) :
    fixedPart st' = fixedPart st := by
  have viaStep : ∀ {a : Arena} {t : MState}, Step (ar, st) (a, t) → a = ar' → t = st' →
      fixedPart st' = fixedPart st := by
    intro a t hs ea et
    subst ea et
    exact step_fixed hs
  by_cases hgc : ∃ k ro ke rm, stp.kind = .Gc k ro ke rm
  · obtain ⟨k, ro, ke, rm, hk⟩ := hgc
    exact applyGc_fixed R
      (BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp h hstp nobad hk)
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
      fixedPart st' = fixedPart st := fun hw => applyWrites_fixed R hw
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
        obtain ⟨e1, e2, -, -, -⟩ := e
        exact viaStep (substS R hs).1.1 e1 e2
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, -, -⟩ := e
          have s1 := (substS R hs).1
          exact (applyWrites_fixed R hw).trans (step_fixed s1.1)
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        exact applyWrites_fixed R hw
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      exact applyWrites_fixed R hw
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
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        have s0 := (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1
        exact (newEpoch_fixed hne).trans ((applyWrites_fixed R hw).trans (step_fixed s0))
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
    obtain ⟨e1, e2, -, -, -⟩ := e
    exact viaStep (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1 e1 e2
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
    have fin : ar' = ar2 ∧ st' = st2 := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := fin
    obtain ⟨e21, t, z, tm, rfl, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hb
    subst e21
    exact step_fixed (substS R hs).1.1
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      exact applyWrites_fixed R hw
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
    obtain ⟨e1, e2, -, -, -⟩ := e
    exact viaStep (BeamcProofs.CertCheck.Walk.chain_resolveEnd (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1 e1 e2

/-- **An accepted event keeps the fixed part** (a barrier: `finish_barrier`; every other event keeps
the state). -/
theorem tgt_event_fixed (R : BeamcProofs.SsaSym.W.Reads) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    fixedPart st2 = fixedPart st := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h as i
    peel_bind h as ss
    peel_bind h as nres
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, v11a, vmv, vps, vsd, vals⟩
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
      peel_bind h as b1
      have hfix : fixedPart st2 = fixedPart st1 := by
        change (ite _ _ _) = _ at h
        rw [ite_eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · peel_bind h as l1'
          peel_bind h as v11
          peel_bind h as now
          peel_bind h as v12
          peel_bind h as v16
          peel_bind h as ps1'
          peel_bind h as ⟨ar4, st3, ps2'⟩ with hap
          have e := Result.ok_injective h
          rw [Prod.mk.injEq] at e; obtain ⟨-, e⟩ := e
          rw [Prod.mk.injEq] at e; obtain ⟨-, e⟩ := e
          rw [Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e
          unfold certcheck_mach.path_check.apply_src_projs at hap
          obtain ⟨⟨ar5, st4, v5⟩, hl', hap⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hap
          have e2 := Result.ok_injective hap
          simp only [Prod.mk.injEq] at e2; obtain ⟨-, rfl, -⟩ := e2
          unfold certcheck_mach.path_check.apply_src_projs_loop at hl'
          refine BeamcProofs.Opt.Escape.loop_success _
            (fun y => fixedPart y.2.1 = fixedPart st1) (fun y => fixedPart y.2.1 = fixedPart st1) ?_ ?_ _ _ rfl hl'
          · rintro ⟨a, s, ws, kl, i⟩ x' hfx step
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
                  simpa [fixedPart, es2] using hfx
                · peel_bind hbr as kl2
                  have e3 := Result.ok_injective hbr
                  simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
                  simpa [fixedPart, es2] using hfx
              · have e3 := Result.ok_injective hbr
                simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
                exact hfx
            · simp at step
          · rintro ⟨a, s, ws, kl, i⟩ y hfx step
            unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
            dsimp only at step
            split at step
            · peel_bind step as p; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as i1; simp at step
            · ok_inj step; subst step; exact hfx
        · peel_bind h as now
          peel_bind h as now1
          peel_bind h as v11
          peel_bind h as v16
          peel_bind h as ps1'
          peel_bind h as ⟨ar4, st3, ps2'⟩ with hap
          have e := Result.ok_injective h
          rw [Prod.mk.injEq] at e; obtain ⟨-, e⟩ := e
          rw [Prod.mk.injEq] at e; obtain ⟨-, e⟩ := e
          rw [Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e
          unfold certcheck_mach.path_check.apply_src_projs at hap
          obtain ⟨⟨ar5, st4, v5⟩, hl', hap⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hap
          have e2 := Result.ok_injective hap
          simp only [Prod.mk.injEq] at e2; obtain ⟨-, rfl, -⟩ := e2
          unfold certcheck_mach.path_check.apply_src_projs_loop at hl'
          refine BeamcProofs.Opt.Escape.loop_success _
            (fun y => fixedPart y.2.1 = fixedPart st1) (fun y => fixedPart y.2.1 = fixedPart st1) ?_ ?_ _ _ rfl hl'
          · rintro ⟨a, s, ws, kl, i⟩ x' hfx step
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
                  simpa [fixedPart, es2] using hfx
                · peel_bind hbr as kl2
                  have e3 := Result.ok_injective hbr
                  simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
                  simpa [fixedPart, es2] using hfx
              · have e3 := Result.ok_injective hbr
                simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
                exact hfx
            · simp at step
          · rintro ⟨a, s, ws, kl, i⟩ y hfx step
            unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
            dsimp only at step
            split at step
            · peel_bind step as p; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as i1; simp at step
            · ok_inj step; subst step; exact hfx
      exact hfix.trans (finishBarrier_fixed R hf)
    · ok_inj h
      exact absurd h.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])
  | Branch step cond taken =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; rfl
  | Fails step fails failed =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      (ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; rfl)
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
    ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; rfl
  | End _ e => simp only at h; ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; rfl
  | Bad x => simp only at h; ok_inj h; obtain ⟨-, -, rfl, -⟩ := h; rfl

open BeamcProofs.CertCheck.CutWalk in
/-- **The target walk keeps the fixed part**: from its start to every state of the run that is running
or whose stop the path accepts. -/
theorem walkRun_fixed (R : BeamcProofs.SsaSym.W.Reads) {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} (h : WalkRun s choices x0 ps0 n y ps)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) :
    fixedPart y.2.1 = fixedPart x0.2.1 := by
  induction h with
  | refl => rfl
  | @iter n y z ps hw hi ih =>
    have g0 := ih (.inl (iter_running hi))
    rcases y with ⟨ar, st, cur, ev, run⟩
    rcases z with ⟨ar', st', cur', ev', run'⟩
    have hr : run = true := iter_running hi
    subst hr
    unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
    refine Eq.trans ?_ g0
    rcases hs : s.steps.val[cur.step.val]? with _ | stp
    · obtain ⟨-, rfl⟩ := iter_nostep hi hs
      rfl
    · refine iter_fixed R s choices stp hi hs ?_
      intro hf k hk
      subst hk
      rcases hy with hy | hy
      · simp only at hy; rw [hy] at hf; cases hf
      · exact BeamcProofs.CertCheck.CutEndLabel.body_bad hi hf (hy k rfl)
  | @event n ar st cur ev ps ar2 st2 ps1 cur2 hw ht ih =>
    have hb : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
      intro k hk
      subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      simp only at ht
      ok_inj ht
      first | exact ht.1.1 | exact ht.1
    exact (tgt_event_fixed R ht).trans (ih (.inr hb))

open BeamcProofs.CertCheck.CutWalk in
/-- **The target walk keeps the CSR home slots** (`walkRun_fixed`). -/
theorem walkRun_homes (R : BeamcProofs.SsaSym.W.Reads) {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} (h : WalkRun s choices x0 ps0 n y ps)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) :
    y.2.1.csr_homes = x0.2.1.csr_homes :=
  congrArg Prod.fst (walkRun_fixed R h hy)

open BeamcProofs.CertCheck.CutWalk in
/-- **The target walk keeps the stack window** (`walkRun_fixed`). -/
theorem walkRun_window (R : BeamcProofs.SsaSym.W.Reads) {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} (h : WalkRun s choices x0 ps0 n y ps)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) :
    y.2.1.stack_lo = x0.2.1.stack_lo ∧ y.2.1.stack_hi = x0.2.1.stack_hi :=
  have e := congrArg Prod.snd (walkRun_fixed R h hy)
  ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-! ## `HomesInv` along the run, and the `Gc` premises it gives -/

open BeamcProofs.CertCheck.HomesSp (HomesInv homesInv_gc homesStable_of_inv homesSp_of_inv) in
open BeamcProofs.CertCheck.CutWalk in
/-- **`HomesInv` along the target walk** (CSR-HOME-STABLE's wiring): `HomesInv ar0` at the run's
start holds at every state the run passes (running, or a stop the path accepts): the homes are
kept (`walkRun_homes`) and the arena grows (`walkRun_grow`). -/
theorem homesInv_run (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} (h : WalkRun s choices x0 ps0 n y ps)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID)
    {ar0 : Arena} (h0 : HomesInv ar0 (x0.1, x0.2.1)) : HomesInv ar0 (y.1, y.2.1) := by
  have g := walkRun_grow R gcG (barGrows gcG) h hy
  have e := walkRun_homes R h hy
  refine ⟨fun r x hm => h0.1 r x (by rw [← e]; exact hm), ?_⟩
  exact BeamcProofs.CertCheck.AddReach.grows_trans' h0.2 ⟨g.1, g.2⟩

open BeamcProofs.CertCheck.HomesSp (HomesInv homesStable_of_inv) in
/-- **`GcPremPin`'s `HomesStable`** (its second conjunct, CSR-HOME-STABLE): at a state with `HomesInv`
whose arena did not overflow (`CohAt`'s `noOvf`). -/
theorem gcPremHomes_of_inv {ar : Arena} {st : MState} {ar0 : Arena} (h : HomesInv ar0 (ar, st))
    (no : ar.overflow = false) : BeamcProofs.CertCheck.WalkGcStep.HomesStable ar st :=
  homesStable_of_inv h no

open BeamcProofs.CertCheck.HomesSp (HomesInv homesInv_gc homesStable_of_inv homesSp_of_inv) in
/-- **`gcMach_of_site`'s `homes` and `addrNoVal`** (CSR-HOME-STABLE at the base, SLOT-ADDR-NOVAL) at
a collection's `GcOut` from a state with `HomesInv`, given the collected arena did not overflow
(`ar2`, the premise `gcMach_of_site`'s callers hold; the base `ar1` is a prefix of it). -/
theorem gcBaseHomes_of_inv {R : BeamcProofs.SsaSym.W.Reads} {lits : certcheck_word.Lits} {ar : Arena}
    {st : MState} {roots kept : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    {saved : Slice opt_verify.seg.Loc} {ar1 ar2 arF : Arena} {st1 st2 stF : MState} {ar0 : Arena}
    (h : HomesInv ar0 (ar, st))
    (out : BeamcProofs.CertCheck.ApplyGcSpec.GcOut R lits ar st roots kept room en saved ar1 st1
      ar2 st2 arF stF)
    (no2 : ar2.overflow = false) :
    BeamcProofs.CertCheck.WalkGcStep.HomesStable ar1 st1 ∧
    ∀ e ∈ st2.mem.val, ∀ y w, Reaches (wArena ar1) e.1.val y →
      (wArena ar1)[y]? = some w → isValueNode w = false := by
  obtain ⟨h1, -⟩ := homesInv_gc out h
  have no1 : ar1.overflow = false := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, g12, -⟩ := out
    exact BeamcProofs.CertCheck.WalkGcStep.no_back g12.2.1 no2
  exact ⟨homesStable_of_inv h1 no1,
    BeamcProofs.CertCheck.SlotAddrNoVal.addrNoVal_of_out out (homesSp_of_inv h1 no1)⟩

end BeamcProofs.CertCheck.HomesWalk
