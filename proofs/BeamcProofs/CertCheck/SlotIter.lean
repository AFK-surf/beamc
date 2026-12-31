import BeamcProofs.CertCheck.SlotStep
import BeamcProofs.CertCheck.WalkRecord

/-!
# `SLOT-MONO` on the target walk (P2)

The checker side of the slot rows: no machine, no valuation.

* `iter_slot`: one accepted iteration is a `SlotStep`: the epoch stays and the write list only grows,
  or the epoch goes up. It stops at a `Gc` event only with the epoch raised, and at a `Fails` event
  only at a step with a failure test.
* `event_slot`: so is an accepted event (`tgt_event`): a barrier raises the epoch, any other leaves
  the state as it is.
* `run_succ`, `run_unique`: a running state of the walk after `n + 1` iterations comes from the
  running state after `n` by one iteration and, if that one stopped, its event; there is one running
  state for each `n`.
* **`TgtRun`**, **`slotMono_run`**: along the running states of a path's target walk, `SlotMono`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SlotRun

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (WalkRun iter_running)
open BeamcProofs.CertCheck.WalkEpoch
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.SlotStep
open BeamcProofs.CertCheck.CmpProphecyRun
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W

/-! ## The write list only grows inside an epoch -/

theorem prefix_of_eq {α : Type _} {a b : List α} (h : b = a) : a <+: b := by
  subst h; exact List.prefix_refl _

theorem step_mem {a b : Arena × MState} (h : Step a b) : b.2.mem = a.2.mem := h.2.2.2.1

/-- `reg_set` keeps the write list. -/
theorem regSet_mem {st st' : MState} {r x : U32} (h : certcheck_mach.reg_set st r x = ok st') :
    st'.mem = st.mem := by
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

/-- Loop 1 of `apply_writes` only appends to the write list. -/
theorem loop1_mem {st1 st2 : MState} {ws : Slice SegWrite} {vals addrs : alloc.vec.Vec U32}
    {ok1 : Bool} (h : certcheck_mach.apply_writes_loop1 st1 ws vals addrs ok1 0#usize = ok st2) :
    st1.mem.val <+: st2.mem.val := by
  unfold certcheck_mach.apply_writes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : MState × Usize => st1.mem.val <+: x.1.mem.val)
    (fun st => st1.mem.val <+: st.mem.val) ?cont ?done _ _ (List.prefix_refl _) h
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
        show st1.mem.val <+: st3.mem.val
        refine List.IsPrefix.trans hinv ?_
        show st.mem.val <+: st3.mem.val
        cases hloc : w.loc with
        | Reg rr =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨x, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          exact prefix_of_eq (congrArg (·.val) (regSet_mem hst3))
        | Mem an wd =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          obtain ⟨m, hm, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          ok_inj hst3
          subst hst3
          show st.mem.val <+: m.val
          rw [push_val hm]
          exact List.prefix_append _ _
        | Flags =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          ok_inj hst3
          subst hst3
          exact List.prefix_refl _
      · ok_inj hb
    · ok_inj hb

/-- `apply_writes` only appends to the write list, whatever it answers. -/
theorem applyWrites_mem (R : Reads) {ar ar' : Arena} {st st' : MState}
    {ws : Slice SegWrite} {b : Bool} (h : certcheck_mach.apply_writes ar st ws = ok (b, ar', st')) :
    st.mem.val <+: st'.mem.val := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl⟩ := e
  have e1 : st1.mem = st.mem :=
    step_mem (a := (ar, st)) (b := (ar1, st1)) (BeamcProofs.CertCheck.ApplyWrites.loop0_sstep R h0).1
  exact (prefix_of_eq (congrArg (·.val) e1)).trans (loop1_mem h1)

theorem slotStep_refl (a : MState) : SlotStep a a := .inl ⟨rfl, List.prefix_refl _⟩

theorem slotStep_trans {a b c : MState} (h1 : SlotStep a b) (h2 : SlotStep b c) : SlotStep a c := by
  rcases h1 with ⟨e1, p1⟩ | l1 <;> rcases h2 with ⟨e2, p2⟩ | l2
  · exact .inl ⟨e2.trans e1, p1.trans p2⟩
  · exact .inr (by omega)
  · exact .inr (by omega)
  · exact .inr (by omega)

/-! ## One iteration -/

/-- What an iteration's stop says of its step and of the epoch: a `Fails` event needs a failure test,
a `Gc` event raised the epoch. -/
def StopOk (st st' : MState) (stp : opt_verify.seg.SymStep) (ev' : certcheck_mach.Ev) (run' : Bool) : Prop :=
  (run' = false → ∀ a b c, ev' = .Fails a b c → stp.fails ≠ ssa_sym.sym.NONE) ∧
    (run' = false → ∀ k, ev' = .Gc k → st.epoch.val < st'.epoch.val)

set_option hygiene false in
/-- Closes the leaves where the iteration stopped at a failure code. -/
local macro "bad_leaf " h:ident : tactic => `(tactic| (
  have e := Result.ok_injective $h
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
  exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)))

set_option hygiene false in
/-- No `Fails` event: the leaf's own event is another, or the walk still runs. -/
local macro "no_fails" : tactic => `(tactic| (
  intro hf a b c hk
  first
    | (rw [← eev] at hk; cases hk; done)
    | (rw [← erun] at hf; cases hf; done)))

set_option maxHeartbeats 3000000 in
/-- **One accepted iteration is a `SlotStep`.** -/
theorem iter_slot (R : Reads) (s : opt_verify.seg.Segment)
    (choices : Slice U32) {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k) :
    SlotStep st st' ∧ StopOk st st' stp ev' run' := by
  rcases iter_epoch R s choices stp h hstp nobad with ⟨ep, ng⟩ | ⟨⟨-, k, hk⟩, ep⟩
  swap
  · refine ⟨.inr (by omega), fun _ a b c he => ?_, fun _ _ _ => by omega⟩
    rw [hk] at he; cases he
  suffices M : st.mem.val <+: st'.mem.val ∧
      (run' = false → ∀ a b c, ev' = .Fails a b c → stp.fails ≠ ssa_sym.sym.NONE) from
    ⟨.inl ⟨by rw [ep], M.1⟩, M.2, fun hf k hk => absurd hk (ng hf k)⟩
  have hgc : ¬ ∃ k ro ke rm, stp.kind = .Gc k ro ke rm := by
    rintro ⟨k, ro, ke, rm, hk⟩
    obtain ⟨hf, k', hk'⟩ := iter_gc_ev s choices stp h hstp nobad hk
    exact ng hf k' hk'
  have viaStep : ∀ {a : Arena} {t : MState}, Step (ar, st) (a, t) → t = st' →
      st.mem.val <+: st'.mem.val := by
    intro a t hs et
    subst et
    exact prefix_of_eq (congrArg (·.val) (step_mem hs))
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · bad_leaf h
  split at h
  · bad_leaf h
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  split at h
  case h_1 hk =>
    -- Float
    split at h
    · rename_i hfl
      have fl : stp.fails ≠ ssa_sym.sym.NONE := by simpa using hfl
      split at h
      · bad_leaf h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · bad_leaf h
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · bad_leaf h
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨viaStep (substS R hs).1.1 e.2.1, fun _ _ _ _ _ => fl⟩
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, -, -⟩ := e
          have s1 := step_mem (substS R hs).1.1
          exact ⟨(prefix_of_eq (congrArg (·.val) s1)).trans (applyWrites_mem R hw), fun _ _ _ _ _ => fl⟩
        · bad_leaf h
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, eev, erun⟩ := e
        exact ⟨applyWrites_mem R hw, by no_fails⟩
      · bad_leaf h
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, eev, erun⟩ := e
      exact ⟨applyWrites_mem R hw, by no_fails⟩
    · bad_leaf h
  case h_3 op imm args hk =>
    -- Barrier
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP` stops at a `Gc` event, which raised the epoch
      obtain ⟨⟨a, ar0, st0⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨hb, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · bad_leaf h
      -- CMP-OPERANDS: both operands are terms
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · bad_leaf h
      obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · obtain ⟨carry, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st2, hne, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1.symm (ng e.2.2.2.2.symm _)
      · bad_leaf h
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · bad_leaf h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · bad_leaf h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, eev, erun⟩ := e
    exact ⟨viaStep (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1 e2,
      by no_fails⟩
  case h_4 k ro ke rm hk =>
    exact (hgc ⟨k, ro, ke, rm, by first | exact hk | simpa using hk⟩).elim
  case h_5 cond th el hk =>
    -- Branch
    split at h
    · bad_leaf h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · bad_leaf h
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · bad_leaf h
    obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have fin : ar' = ar2 ∧ st' = st2 ∧ ∀ a b c, ev' ≠ .Fails a b c := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.1.symm, fun a b c hk => by rw [← e.2.2.2.1] at hk; cases hk⟩
    obtain ⟨rfl, rfl, nof⟩ := fin
    obtain ⟨e21, t, z, tm, rfl, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hb
    subst e21
    refine ⟨?_, fun _ a b c he => absurd he (nof a b c)⟩
    exact prefix_of_eq (congrArg (·.val) (step_mem (substS R hs).1.1))
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, eev, erun⟩ := e
      exact ⟨applyWrites_mem R hw, by no_fails⟩
    · bad_leaf h
  case h_7 hk =>
    -- End
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · bad_leaf h
    obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · bad_leaf h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · bad_leaf h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, eev, erun⟩ := e
    exact ⟨viaStep (BeamcProofs.CertCheck.Walk.chain_resolveEnd (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1 e2,
      by no_fails⟩

/-! ## One event -/

/-- An accepted event other than a barrier leaves the state as it is. -/
theorem event_state {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (nb : ∀ a b c d, ev ≠ .Barrier a b c d) : st2 = st := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier a b c d => exact absurd rfl (nb a b c d)
  | Branch step cond taken =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, true_and] at e
    exact e.2.1.symm
  | Fails step fails failed =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact e.2.2.1.symm
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      exact e.2.1.symm
  | Gc k =>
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
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, true_and] at e
    exact e.2.1.symm
  | End _ e =>
    simp only at h
    have e := Result.ok_injective h
    simp at e
  | Bad x =>
    simp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact e.2.2.1.symm

/-- An accepted barrier raises the epoch. -/
theorem event_barrier_epoch (R : Reads) {s : opt_verify.seg.Segment}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {a op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier a op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) : st.epoch.val < st2.epoch.val := by
  have r := tgt_event_rec R h
  cases r with
  | same _ nb _ _ => exact absurd rfl (nb _ _ _ _)
  | lit _ _ _ _ nb _ _ _ _ _ _ => exact absurd rfl (nb _ _ _ _)
  | barrier _ _ _ _ e _ _ _ _ _ _ _ => omega

/-- **An accepted event is a `SlotStep`.** -/
theorem event_slot (R : Reads) {s : opt_verify.seg.Segment}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) : SlotStep st st2 := by
  by_cases hb : ∃ a b c d, ev = .Barrier a b c d
  · obtain ⟨a, b, c, d, rfl⟩ := hb
    exact .inr (event_barrier_epoch R h)
  · rw [event_state h fun a b c d e => hb ⟨a, b, c, d, e⟩]
    exact slotStep_refl _

/-! ## The walk's running states -/

variable {s : opt_verify.seg.Segment} {choices : Slice Std.U32}

/-- An iteration whose stop, if it stopped, is an accepted event's. -/
theorem iter_slot_of (R : Reads) {y w : WState} (h : Iter s choices y w)
    (nobad : w.2.2.2.2 = false → ∀ k, w.2.2.2.1 ≠ .Bad k) :
    SlotStep y.2.1 w.2.1 ∧ (w.2.2.2.2 = false → ∃ stp, s.steps.val[y.2.2.1.step.val]? = some stp ∧
      StopOk y.2.1 w.2.1 stp w.2.2.2.1 w.2.2.2.2) := by
  have hr := iter_running h
  rcases y with ⟨ar, st, cur, ev, run⟩
  rcases w with ⟨ar', st', cur', ev', run'⟩
  simp only at hr nobad ⊢
  subst hr
  unfold Iter at h
  rcases hs : s.steps.val[cur.step.val]? with _ | stp
  · obtain ⟨rfl, k, rfl⟩ := iter_nostep_bad h hs
    exact ⟨slotStep_refl _, fun hf => absurd rfl (nobad hf k)⟩
  · obtain ⟨a, b⟩ := iter_slot R s choices stp h hs nobad
    exact ⟨a, fun _ => ⟨stp, rfl, b⟩⟩

/-- An accepted event is no failure code the walk's body gives. -/
theorem event_nobad {y : WState} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (hi : Iter s choices y (ar, st, cur, ev, false))
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) : ∀ k, ev ≠ .Bad k := by
  intro k hk
  subst hk
  have hr := iter_running hi
  rcases y with ⟨ar0, st0, cur0, ev0, run⟩
  simp only at hr
  subst hr
  unfold certcheck_mach.path_check.tgt_event at h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  exact BeamcProofs.CertCheck.CutEndLabel.body_bad hi rfl e.1.1

/-- **From one running state to the next**: one iteration, and the event it stopped at, if it did. -/
inductive Next (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    (f : BeamcCore.Opt.ssa.SsaFunction)
    (bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize))
    (smf_allow : Slice Bool) :
    WState → certcheck_mach.path_check.P → WState → certcheck_mach.path_check.P → Prop
  | silent {y z ps} : Iter s choices y z → z.2.2.2.2 = true → Next s choices f bar_cont smf_allow y ps z ps
  | event {y ar st cur ev ps ar2 st2 st3 ps1 cur2} :
      Iter s choices y (ar, st, cur, ev, false) →
      certcheck_mach.path_check.tgt_event ar s st ps cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2) →
      BeamcProofs.CertCheck.SrcMustFacts.postEv f bar_cont smf_allow ar2 st st2 ev st3 →
      Next s choices f bar_cont smf_allow y ps
        (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps1

theorem Next.det {f : BeamcCore.Opt.ssa.SsaFunction}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : Slice Bool}
    {y z z' : WState} {ps ps1 ps1' : certcheck_mach.path_check.P}
    (h : Next s choices f bar_cont smf_allow y ps z ps1) (h' : Next s choices f bar_cont smf_allow y ps z' ps1') :
    z = z' ∧ ps1 = ps1' := by
  have iu : ∀ {a b : WState}, Iter s choices y a → Iter s choices y b → a = b := by
    intro a b h1 h2
    have e := Result.ok_injective (h1.symm.trans h2)
    simpa only [ControlFlow.cont.injEq] using e
  cases h with
  | silent hi hr =>
    cases h' with
    | silent hi' _ => exact ⟨iu hi hi', rfl⟩
    | event hi' _ _ => rw [iu hi hi'] at hr; cases hr
  | event hi ht hp =>
    cases h' with
    | silent hi' hr => rw [← iu hi hi'] at hr; cases hr
    | event hi' ht' hp' =>
      have e := iu hi hi'
      simp only [Prod.mk.injEq, and_true] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have e := Result.ok_injective (ht.symm.trans ht')
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have hst := BeamcProofs.CertCheck.SrcMustFacts.postEv_det hp hp'
      subst hst
      exact ⟨rfl, rfl⟩

/-- **`SLOT-MONO` for one step of the run.** -/
theorem Next.slot (R : Reads) {f : BeamcCore.Opt.ssa.SsaFunction}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : Slice Bool}
    {y z : WState} {ps ps1 : certcheck_mach.path_check.P}
    (h : Next s choices f bar_cont smf_allow y ps z ps1) : SlotStep y.2.1 z.2.1 := by
  cases h with
  | silent hi hr => exact (iter_slot_of R hi fun hf => by rw [hr] at hf; cases hf).1
  | event hi ht hp =>
    have hof := (BeamcProofs.CertCheck.SrcMustFacts.postEv_pbf hp).frame
    have hst : SlotStep _ _ := slotStep_trans (iter_slot_of R hi fun _ => event_nobad hi ht).1
      (event_slot R ht)
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hof
    dsimp only
    rwa [hof]

/-- The running state after `n + 1` iterations comes from the one after `n`. -/
theorem run_succ {f : BeamcCore.Opt.ssa.SsaFunction}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : Slice Bool}
    {x0 : WState} {ps0 : certcheck_mach.path_check.P} {n : Nat} {z : WState}
    {ps1 : certcheck_mach.path_check.P} (h : WalkRun s choices f bar_cont smf_allow x0 ps0 (n + 1) z ps1)
    (hz : z.2.2.2.2 = true) :
    ∃ y ps, WalkRun s choices f bar_cont smf_allow x0 ps0 n y ps ∧ y.2.2.2.2 = true ∧
      Next s choices f bar_cont smf_allow y ps z ps1 := by
  cases h with
  | iter hw hi => exact ⟨_, _, hw, iter_running hi, .silent hi hz⟩
  | event hw ht hp =>
    cases hw with
    | iter hw' hi => exact ⟨_, _, hw', iter_running hi, .event hi ht hp⟩

/-- **One running state for each number of iterations.** -/
theorem run_unique {f : BeamcCore.Opt.ssa.SsaFunction}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : Slice Bool}
    {x0 : WState} {ps0 : certcheck_mach.path_check.P} (h0 : x0.2.2.2.2 = true) :
    ∀ {n : Nat} {y y' : WState} {ps ps' : certcheck_mach.path_check.P},
      WalkRun s choices f bar_cont smf_allow x0 ps0 n y ps → y.2.2.2.2 = true →
      WalkRun s choices f bar_cont smf_allow x0 ps0 n y' ps' → y'.2.2.2.2 = true → y = y' ∧ ps = ps' := by
  intro n
  induction n with
  | zero =>
    intro y y' ps ps' h _ h' _
    obtain ⟨rfl, rfl⟩ := WalkRun.zero h h0
    obtain ⟨rfl, rfl⟩ := WalkRun.zero h' h0
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro y y' ps ps' h hy h' hy'
    obtain ⟨a, pa, ha, ra, na⟩ := run_succ h hy
    obtain ⟨b, pb, hb, rb, nb⟩ := run_succ h' hy'
    obtain ⟨rfl, rfl⟩ := ih ha ra hb rb
    exact na.det nb

/-- **The running states of a path's target walk**: `ys j` (record `pss j`) is the one after `j`
iterations, for every `j ≤ i`. -/
structure TgtRun (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    (f : BeamcCore.Opt.ssa.SsaFunction)
    (bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize))
    (smf_allow : Slice Bool) (x0 : WState)
    (ps0 : certcheck_mach.path_check.P) (i : Nat) (ys : Nat → WState)
    (pss : Nat → certcheck_mach.path_check.P) : Prop where
  start : x0.2.2.2.2 = true
  at_ : ∀ j ≤ i, WalkRun s choices f bar_cont smf_allow x0 ps0 j (ys j) (pss j)
  running : ∀ j ≤ i, (ys j).2.2.2.2 = true

theorem TgtRun.next {f : BeamcCore.Opt.ssa.SsaFunction}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : Slice Bool}
    {x0 : WState} {ps0 : certcheck_mach.path_check.P} {i : Nat} {ys : Nat → WState}
    {pss : Nat → certcheck_mach.path_check.P} (r : TgtRun s choices f bar_cont smf_allow x0 ps0 i ys pss)
    {j : Nat} (hj : j < i) :
    Next s choices f bar_cont smf_allow (ys j) (pss j) (ys (j + 1)) (pss (j + 1)) := by
  obtain ⟨y, ps, hw, hy, hn⟩ := run_succ (r.at_ (j + 1) hj) (r.running (j + 1) hj)
  obtain ⟨rfl, rfl⟩ := run_unique r.start hw hy (r.at_ j (by omega)) (r.running j (by omega))
  exact hn

/-- **`SLOT-MONO`** along the target walk of a path. -/
theorem slotMono_run (R : Reads) {f : BeamcCore.Opt.ssa.SsaFunction}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : Slice Bool}
    {x0 : WState} {ps0 : certcheck_mach.path_check.P} {i : Nat}
    {ys : Nat → WState} {pss : Nat → certcheck_mach.path_check.P}
    (r : TgtRun s choices f bar_cont smf_allow x0 ps0 i ys pss) : SlotMono (fun j => (ys j).2.1) i :=
  slotMono_of_steps fun _ hj => (r.next hj).slot R

end BeamcProofs.CertCheck.SlotRun
