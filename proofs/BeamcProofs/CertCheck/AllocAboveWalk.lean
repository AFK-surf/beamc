import BeamcProofs.CertCheck.AllocAbove
import BeamcProofs.CertCheck.Walk
import BeamcProofs.CertCheck.Tactics
import BeamcProofs.CertCheck.BarrierRow

/-!
# `AllocAbove` along the target walk: the checker half (`YOUNG-BELOW-HEAP0`)

The checker sets the allocation base `heap0` only in `apply_gc` (a `Gc` step) and clears it in
`new_epoch` (a barrier: `finish_barrier`, or the `B_BIFCMP` boundary inside the walk). So:

* `iter_heap0`: one walk iteration that is not a `Gc` step keeps `heap0` and `room`
  (`RegionSame`: substitution, resolution, writes, branch facts) or clears `heap0`
  (`B_BIFCMP`'s `new_epoch`);
* `finishBarrier_heap0`: an accepted `finish_barrier` leaves no `heap0`;
* `allocAbove_iter`: hence a non-`Gc` iteration keeps `AllocAbove` for the same zones and the same
  `youngLo` (the hop's `youngKeep`), and `allocAbove_finishBarrier`: a barrier's finish gives it
  for any zones and any `youngLo`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.YoungBelowHeap0

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.ApplyWrites
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.Region

/-- `heap0`, `room` and the heap register's name unchanged. -/
def SameAlloc (st st' : certcheck_mach.MState) : Prop :=
  st'.heap0 = st.heap0 ∧ st'.room = st.room ∧ st'.heap_reg = st.heap_reg

theorem sameAlloc_of_regionSame {st st' : certcheck_mach.MState} (h : RegionSame st st') :
    SameAlloc st st' :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem sameAlloc_of_step {a b : Arena × MState} (h : Step a b) : SameAlloc a.2 b.2 :=
  sameAlloc_of_regionSame h.2.2.2.2.2

theorem SameAlloc.trans {a b c : certcheck_mach.MState} (h1 : SameAlloc a b) (h2 : SameAlloc b c) :
    SameAlloc a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- **An accepted `apply_writes` keeps `heap0` and `room`** (it writes registers, memory and flags;
a heap-register write is checked by `heap_bump_ok`, never stored as the base). -/
theorem applyWrites_sameAlloc (R : BeamcProofs.SsaSym.W.Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    (ba : Below (ar, st)) (no : ar'.overflow = false)
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) : SameAlloc st st' := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst ok1 ar1 st2
  obtain ⟨s01, hpost⟩ := loop0_spec R ba h0
  dsimp only at s01 hpost
  obtain ⟨hlv, hla, -, -⟩ := hpost rfl
  have b1 : Below (ar', st1) := below_of ba s01 no
  obtain ⟨-, hep, -⟩ := loop1_spec b1.1 hlv hla h1
  exact sameAlloc_of_regionSame (s01.1.2.2.2.2.2.trans hep.2)

/-- `new_epoch` clears the allocation base. -/
theorem newEpoch_heap0 {st st' : MState} (h : certcheck_mach.new_epoch st = ok st') :
    st'.heap0 = ssa_sym.sym.NONE := by
  unfold certcheck_mach.new_epoch at h
  peel_bind h
  peel_bind h
  ok_inj h
  rw [← h]

set_option maxHeartbeats 3000000 in
/-- **A walk iteration that is not a collection keeps the allocation base or clears it.** -/
theorem iter_heap0 (R : BeamcProofs.SsaSym.W.Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp) (ba : Below (ar, st)) (fa : Facts ar')
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (hngc : ∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) :
    SameAlloc st st' ∨ st'.heap0 = ssa_sym.sym.NONE := by
  have no' : ar'.overflow = false := fa.2.2.1
  -- an arena before `ar'` does not overflow either
  have noOf : ∀ {a : Arena}, (a.overflow = true → ar'.overflow = true) → a.overflow = false := by
    intro a hg
    cases ho : a.overflow
    · rfl
    · rw [hg ho] at no'; cases no'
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
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        exact .inl (sameAlloc_of_step (substS R hs).1.1)
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, hev, -⟩ := e
          obtain rfl : b = true := by assumption
          have s1 := (substS R hs).1
          have b1 : Below (ar1, st1) :=
            below_of ba s1 (noOf (fun ho => (applyWrites_grows R hw).2 ho))
          exact .inl ((sameAlloc_of_step s1.1).trans (applyWrites_sameAlloc R b1 no' hw))
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        obtain rfl : b = true := by assumption
        exact .inl (applyWrites_sameAlloc R ba no' hw)
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact .inl (applyWrites_sameAlloc R ba no' hw)
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_3 op imm args hk =>
    -- Barrier
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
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
        obtain ⟨st2, hne, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        have h0 := newEpoch_heap0 hne
        exact .inr h0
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
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    exact .inl (sameAlloc_of_step (chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1)
  case h_4 k ro ke rm hk =>
    -- Gc: excluded
    exact (hngc k ro ke rm (by first | exact hk | simpa using hk)).elim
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
    obtain ⟨-, t, z, tm, rfl, -⟩ := branchFacts_shape hb
    exact .inl (sameAlloc_of_step (substS R hs).1.1)
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact .inl (applyWrites_sameAlloc R ba no' hw)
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
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    exact .inl (sameAlloc_of_step (chain_resolveEnd (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1)

/-- **A non-`Gc` iteration keeps `AllocAbove`** for the same zones (`StepPrem.zn`) and the same
`youngLo` (the hop's `youngKeep`). -/
theorem allocAbove_iter (R : BeamcProofs.SsaSym.W.Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp) (ba : Below (ar, st)) (fa : Facts ar')
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (hngc : ∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) {Zn : Zones} {y : Nat}
    (hA : AllocAbove Zn y st) : AllocAbove Zn y st' := by
  rcases iter_heap0 R s choices stp h hstp ba fa nobad hngc with hs | hn
  · exact allocAbove_keep hA hs.1 hs.2.1
  · exact allocAbove_noHeap0 Zn y hn

/-- `reg_set` changes only the register table. -/
theorem regSet_sameAlloc {st st' : MState} {r x : U32} (h : certcheck_mach.reg_set st r x = ok st') :
    SameAlloc st st' := by
  unfold certcheck_mach.reg_set at h
  obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if k = r then _ else _) = _ at h
    split at h
    · obtain ⟨⟨⟨k3, _⟩, back⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rw [← Result.ok_injective h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨w, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rw [← Result.ok_injective h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨w, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [← Result.ok_injective h]; exact ⟨rfl, rfl, rfl⟩

/-- `finish_barrier`'s write loop changes only registers and flags. -/
theorem finishBarrierLoop2_sameAlloc {ws : alloc.vec.Vec opt_verify.seg.Write}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState} {ok1 ok2 : Bool}
    {j : Std.Usize}
    (h : certcheck_mach.finish_barrier_loop2 ar st ws ok1 j = ok (ar', st', ok2)) :
    SameAlloc st st' := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => SameAlloc st x.2.1)
    (fun y => SameAlloc st y.2.1) ?_ ?_ _ _ ⟨rfl, rfl, rfl⟩ h
  · rintro ⟨a, s, o, k⟩ x' hp step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · peel_bind step as w
        peel_bind step as ⟨a1, v⟩
        change (Std.bind _ _) = _ at step
        peel_bind step as ⟨s1, o2⟩ with hm
        peel_bind step as j1
        ok_inj step; subst step
        have g : SameAlloc s s1 := by
          split at hm
          · peel_bind hm as s2 with hs2
            ok_inj hm
            obtain ⟨rfl, -⟩ := hm
            exact regSet_sameAlloc hs2
          · ok_inj hm
            obtain ⟨rfl, -⟩ := hm
            exact ⟨rfl, rfl, rfl⟩
          · ok_inj hm
            obtain ⟨rfl, -⟩ := hm
            exact ⟨rfl, rfl, rfl⟩
        exact hp.trans g
      · simp at step
    · simp at step
  · rintro ⟨a, s, o, k⟩ y hp step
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

/-- **An accepted barrier finish leaves no allocation base** (`new_epoch`). -/
theorem finishBarrier_heap0 {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    {st st' : certcheck_mach.MState} {step : Std.U32} {results terms : Slice Std.U32}
    {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur')) :
    st'.heap0 = ssa_sym.sym.NONE := by
  unfold certcheck_mach.finish_barrier at h
  peel_bind h
  peel_bind h as stp
  try dsimp only at h
  peel_bind h as bw
  change (if bw = true then _ else _) = _ at h
  split at h
  swap
  · ok_inj h <;> simp_all
  peel_bind h as ⟨ws, k, ok1⟩
  change (if ok1 = true then _ else _) = _ at h
  split at h
  · change (if k = Slice.len results then _ else _) = _ at h
    split at h
    · peel_bind h as ⟨o, ar1, st1⟩
      cases o with
      | none => first | simp_all | (ok_inj h <;> simp_all) | simp at h
      | some c =>
        try simp only at h
        peel_bind h as st2 with hne
        peel_bind h
        peel_bind h as ⟨ar2, st3, ok2⟩ with hl2
        peel_bind h
        ok_inj h
        obtain ⟨-, -, rfl, -⟩ := h
        show st3.heap0 = _
        rw [(finishBarrierLoop2_sameAlloc hl2).1]
        have h0 := newEpoch_heap0 hne
        exact h0
    · ok_inj h <;> simp_all
  · ok_inj h <;> simp_all

/-- After a barrier's finish `AllocAbove` holds for any zones and any `youngLo`. -/
theorem allocAbove_finishBarrier {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {s : opt_verify.seg.Segment} {st st' : certcheck_mach.MState} {step : Std.U32}
    {results terms : Slice Std.U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (Zn : Zones) (y : Nat) : AllocAbove Zn y st' :=
  allocAbove_noHeap0 Zn y (finishBarrier_heap0 h)

/-- **`YOUNG-BELOW-HEAP0` at the src walk's start** (`CutInv.SrcStart`, W-ALLOC-ROOM): `path` reads
the heap register at the tgt walk's end `st3` (`reg_get`, which keeps `heap0` and `room`) and hands
the src walk `heap0` when `room > 0`. With the end state's region facts and `AllocAbove`, the
handed base's word is at or above `y` (LV's `youngBelowHeap0_walk` with `y = σt.proc.youngLo.toNat`,
`ρ` the tgt valuation at the end). -/
theorem youngBelow_srcStart {hreg : U32} {ar5 ar6 : Arena} {st3 st4 st5 : MState} {heap heap0 : U32}
    {Zn : Zones} {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64} {y : Nat}
    (hget : (if hreg = ssa_sym.sym.NONE then Result.ok (ar5, st3, ssa_sym.sym.NONE)
      else do
        let (i8, ar8, st5) ← certcheck_mach.reg_get ar5 st3 hreg
        Result.ok (ar8, st5, i8)) = Result.ok (ar6, st4, heap))
    (hh0 : (if hreg = ssa_sym.sym.NONE then Result.ok (st4, ssa_sym.sym.NONE)
      else do
        let i7 ← if st4.room <= 0#i64 then Result.ok ssa_sym.sym.NONE else Result.ok st4.heap0
        Result.ok (st4, i7)) = Result.ok (st5, heap0))
    (hR : RegionFacts Zn E ρ st3) (hA : AllocAbove Zn y st3) (hne : heap0 ≠ ssa_sym.sym.NONE) :
    y ≤ (ρ heap0.val).toNat := by
  by_cases hn : hreg = ssa_sym.sym.NONE
  · rw [ite_cond_eq_true _ _ (eq_true hn)] at hh0
    ok_inj hh0
    exact absurd hh0.2.symm hne
  rw [if_neg hn] at hget hh0
  peel_bind hget as ⟨i8, ar8, st6⟩ with hg
  have eg := Result.ok_injective hget
  simp only [Prod.mk.injEq] at eg
  obtain ⟨-, h4, -⟩ := eg
  subst st6
  have sa : SameAlloc st3 st4 := sameAlloc_of_step (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
  by_cases hr0 : st4.room <= 0#i64
  · rw [ite_cond_eq_true _ _ (eq_true hr0)] at hh0
    simp only [bind_ok] at hh0
    ok_inj hh0
    exact absurd hh0.2.symm hne
  rw [if_neg hr0] at hh0
  simp only [bind_ok] at hh0
  ok_inj hh0
  obtain ⟨-, rfl⟩ := hh0
  have hpos : st4.room > 0#i64 := by
    have : ¬ (st4.room.val ≤ (0#i64 : I64).val) := hr0
    show (0#i64 : I64).val < st4.room.val
    omega
  rw [sa.1] at hne ⊢
  exact youngBelow_of_region hR hA hne (by rw [← sa.2.1]; exact hpos)

end BeamcProofs.CertCheck.YoungBelowHeap0
