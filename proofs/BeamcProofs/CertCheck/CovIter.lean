import BeamcProofs.CertCheck.Walk

/-! # One walk iteration keeps a cover, for any predicate (LV, BAR-RES-REPR `PendFree`)

`LiveWalk.Cov L` (every node the state names reaches only `L` value nodes) is kept by one target
walk iteration for **any** `L`, not only the environment's `live`: the cover lemmas (`cov_sstep`,
`cov_subst`, `cov_applyWrites`, `cov_branchFacts`) read the checker's moves only. `cov_step` is
`cohAtP_step`'s case analysis with those lemmas; a collection and a `B_BIFCMP` boundary are
premises (`gc`, `bifcmp`), as there.

`resolve_all` / `resolve_end` are chains of substitutions, so `SStep`s (`sstep_resolveAll`,
`sstep_resolveEnd`).
-/

namespace BeamcProofs.CertCheck.CovIter

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.LiveWalk

theorem sstep_resolveAll (R : Reads) {ar : Arena} {st : MState} {xs : Slice U32}
    {out : alloc.vec.Vec U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.resolve_all ar st xs = ok (out, ar', st')) :
    SStep (ar, st) (ar', st') := by
  unfold certcheck_mach.resolve_all certcheck_mach.resolve_all_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × alloc.vec.Vec U32 × Usize) =>
      certcheck_mach.resolve_all_loop.body xs x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => SStep (ar, st) (x.1, x.2.1))
    (fun y => SStep (ar, st) (y.2.1, y.2.2)) ?_ ?_ _ _ (sstep_refl _) h
  · rintro ⟨ar1, st1, out1, i⟩ ⟨ar2, st2, out2, i2⟩ c1 step
    unfold certcheck_mach.resolve_all_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨y, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, ar3, st3⟩, hs, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨o, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨j, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -⟩ := e
      exact sstep_trans _ _ _ c1 (substS R hs).1
    · exact absurd (Result.ok_injective step) (by simp)
  · rintro ⟨ar1, st1, out1, i⟩ ⟨o, ar2, st2⟩ c1 step
    unfold certcheck_mach.resolve_all_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨y, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, ar3, st3⟩, hs, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨o', -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨j, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      exact absurd (Result.ok_injective step) (by simp)
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact c1

theorem sstep_of_eq {a : Arena × MState} {ar' : Arena} {st' : MState} {α : Type}
    {x y : α} (h : (ok (x, a.1, a.2) : Result (α × Arena × MState)) = ok (y, ar', st')) :
    SStep a (ar', st') := by
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, rfl⟩ := e
  exact sstep_refl _

set_option maxHeartbeats 2000000 in
theorem sstep_resolveEnd (R : Reads) {ar ar' : Arena} {st st' : MState}
    {e : opt_verify.seg.SegEnd} {o : Option opt_verify.seg.SegEnd}
    (h : certcheck_mach.resolve_end ar st e = ok (o, ar', st')) : SStep (ar, st) (ar', st') := by
  unfold certcheck_mach.resolve_end at h
  cases e
  case Edge blk args =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c1 := sstep_resolveAll R hr
    split at h
    · exact sstep_trans _ _ _ c1 (sstep_of_eq h)
    · obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h <;> exact sstep_trans _ _ _ c1 (sstep_of_eq h)
  case Return vals =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c1 := sstep_resolveAll R hr
    split at h <;> exact sstep_trans _ _ _ c1 (sstep_of_eq h)
  case TailCall callee imm args =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c1 := sstep_resolveAll R hr
    obtain ⟨⟨ar2, st2, cl⟩, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c2 : SStep (ar1, st1) (ar2, st2) := by
      split at hm
      · obtain ⟨_, -, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact sstep_refl _
      · obtain ⟨_, -, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact sstep_refl _
      · obtain ⟨⟨x, ar3, st3⟩, hs, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact (substS R hs).1
    have c12 := sstep_trans _ _ _ c1 c2
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact sstep_trans _ _ _ c12 (sstep_of_eq h)
    · split at h
      · exact sstep_trans _ _ _ c12 (sstep_of_eq h)
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        exact sstep_trans _ _ _ c12 (sstep_of_eq h)
  case Raise cl rs =>
    obtain ⟨⟨c, ar1, st1⟩, hs1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r, ar2, st2⟩, hs2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c12 := sstep_trans _ _ _ (substS R hs1).1 (substS R hs2).1
    split at h
    · exact sstep_trans _ _ _ c12 (sstep_of_eq h)
    · by_cases hr : r = ssa_sym.sym.NONE <;>
      · simp [hr] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact c12
  case Unreachable =>
    dsimp only at h
    exact sstep_of_eq h

theorem ovf_back {a b : Arena} (ov : a.overflow = true → b.overflow = true) (no : b.overflow = false) :
    a.overflow = false := by
  cases hh : a.overflow <;> simp_all

/-- `Below` after an `SStep` from a `Below` state, the later arena without overflow. -/
theorem below_of_sstep {a b : Arena × MState} (ss : SStep a b) (ba : Below a)
    (no : b.1.overflow = false) : Below b :=
  (ss.2 ba no).1

set_option maxHeartbeats 3000000 in
/-- **One iteration of the target walk keeps `Cov L`**, for any `L` (`cohAtP_step`'s cases with the
cover lemmas). -/
theorem cov_step (R : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32) {L : Nat → Prop}
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (ba : ar.overflow = false → Below (ar, st)) (c : Cov L ar st)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes))
    (gc : ∀ k ro ke rm, stp.kind = .Gc k ro ke rm → Cov L ar' st')
    (bifcmp : ∀ imm args ro, stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro →
      Cov L ar' st')
    (bmt : ∀ cond th el, stp.kind = .Branch cond th el → MachTree (wArena ar) cond.val) :
    Cov L ar' st' := by
  by_cases hgc : ∃ k ro ke rm, stp.kind = .Gc k ro ke rm
  · obtain ⟨k, ro, ke, rm, hk⟩ := hgc
    exact gc k ro ke rm hk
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
  obtain ⟨m1, -, m3, -⟩ := swf
  have mta : ∀ k (hk : k < (alloc.vec.Vec.deref stp.writes).val.length) an wd,
      (alloc.vec.Vec.deref stp.writes).val[k].loc = .Mem an wd → MachTree (wArena ar) an.val :=
    fun k hk an wd he => (m3 k hk an wd he).1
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
      have ss := (substS R hs).1
      have c1 := cov_sstep ba ss c
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        exact c1
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, -, -⟩ := e
          obtain rfl : b = true := by assumption
          have pre := wArena_prefix ss.1.1.1
          exact cov_applyWrites R (fun no1 => below_of_sstep ss (ba (ovf_back ss.1.1.2 no1)) no1) hw c1
            (fun k hk hn => (m1 k hk hn).imp (MachTree.mono pre)
              (And.imp_right (BeamcProofs.CertCheck.TermCmpSubst.TermCmpNode.mono pre)))
            (fun k hk an wd he => MachTree.mono pre (mta k hk an wd he))
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        obtain rfl : b = true := by assumption
        exact cov_applyWrites R ba hw c m1 mta
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact cov_applyWrites R ba hw c m1 mta
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_3 op imm args hk =>
    -- Barrier
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · rename_i hop
      subst hop
      exact bifcmp _ _ _ hk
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
    obtain ⟨rfl, rfl, -, -, -⟩ := e
    exact cov_sstep ba (sstep_resolveAll R hr) c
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
    obtain ⟨c1, rc⟩ := cov_subst R ba hs c
    exact cov_branchFacts hb c1 (rl_of_subst rc (bmt cond th el hk) (substS R hs).1.1.1.1)
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact cov_applyWrites R ba hw c m1 mta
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
    obtain ⟨rfl, rfl, -, -, -⟩ := e
    exact cov_sstep ba (sstep_resolveEnd R hr) c

/-- **An iteration that keeps running is a write step** (`Float`, `Stutter`, `Join`): every other
step kind (a barrier, a collection, a branch, an end) stops the walk with an event. -/
theorem iter_run_kind (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', true)))
    (hstp : s.steps.val[cur.step.val]? = some stp) :
    stp.kind = .Float ∨ stp.kind = .Stutter ∨ stp.kind = .Join := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  split at h
  case h_1 hk => exact .inl hk
  case h_2 hk => exact .inr (.inl hk)
  case h_6 hk => exact .inr (.inr hk)
  case h_3 op imm args hk =>
    exfalso
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
      -- CMP-OPERANDS: both operands are terms
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
      obtain ⟨⟨b1, ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b1 = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
      split at h
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
    obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
  case h_4 k ro ke rm hk =>
    exfalso
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
  case h_5 cond th el hk =>
    exfalso
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
    obtain ⟨⟨ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;> (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
  case h_7 hk =>
    exfalso
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
    obtain ⟨⟨o1, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))
    (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.2 (by simp))

/-- **One running iteration keeps `Cov L`** (`cov_step` with no collection or `B_BIFCMP` case:
`iter_run_kind`). -/
theorem cov_step_run (R : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32) {L : Nat → Prop}
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', true)))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (ba : ar.overflow = false → Below (ar, st)) (c : Cov L ar st)
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes))
    (bmt : ∀ cond th el, stp.kind = .Branch cond th el → MachTree (wArena ar) cond.val) :
    Cov L ar' st' := by
  have rk := iter_run_kind s choices stp h hstp
  refine cov_step R s choices stp h hstp ba c (fun hf => absurd hf (by simp)) swf ?_ ?_ bmt
  · intro k ro ke rm hk; rw [hk] at rk; simp at rk
  · intro imm args ro hk; rw [hk] at rk; simp at rk

end BeamcProofs.CertCheck.CovIter
