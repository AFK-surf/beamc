import BeamcProofs.CertCheck.SlotStep
import BeamcProofs.CertCheck.Walk
import BeamcProofs.RouteB.Checker.Walk

/-!
# `SLOT-MONO` along the target walk (LV): one walk iteration is a `SlotStep`

`slotStep_iter` is `Walk.iter_grows` with the slot in place of the arena: each kind of segment
step the extracted `next_event_loop.body` takes keeps the epoch and only appends to the write list
(`slotStep_of_step` for rebuild / substitution / branch facts / barrier and end resolution,
`slotStep_applyWrites` for the writes), or, at a collection, raises the epoch (`gcS`, from
`ApplyGcSpec`). `slotMono_walk` lifts it to every iteration of a run (`slotMono_of_steps`).
-/

namespace BeamcProofs.CertCheck.SlotStep

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.ApplyWrites
open BeamcProofs.CertCheck.Walk
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.SegStep
open BeamcProofs.CertCheck.CmpProphecyRun
open BeamcProofs.Ssa (bind_eq_ok)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

theorem SlotStep.trans {a b c : MState} (h1 : SlotStep a b) (h2 : SlotStep b c) : SlotStep a c := by
  rcases h1 with ⟨e1, p1⟩ | l1 <;> rcases h2 with ⟨e2, p2⟩ | l2
  · exact .inl ⟨by rw [e2, e1], p1.trans p2⟩
  · exact .inr (by omega)
  · exact .inr (by omega)
  · exact .inr (by omega)

theorem SlotStep.congr_right {a b c : MState} (h : SlotStep a b) (e : b.epoch = c.epoch ∧ b.mem = c.mem) :
    SlotStep a c := by
  rcases h with ⟨e1, p1⟩ | l1
  · exact .inl ⟨by rw [← e.1]; exact e1, by rw [← e.2]; exact p1⟩
  · exact .inr (by rw [← e.1]; exact l1)

theorem slotStep_iter (R : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp) (ba : Below (ar, st))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (noOvf : ar'.overflow = false)
    (gcS : ∀ k ro ke rm, stp.kind = .Gc k ro ke rm → SlotStep st st') :
    SlotStep st st' := by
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
        exact slotStep_of_step (substS R hs).1.1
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
          have o1 : ar1.overflow = false := by
            cases e1 : ar1.overflow
            · rfl
            · have := (applyWrites_grows R hw).2 e1; rw [noOvf] at this; cases this
          exact SlotStep.trans (slotStep_of_step s1.1)
            (slotStep_applyWrites R (below_of ba s1 o1) noOvf hw)
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        obtain rfl : b = true := by assumption
        exact slotStep_applyWrites R ba noOvf hw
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
      exact slotStep_applyWrites R ba noOvf hw
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_3 op imm args hk =>
    -- Barrier
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    exact slotStep_of_step (chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1
  case h_4 k ro ke rm hk =>
    -- Gc
    exact gcS k ro ke rm hk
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
    obtain ⟨e21, -⟩ := branchFacts_shape hb
    exact slotStep_of_step (substS R hs).1.1 |>.congr_right (by
      obtain ⟨-, t, z, e⟩ := branchFacts_shape hb; subst e; exact ⟨rfl, rfl⟩)
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact slotStep_applyWrites R ba noOvf hw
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
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    exact slotStep_of_step (chain_resolveEnd (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1

/-- **`SLOT-MONO` along the target walk**: over `i` continuing iterations (`Walk.Iter`), every
state's slot is at or after the previous one's, given each step's segment step, `Below` before it,
no overflow after it, and the collections' epoch rise (`ApplyGcSpec`). -/
theorem slotMono_walk (R : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    (xs : Nat → BeamcProofs.RouteB.Checker.Walk.WState) (i : Nat)
    (iter : ∀ j < i, BeamcProofs.RouteB.Checker.Walk.Iter s choices (xs j) (xs (j + 1)))
    (prem : ∀ j < i, ∃ stp : opt_verify.seg.SymStep, s.steps.val[(xs j).2.2.1.step.val]? = some stp ∧
      Below ((xs j).1, (xs j).2.1) ∧ (xs (j + 1)).1.overflow = false ∧
      ((xs (j + 1)).2.2.2.2 = false → ∀ k, (xs (j + 1)).2.2.2.1 ≠ certcheck_mach.Ev.Bad k) ∧
      (∀ k ro ke rm, stp.kind = opt_verify.seg.StepKind.Gc k ro ke rm → SlotStep (xs j).2.1 (xs (j + 1)).2.1)) :
    SlotMono (fun j => (xs j).2.1) i := by
  apply slotMono_of_steps
  intro j hj
  obtain ⟨stp, hstp, ba, nov, nobad, gcS⟩ := prem j hj
  have h := iter j hj
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running h
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at h
  rw [hr] at h
  exact slotStep_iter R s choices stp h hstp ba nobad nov gcS

/-! ## The barrier (`finish_barrier`, inside `tgt_event`) -/

theorem SlotStep.refl (a : MState) : SlotStep a a := .inl ⟨rfl, List.prefix_refl _⟩

theorem slotStep_of_eq {a b : MState} (e : b.epoch = a.epoch ∧ b.mem = a.mem) : SlotStep a b :=
  .inl ⟨by rw [e.1], by rw [e.2]⟩

theorem regSet_frame {st st' : MState} {r x : U32} (h : certcheck_mach.reg_set st r x = ok st') :
    st'.epoch = st.epoch ∧ st'.mem = st.mem := by
  unfold certcheck_mach.reg_set at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  (try dsimp only at h); split at h
  · obtain ⟨⟨i2, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    change ite _ _ _ = _ at h; split at h
    · obtain ⟨⟨⟨i3, _⟩, back⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      okc h; exact ⟨rfl, rfl⟩
    · obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
      okc h; exact ⟨rfl, rfl⟩
  · obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h; exact ⟨rfl, rfl⟩

theorem newEpoch_epoch {st st' : MState} (h : certcheck_mach.new_epoch st = ok st') :
    st'.epoch.val = st.epoch.val + 1 := by
  unfold certcheck_mach.new_epoch at h
  obtain ⟨ep, hep, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨er, -, h⟩ := (bind_eq_ok _ _ _).mp h
  okc h
  have := UScalar.add_equiv st.epoch 1#u32
  rw [hep] at this; simp at this; simp; omega

theorem finishBarrierLoop1_epoch {st st' : MState} {results : Slice U32} {t : Usize}
    (h : certcheck_mach.finish_barrier_loop1 st results t = ok st') : st'.epoch = st.epoch := by
  unfold certcheck_mach.finish_barrier_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : MState × Usize) => certcheck_mach.finish_barrier_loop1.body results y.1 y.2)
    (fun y => y.1.epoch = st.epoch) (fun r => r.epoch = st.epoch) ?_ ?_ _ _ rfl h
  · rintro ⟨s1, t1⟩ y' inv step
    unfold certcheck_mach.finish_barrier_loop1.body at step
    try dsimp only at step inv
    (try dsimp only at step); split at step
    · obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨v, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step; exact inv
    · okc step
  · rintro ⟨s1, t1⟩ y' inv step
    unfold certcheck_mach.finish_barrier_loop1.body at step
    try dsimp only at step inv
    (try dsimp only at step); split at step
    · obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨v, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact inv

theorem finishBarrierLoop2_frame {ar ar' : Arena} {st st' : MState}
    {ws : alloc.vec.Vec opt_verify.seg.Write} {ok1 ok2 : Bool} {j : Usize}
    (h : certcheck_mach.finish_barrier_loop2 ar st ws ok1 j = ok (ar', st', ok2)) :
    st'.epoch = st.epoch ∧ st'.mem = st.mem := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Arena × MState × Bool × Usize) =>
      certcheck_mach.finish_barrier_loop2.body ws y.1 y.2.1 y.2.2.1 y.2.2.2)
    (fun y => y.2.1.epoch = st.epoch ∧ y.2.1.mem = st.mem)
    (fun r => r.2.1.epoch = st.epoch ∧ r.2.1.mem = st.mem) ?_ ?_ _ _ ⟨rfl, rfl⟩ h
  · rintro ⟨a1, s1, o1, j1⟩ y' inv step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    try dsimp only at step inv
    (try dsimp only at step); split at step
    · (try dsimp only at step); split at step
      · obtain ⟨w, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a2, v⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        try dsimp only at step
        obtain ⟨⟨s2, o2⟩, hm, step⟩ := (bind_eq_ok _ _ _).mp step
        try dsimp only at step
        obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
        (try dsimp only at hm); split at hm
        · obtain ⟨s3, hs, hm⟩ := (bind_eq_ok _ _ _).mp hm
          okc hm
          have := regSet_frame hs
          exact ⟨this.1.trans inv.1, this.2.trans inv.2⟩
        · okc hm; exact inv
        · okc hm; exact inv
      · okc step
    · okc step
  · rintro ⟨a1, s1, o1, j1⟩ y' inv step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    try dsimp only at step inv
    (try dsimp only at step); split at step
    · (try dsimp only at step); split at step
      · obtain ⟨w, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a2, v⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        try dsimp only at step
        obtain ⟨⟨s2, o2⟩, hm, step⟩ := (bind_eq_ok _ _ _).mp step
        try dsimp only at step
        obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · okc step; exact inv
    · okc step; exact inv

theorem gcFilterFacts_frame {ar : Arena} {st st' : MState} {carry : Slice (U32 × U8 × U32)}
    (h : certcheck_mach.gc_filter_facts ar st carry = ok st') :
    st'.epoch = st.epoch ∧ st'.mem = st.mem := by
  unfold certcheck_mach.gc_filter_facts at h
  obtain ⟨G, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨T, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨Z, -, h⟩ := (bind_eq_ok _ _ _).mp h
  okc h; exact ⟨rfl, rfl⟩

theorem barrierGcStep_frame {ar ar' : Arena} {st st' : MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice opt_verify.seg.Write} {b : Bool}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (b, ar', st')) :
    st'.epoch = st.epoch ∧ st'.mem = st.mem := by
  unfold certcheck_mach.barrier_gc_step at h
  (try dsimp only at h); split at h
  all_goals try (okc h; exact ⟨rfl, rfl⟩)
  obtain ⟨c, -, h⟩ := (bind_eq_ok _ _ _).mp h
  (try dsimp only at h); split at h
  · obtain ⟨⟨a1, s1⟩, hg, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    okc h
    unfold certcheck_mach.barrier_gc at hg
    obtain ⟨⟨a2, v⟩, -, hg⟩ := (bind_eq_ok _ _ _).mp hg
    try dsimp only at hg
    obtain ⟨s2, hf, hg⟩ := (bind_eq_ok _ _ _).mp hg
    okc hg
    have hff := gcFilterFacts_frame hf
    exact ⟨hff.1, hff.2⟩
  · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h; exact ⟨rfl, rfl⟩

/-- **The barrier is a `SlotStep`**: `finish_barrier` either leaves the slot alone (rejected) or,
after the barrier's collection step, opens a new epoch (`new_epoch`). -/
theorem slotStep_finishBarrier {ar ar' : Arena} {s : opt_verify.seg.Segment} {st st' : MState}
    {step : U32} {results : Slice U32} {cur cur' : certcheck_mach.Cursor} {b : Bool}
    (h : certcheck_mach.finish_barrier ar s st step results cur = ok (b, ar', st', cur')) :
    SlotStep st st' := by
  unfold certcheck_mach.finish_barrier at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨stp, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sk, i1, ws, k, ok1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  change ite _ _ _ = _ at h; split at h
  · (try dsimp only at h); split at h
    · obtain ⟨⟨b0, ar1, st1⟩, hg, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      have g := barrierGcStep_frame hg
      change ite _ _ _ = _ at h; split at h
      · obtain ⟨st2, hn, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨st3, h1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨ar2, st4, ok2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
        try dsimp only at h
        have e2 := newEpoch_epoch hn
        have e3 := finishBarrierLoop1_epoch h1
        have e4 := (finishBarrierLoop2_frame h2).1
        okc h
        exact .inr (by rw [e4, e3, e2, g.1]; omega)
      · okc h; exact slotStep_of_eq g
    · okc h; exact SlotStep.refl _
  · okc h; exact SlotStep.refl _

/-- **`tgt_event` is a `SlotStep`**: only the barrier event moves the slot (`finish_barrier`);
branch, fails, collection-literal filtering, end and bad events keep the machine state. -/
theorem slotStep_tgtEvent {ar ar' : Arena} {seg : opt_verify.seg.Segment} {st st' : MState}
    {ps ps' : certcheck_mach.path_check.P} {cur cur' : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {r : U8 × Option opt_verify.seg.SegEnd}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev = ok (r, ar', st', ps', cur')) :
    SlotStep st st' := by
  unfold certcheck_mach.path_check.tgt_event at h
  (try dsimp only at h); split at h
  · obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ss, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨nres, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨v, v1, l, v2, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, vals⟩, -, h⟩ :=
      (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar1, res⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨b, ar2, st1, cur1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have fs := slotStep_finishBarrier hf
    change ite _ _ _ = _ at h; split at h
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨st2, l1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨v7, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e : st2 = st1 := by
        (try dsimp only at hl); split at hl
        · obtain ⟨l2, -, hl⟩ := (bind_eq_ok _ _ _).mp hl
          okc hl; rfl
        · okc hl; rfl
      okc h
      subst e
      exact fs
    · okc h; exact fs
  all_goals first
    | (obtain ⟨l, -, h⟩ := (bind_eq_ok _ _ _).mp h
       obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
       split at h <;> (okc h; exact SlotStep.refl _))
    | (obtain ⟨l, -, h⟩ := (bind_eq_ok _ _ _).mp h
       obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
       okc h; exact SlotStep.refl _)
    | (obtain ⟨l, -, h⟩ := (bind_eq_ok _ _ _).mp h
       okc h; exact SlotStep.refl _)
    | (okc h; exact SlotStep.refl _)


/-! ## `SLOT-MEM-SAME` along the walk -/

/-- **`SLOT-MEM-SAME` along a run of `SlotStep`s**: at every step that keeps the slot, `HoldsM` at
both ends reads the same memory, given that the environment's entry memory of that epoch is kept
(`mAt`) and the written addresses' and values' words are kept (`words`). -/
theorem slotMemSame_of_steps {R : Nat → Reads} {st : Nat → MState} {i : Nat}
    {ρ : Nat → Nat → BitVec 64} {φ : Nat → Nat → FlagState} {E : Nat → WEnv}
    (steps : ∀ j < i, SlotStep (st j) (st (j + 1)))
    (holds : ∀ j ≤ i, HoldsM (ρ j) (φ j) (E j) (st j) (R j))
    (mAt : ∀ j < i, (E (j + 1)).memAt (st j).epoch.val = (E j).memAt (st j).epoch.val)
    (words : ∀ j < i, ∀ e ∈ (st j).mem.val,
      ρ (j + 1) e.1.val = ρ j e.1.val ∧ ρ (j + 1) e.2.2.val = ρ j e.2.2.val) :
    SlotMemSame R st i := by
  intro j hj hs
  have hm := mem_eq_of_sameSlot (steps j hj) hs
  have ev : (st (j + 1)).epoch.val = (st j).epoch.val := by
    unfold slotOf at hs
    simp only [Prod.mk.injEq] at hs
    exact hs.1
  exact machMem_eq_of_holds (holds j (by omega)) (holds (j + 1) (by omega))
    (UScalar.eq_of_val_eq ev) hm (mAt j hj) (words j hj)

/-- **`SLOT-MEM-SAME` along the target walk** (`Walk.Iter`), from the iteration premises of
`slotMono_walk`. -/
theorem slotMemSame_walk (R : Nat → Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    (xs : Nat → BeamcProofs.RouteB.Checker.Walk.WState) (i : Nat)
    {ρ : Nat → Nat → BitVec 64} {φ : Nat → Nat → FlagState} {E : Nat → WEnv}
    (iter : ∀ j < i, BeamcProofs.RouteB.Checker.Walk.Iter s choices (xs j) (xs (j + 1)))
    (prem : ∀ j < i, ∃ stp : opt_verify.seg.SymStep, s.steps.val[(xs j).2.2.1.step.val]? = some stp ∧
      Below ((xs j).1, (xs j).2.1) ∧ (xs (j + 1)).1.overflow = false ∧
      ((xs (j + 1)).2.2.2.2 = false → ∀ k, (xs (j + 1)).2.2.2.1 ≠ certcheck_mach.Ev.Bad k) ∧
      (∀ k ro ke rm, stp.kind = opt_verify.seg.StepKind.Gc k ro ke rm → SlotStep (xs j).2.1 (xs (j + 1)).2.1))
    (holds : ∀ j ≤ i, HoldsM (ρ j) (φ j) (E j) (xs j).2.1 (R j))
    (mAt : ∀ j < i, (E (j + 1)).memAt (xs j).2.1.epoch.val = (E j).memAt (xs j).2.1.epoch.val)
    (words : ∀ j < i, ∀ e ∈ (xs j).2.1.mem.val,
      ρ (j + 1) e.1.val = ρ j e.1.val ∧ ρ (j + 1) e.2.2.val = ρ j e.2.2.val) :
    SlotMemSame R (fun j => (xs j).2.1) i := by
  refine slotMemSame_of_steps (ρ := ρ) (φ := φ) (E := E) ?_ holds mAt words
  intro j hj
  obtain ⟨stp, hstp, ba, nov, nobad, gcS⟩ := prem j hj
  have h := iter j hj
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running h
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at h
  rw [hr] at h
  exact slotStep_iter (R j) s choices stp h hstp ba nobad nov gcS


/-! ## `SLOT-MEM-SAME` from the walk's own step premises -/

theorem memList_length (ws : List SegWrite) (vs ads : List U32) (hv : vs.length = ws.length)
    (ha : ads.length = ws.length) : (memList ws vs ads).length = (memW ws).length := by
  induction ws generalizing vs ads with
  | nil => simp [memList, memW]
  | cons w ws ih =>
    cases vs with
    | nil => simp at hv
    | cons v vs =>
      cases ads with
      | nil => simp at ha
      | cons a ads =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hv ha
        have e := ih vs ads hv ha
        unfold memList memW at *
        simp only [List.zip_cons_cons, List.filterMap_cons]
        cases hl : w.loc <;> simp [hl, e]

/-- **`apply_writes`'s write list**: the epoch is kept and exactly one entry per memory write is
appended. -/
theorem applyWrites_memLen (R : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    (ba : Below (ar, st)) (noOvf : ar'.overflow = false)
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) :
    st'.epoch = st.epoch ∧ st'.mem.val.length = st.mem.val.length + (memW ws.val).length := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst ok1 ar1 st2
  obtain ⟨s01, hpost⟩ := loop0_spec R ba h0
  dsimp only at s01 hpost
  obtain ⟨hlv, hla, -, -⟩ := hpost rfl
  have b1 : Below (ar', st1) := below_of ba s01 noOvf
  obtain ⟨-, hep, -, hmem2, -, -⟩ := loop1_spec b1.1 hlv hla h1
  have stmem : st1.mem = st.mem := s01.1.2.2.2.1
  have step : st1.epoch = st.epoch := s01.1.2.2.2.2.1
  refine ⟨by rw [hep.1, step], ?_⟩
  rw [hmem2, stmem, List.length_append, List.take_of_length_le (Nat.le_refl _),
    List.take_of_length_le (Nat.le_of_eq hlv), List.take_of_length_le (Nat.le_of_eq hla),
    memList_length _ _ _ hlv hla]

/-- What a slot-keeping iteration says about the step's memory writes: none, or the step does not
write (its kind), or it is a taken failure (`StepPrem.keep` / `failR` / `eff` then keep the reads'
memory). -/
def MemQ (stp : opt_verify.seg.SymStep) (cur : certcheck_mach.Cursor) (ev' : certcheck_mach.Ev)
    (st st' : MState) : Prop :=
  st'.epoch = st.epoch → st'.mem.val.length = st.mem.val.length →
    memW (alloc.vec.Vec.deref stp.writes).val = [] ∨
    (stp.kind ≠ .Stutter ∧ stp.kind ≠ .Join ∧ stp.kind ≠ .Float) ∨
    ∃ p, ev' = certcheck_mach.Ev.Fails cur.step p true

theorem memQ_of_kind {stp : opt_verify.seg.SymStep} {cur : certcheck_mach.Cursor}
    {ev' : certcheck_mach.Ev} {st st' : MState}
    (hk : stp.kind ≠ .Stutter ∧ stp.kind ≠ .Join ∧ stp.kind ≠ .Float) : MemQ stp cur ev' st st' :=
  fun _ _ => .inr (.inl hk)

theorem memQ_of_aw (R : Reads) {stp : opt_verify.seg.SymStep} {cur : certcheck_mach.Cursor}
    {ev' : certcheck_mach.Ev} {ar1 ar' : Arena} {st st1 st' : MState}
    (s1 : SlotStep st st1) (ba : Below (ar1, st1)) (noOvf : ar'.overflow = false)
    (hw : certcheck_mach.apply_writes ar1 st1 (alloc.vec.Vec.deref stp.writes) = ok (true, ar', st')) :
    MemQ stp cur ev' st st' := by
  intro he hl
  left
  obtain ⟨e1, l1⟩ := applyWrites_memLen R ba noOvf hw
  rcases s1 with ⟨e0, p0⟩ | l0
  · have := p0.length_le
    have : (memW (alloc.vec.Vec.deref stp.writes).val).length = 0 := by omega
    exact List.length_eq_zero_iff.mp this
  · rw [← he, e1] at l0; omega

theorem slotStep_refl_step {a b : Arena × MState} (s : Step a b) : SlotStep a.2 b.2 := slotStep_of_step s

/-- **One walk iteration's memory writes** (`MemQ`), by the same case split as `slotStep_iter`. -/
theorem memQ_iter (R : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp) (ba : Below (ar, st))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (noOvf : ar'.overflow = false) :
    MemQ stp cur ev' st st' := by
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
        intro _ _
        refine .inr (.inr ⟨p, ?_⟩)
        rw [← hev]
        try simp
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
          have o1 : ar1.overflow = false := by
            cases e1 : ar1.overflow
            · rfl
            · have := (applyWrites_grows R hw).2 e1; rw [noOvf] at this; cases this
          exact memQ_of_aw R (slotStep_of_step s1.1) (below_of ba s1 o1) noOvf hw
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        obtain rfl : b = true := by assumption
        exact memQ_of_aw R (SlotStep.refl _) ba noOvf hw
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
      exact memQ_of_aw R (SlotStep.refl _) ba noOvf hw
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_3 op imm args hk => exact memQ_of_kind (by simp [hk])
  case h_4 k ro ke rm hk => exact memQ_of_kind (by simp [hk])
  case h_5 cond th el hk => exact memQ_of_kind (by simp [hk])
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact memQ_of_aw R (SlotStep.refl _) ba noOvf hw
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_7 hk => exact memQ_of_kind (by simp [hk])

/-- **`SLOT-MEM-SAME` along the target walk from its own step premises**: no `mAt` / `words`.
A slot-keeping iteration writes no memory (`memQ_iter`), so `StepPrem.eff` (with no memory
writes), `keep` (a step that does not write) or `failR` (a taken failure) keeps the reads' memory.
`coh` is `walk_coh_all`'s conclusion (every point of the run). -/
theorem slotMemSame_stepPrem (s : opt_verify.seg.Segment) (choices : Slice U32)
    (xs : Nat → BeamcProofs.RouteB.Checker.Walk.WState)
    (Zn : Nat → BeamcProofs.CertCheck.Region.Zones) (R : Nat → Reads)
    (H : Nat → BeamcProofs.Sim.HeapView) (P : Nat → Nat → Option (BitVec 64))
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} (lits : certcheck_word.Lits) (i : Nat)
    (iter : ∀ j < i, BeamcProofs.RouteB.Checker.Walk.Iter s choices (xs j) (xs (j + 1)))
    (prem : ∀ j < i, ∃ stp, BeamcProofs.RouteB.Checker.Walk.StepPrem (Zn j) (Zn (j + 1)) (R j)
      (R (j + 1)) (H j) (H (j + 1)) (P j) (P (j + 1)) lits s (xs j) (xs (j + 1)) stp)
    (coh : ∀ j ≤ i, CohAt (Zn j) (R j) (H j) cm (P j) lits
      (BeamcProofs.RouteB.Checker.Walk.pair (xs j))) :
    SlotMemSame R (fun j => (xs j).2.1) i := by
  intro j hj hs
  obtain ⟨stp, p⟩ := prem j hj
  have h := iter j hj
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running h
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at h
  rw [hr] at h
  obtain ⟨ba, -, -, -, E, ρ, φ, hc, -⟩ := coh j (by omega)
  obtain ⟨-, -, -, -, E', ρ', φ', hc', -⟩ := coh (j + 1) (by omega)
  have q := memQ_iter (R j) s choices stp h p.hstp ba p.nobad hc'.noOvf
  unfold slotOf at hs
  simp only [Prod.mk.injEq] at hs
  rcases q (UScalar.eq_of_val_eq hs.1) hs.2 with hw | hk | ⟨pf, hf⟩
  · obtain ⟨vs, hvl, -, hm⟩ := (p.eff _ _ E ρ φ hc).mem ρ hc.pv
    rw [hm, hw]
    simp
  · rw [p.keep hk]
  · rw [p.failR pf hf]

end BeamcProofs.CertCheck.SlotStep

namespace BeamcProofs.RouteB.Checker.Walk
open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.CertCheck.EvalStable (MachTree)
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {lits : certcheck_word.Lits}

/-- **`walk_coh` at every point** (its induction, exposed): the coherent valuation exists at each
state of the run, not only the last. -/
theorem walk_coh_all (s : opt_verify.seg.Segment) (choices : Slice U32) (xs : Nat → WState)
    (Zn : Nat → BeamcProofs.CertCheck.Region.Zones) (R : Nat → Reads)
    (H : Nat → BeamcProofs.Sim.HeapView) (P : Nat → Nat → Option (BitVec 64))
    (lits : certcheck_word.Lits)
    (i : Nat)
    (iter : ∀ j < i, Iter s choices (xs j) (xs (j + 1)))
    (prem : ∀ j < i, ∃ stp, StepPrem (Zn j) (Zn (j + 1)) (R j) (R (j + 1)) (H j) (H (j + 1)) (P j) (P (j + 1)) lits s
      (xs j) (xs (j + 1)) stp)
    (faEnd : Facts (xs i).1)
    (start : CohAt (Zn 0) (R 0) (H 0) cm (P 0) lits (pair (xs 0))) :
    ∀ j ≤ i, CohAt (Zn j) (R j) (H j) cm (P j) lits (pair (xs j)) := by
  -- every state's bookkeeping: the start's, then `STATE-IN-ARENA` after each step
  have bel : ∀ j ≤ i, Below (pair (xs j)) := by
    intro j hj
    cases j with
    | zero => exact start.1
    | succ j => obtain ⟨_, p⟩ := prem j (by omega); exact p.sia.1
  -- the arena only grows from any step to the end
  have grow : ∀ d j, j + d = i → Grow (pair (xs j)) (pair (xs i)) := by
    intro d
    induction d with
    | zero => intro j hj; subst hj; exact ⟨List.prefix_refl _, id⟩
    | succ d ih =>
      intro j hj
      obtain ⟨_, p⟩ := prem j (by omega)
      exact grow_trans (grow_iter (iter j (by omega)) p (bel j (by omega))) (ih (j + 1) (by omega))
  have fa : ∀ j ≤ i, Facts (xs j).1 := fun j hj => facts_back' (grow (i - j) j (by omega)) faEnd
  -- the coherent valuation, step by step
  have main : ∀ j ≤ i, CohAt (Zn j) (R j) (H j) cm (P j) lits (pair (xs j)) := by
    intro j
    induction j with
    | zero => intro _; exact start
    | succ j ih =>
      intro hj
      obtain ⟨_, p⟩ := prem j (by omega)
      exact cohAt_iter (iter j (by omega)) p (fa (j + 1) hj) (ih (by omega))
  exact main

end BeamcProofs.RouteB.Checker.Walk
