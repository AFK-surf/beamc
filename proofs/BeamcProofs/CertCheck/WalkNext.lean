import BeamcProofs.CertCheck.CutInvStep

/-!
# An accepted path's walk goes on from every running state (K2, CUT-P-GUARD)

`TgtAt … i y` puts the running walk state `y` at index `i` of path `pi`'s run; the path was accepted
(`Accepted`), so its walk ends at its `End` event (`path_loop1_walk`). The walk is a function of its
inputs, so `y` is on that run and the walk takes a step from it:

* `walkRun_det`: a running state at an index is the run's only one;
* `tgtAt_next`: from `y` there is an iteration, and no `Bad` event (`Fine`);
* `iter_writes`: at an infallible `Float` step, that iteration accepted the step's writes
  (`apply_writes`), what `GuardStore.storeZone_of_store` asks.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.WalkNext

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker.Walk (WState Iter)

variable {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : SmfCtx} {x0 : WState}
  {ps0 : certcheck_mach.path_check.P} {q0 : SmfState}

/-- An iteration's result is a function of the state. -/
theorem iter_det {y z z' : WState} (h : Iter s choices y z) (h' : Iter s choices y z') : z = z' := by
  have e := Result.ok_injective (h.symm.trans h')
  simpa using e

/-- **One running state per index.** -/
theorem walkRun_det (h0 : x0.2.2.2.2 = true) : ∀ {n : Nat} {y y' : WState}
    {ps ps' : certcheck_mach.path_check.P} {q q' : SmfState},
    WalkRun s choices cfg x0 ps0 q0 n y ps q →
    WalkRun s choices cfg x0 ps0 q0 n y' ps' q' →
    y.2.2.2.2 = true → y'.2.2.2.2 = true → y = y' ∧ ps = ps' ∧ q = q' := by
  intro n
  induction n with
  | zero =>
    intro y y' ps ps' q q' h h' _ _
    obtain ⟨rfl, rfl, rfl⟩ := WalkRun.zero h h0
    obtain ⟨rfl, rfl, rfl⟩ := WalkRun.zero h' h0
    exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    intro y y' ps ps' q q' h h' hr hr'
    rcases WalkRun.succ_inv h0 h with
        ⟨u, hu, iu⟩ | ⟨u, ar, st, cur, ev, qs, qu, hu, iu, a2, s2, s3, c2, te, hs, rfl⟩ <;>
      rcases WalkRun.succ_inv h0 h' with
        ⟨v, hv, iv⟩ | ⟨v, ar', st', cur', ev', qs', qv, hv, iv, a2', s2', s3', c2', te', hs', rfl⟩ <;>
      obtain ⟨rfl, rfl, rfl⟩ := ih hu hv (iter_running iu) (iter_running iv)
    · exact ⟨iter_det iu iv, rfl, rfl⟩
    · have e := iter_det iu iv
      rw [e] at hr; cases hr
    · have e := iter_det iu iv
      rw [← e] at hr'; cases hr'
    · have e := iter_det iu iv
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
      have e2 := Result.ok_injective (te.symm.trans te')
      simp only [Prod.mk.injEq] at e2
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := e2
      obtain ⟨rfl, rfl⟩ := smfStep.det hs hs'
      exact ⟨rfl, rfl, rfl⟩

/-- **What an accepted walk's iteration may end in**: a running state, or an event that is not
`Bad`. -/
def Fine (z : WState) : Prop :=
  z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 ≠ certcheck_mach.Ev.Bad k ∨ k = opt_verify.VALID

/-- An event the walk restarts after is no `Bad` one (but `Bad VALID`, which no step makes). -/
theorem fine_of_event {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st2 : certcheck_mach.MState}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) : Fine (ar, st, cur, ev, false) := by
  right
  intro k
  by_cases e : ev = certcheck_mach.Ev.Bad k
  · right
    subst e
    unfold certcheck_mach.path_check.tgt_event at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact h.1.1
  · exact .inl e

/-- Below a running state's index the run has running states that go on finely. -/
theorem walkRun_pick (h0 : x0.2.2.2.2 = true) : ∀ {n : Nat} {y : WState}
    {ps : certcheck_mach.path_check.P} {q : SmfState}, WalkRun s choices cfg x0 ps0 q0 n y ps q → y.2.2.2.2 = true →
    ∀ i < n, ∃ u qs qu z, WalkRun s choices cfg x0 ps0 q0 i u qs qu ∧ u.2.2.2.2 = true ∧ Iter s choices u z ∧
      Fine z := by
  intro n
  induction n with
  | zero => intro y ps q _ _ i hi; omega
  | succ n ih =>
    intro y ps q h hr i hi
    rcases WalkRun.succ_inv h0 h with ⟨u, hu, iu⟩ | ⟨u, ar, st, cur, ev, qs, qu, hu, iu, a2, s2, s3, c2, te, -⟩
    · by_cases e : i = n
      · subst e; exact ⟨u, _, _, _, hu, iter_running iu, iu, .inl hr⟩
      · exact ih hu (iter_running iu) i (by omega)
    · by_cases e : i = n
      · subst e; exact ⟨u, _, _, _, hu, iter_running iu, iu, fine_of_event te⟩
      · exact ih hu (iter_running iu) i (by omega)

/-- **From every running state of a run that reaches the `End` event, the walk goes on.** -/
theorem walkRun_next (h0 : x0.2.2.2.2 = true) {m i : Nat}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {stp : Std.U32} {e : opt_verify.seg.SegEnd} {ps ps' : certcheck_mach.path_check.P} {q q' : SmfState} {y : WState}
    (hend : WalkRun s choices cfg x0 ps0 q0 m (ar, st, cur, certcheck_mach.Ev.End stp e, false) ps' q')
    (hy : WalkRun s choices cfg x0 ps0 q0 i y ps q) (hr : y.2.2.2.2 = true) :
    ∃ z, Iter s choices y z ∧ Fine z := by
  obtain ⟨n, u, rfl, hu, iu⟩ := WalkRun.stopped_inv h0 hend rfl
  have ru := iter_running iu
  have fine : Fine (ar, st, cur, certcheck_mach.Ev.End stp e, false) :=
    .inr fun k => .inl (by simp)
  rcases Nat.lt_trichotomy i n with hi | rfl | hi
  · obtain ⟨v, qs, qu, z, hv, rv, iv, fz⟩ := walkRun_pick h0 hu ru i hi
    obtain ⟨rfl, -⟩ := walkRun_det h0 hy hv hr rv
    exact ⟨z, iv, fz⟩
  · obtain ⟨rfl, -⟩ := walkRun_det h0 hy hu hr ru
    exact ⟨_, iu, fine⟩
  · exfalso
    -- the run to `y` passes index `n + 1` in a running state, but the walk ended there
    have key : ∀ {w : WState} {qs : certcheck_mach.path_check.P} {qu : SmfState},
        WalkRun s choices cfg x0 ps0 q0 (n + 1) w qs qu → w.2.2.2.2 = true → False := by
      intro w qs qu hw rw'
      rcases WalkRun.succ_inv h0 hw with
        ⟨v, hv, iv⟩ | ⟨v, ar', st', cur', ev', qs', qu', hv, iv, a2, s2, s3, c2, te, -⟩ <;>
        obtain ⟨rfl, -⟩ := walkRun_det h0 hv hu (iter_running iv) ru
      · have e := iter_det iv iu
        rw [e] at rw'; cases rw'
      · have e := iter_det iv iu
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
        unfold certcheck_mach.path_check.tgt_event at te
        simp at te
    by_cases e : i = n + 1
    · subst e; exact key hy hr
    · obtain ⟨v, qs, qu, z, hv, rv, -, -⟩ := walkRun_pick h0 hy hr (n + 1) (by omega)
      exact key hv rv

variable {World : Type}

/-- **An accepted path goes on from its running walk state at index `i`.** -/
theorem tgtAt_next {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (acc : Accepted X pi ci ar0 w0) {i : Nat}
    {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (h : TgtAt X pi ci ar0 w0 i y psT lits) (hr : y.2.2.2.2 = true) :
    ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) (z : WState),
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y z ∧
        Fine z := by
  obtain ⟨ar', w', hp, -⟩ := acc
  obtain ⟨hpc, hpx, hs, hk, ar4, w1, st, stM, env, rd, lits1, bf, ar3, br, ar5, w2, st3, ps, cur, sp, ar4s, st2s, ps0, tend, mem, heap, heap0, room, ar7, fo, ar8, ps1, w3, tr, al, hst, hal, hsm, hsp, hasp, ⟨smf0, hsmf0, hloop⟩, -, -, -, hbf, hbr, htr, -⟩ :=
    path_valid_start hp
  obtain ⟨n, stp, e, qE, -, hend⟩ := path_loop1_walk hloop
  obtain ⟨_, _, _, w1', ar3', st', stM', env', rd', ar4', br', bf', tr', sp', ar4s', st2s', ps0', al', smf0', q0', hst', hal', hbr', htr', hsm', hbf', hsp', hasp', hsmf0', hw⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := startRun_det hst hst'
  obtain rfl := AliveRun.det hal hal'
  have e1 := Result.ok_injective (hbr.symm.trans hbr')
  simp only [Prod.mk.injEq, Option.some.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain rfl := Result.ok_injective (htr.symm.trans htr')
  obtain rfl := Result.ok_injective (hsm.symm.trans hsm')
  obtain rfl := Result.ok_injective (hbf.symm.trans hbf')
  obtain rfl := Result.ok_injective (hsp.symm.trans hsp')
  have easp := Result.ok_injective (hasp.symm.trans hasp')
  simp only [Prod.mk.injEq] at easp
  obtain ⟨rfl, rfl, rfl⟩ := easp
  obtain rfl := Result.ok_injective (hsmf0.symm.trans hsmf0')
  obtain ⟨z, iz, fz⟩ := walkRun_next rfl hend hw hr
  exact ⟨hpc, hs, z, iz, fz⟩

/-- **At an infallible `Float` step the iteration accepted the step's writes.** -/
theorem iter_writes {y z : WState} {stp : opt_verify.seg.SymStep} (h : Iter s choices y z)
    (fz : Fine z) (hr : y.2.2.2.2 = true) (hs : s.steps.val[y.2.2.1.step.val]? = some stp)
    (hk : stp.kind = .Float) (hf : stp.fails = ssa_sym.sym.NONE) :
    certcheck_mach.apply_writes y.1 y.2.1 (alloc.vec.Vec.deref stp.writes) =
      ok (true, z.1, z.2.1) := by
  obtain ⟨ar, st, cur, ev, run⟩ := y
  obtain ⟨ar', st', cur', ev', run'⟩ := z
  dsimp only at hr hs ⊢
  subst hr
  have bad : ∀ {k : Std.U8}, ev' = certcheck_mach.Ev.Bad k → run' = false →
      k ≠ opt_verify.VALID → False := by
    intro k e1 e2 hk
    rcases fz with h | h
    · rw [show run' = true from h] at e2; cases e2
    · rcases h k with h | h
      · exact h e1
      · exact hk h
  unfold Iter at h
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact (bad e.2.2.2.1.symm e.2.2.2.2.symm (by unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide)).elim
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact (bad e.2.2.2.1.symm e.2.2.2.2.symm (by unfold certcheck_mach.CM_SEGMENT opt_verify.VALID; decide)).elim
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨stp', hstp', h⟩ := (bind_eq_ok _ _ _).mp h
  have hs' := step_at hi2 hstp'
  obtain rfl : stp = stp' := Option.some.inj (hs.symm.trans hs')
  rw [hk] at h
  have hb : (stp.fails != ssa_sym.sym.NONE) = false := by simp [hf]
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true =>
    have e := Result.ok_injective h
    simp only [↓reduceIte, ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact hw
  | false =>
    have e := Result.ok_injective h
    simp only [Bool.false_eq_true, ↓reduceIte, ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact (bad e.2.2.2.1.symm e.2.2.2.2.symm (by unfold certcheck_mach.CM_ALIAS opt_verify.VALID; decide)).elim

end BeamcProofs.CertCheck.WalkNext
