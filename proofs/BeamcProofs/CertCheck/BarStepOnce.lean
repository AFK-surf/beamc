import BeamcProofs.CertCheck.CutEndLabel
import BeamcProofs.CertCheck.EventBarrier

/-! # BAR-STEP-ONCE: a walk passes a barrier step once (LV, for BAR-RES-NEW)

At a `Barrier` event of the tgt walk, the event's step is not yet among the walk record's passed
barriers (`ps.bars`), so the paired results of that step are pending (`PendPin.Pend`). The walk's
cursor only moves forward: `check_segment`'s step shapes (`SegFwd`, rule 1's `listed_ok`: an `End`
has no successor, a `Branch`'s arms and every other step's `next` are later steps) make every arm
run's later steps larger (`armRun_tail_gt`), a walk iteration moves the cursor along the run
(`iter_cursor`), and an accepted barrier moves it to the step's `next` (`tgtEvent_cur`). Every
passed barrier's step stays below the cursor (`BarsBelow`), and an event's barrier sits at the
cursor (`RunInv`).

Named premise: `SegFwd` (rule 1, `check_mach_listed`'s `check_segment`; owner of rule 1's
`listed_ok`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarStepOnce

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArmsReach
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutEndLabel

/-- **`check_segment`'s forward successors** (rule 1, `fwd`): a `Branch`'s arms and the successor
of every plain or float step are later steps. -/
def SegFwd (s : opt_verify.seg.Segment) : Prop :=
  ∀ (i : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[i]? = some stp →
    ((Plain stp.kind ∨ stp.kind = opt_verify.seg.StepKind.Float) → i < stp.next.val) ∧
    ∀ (c th el : Std.U32), stp.kind = opt_verify.seg.StepKind.Branch c th el → i < th.val ∧ i < el.val

/-- Every step of an arm run is at or after its start. -/
theorem armRun_ge {s : opt_verify.seg.Segment} (sf : SegFwd s) {st : Nat} {arms : List Std.U32}
    {tr : List (Nat × Nat)} (r : ArmRun s st arms tr) : ∀ p ∈ tr, st ≤ p.1 := by
  induction r with
  | stop hs hk => intro p hp; simp at hp; subst hp; exact le_refl _
  | fail hs hk hf => intro p hp; simp at hp; subst hp; exact le_refl _
  | pass hs hk hf r ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_refl _
    · exact le_of_lt (lt_of_lt_of_le ((sf _ _ hs).1 (.inr hk)) (ih p hp))
  | float hs hk hf r ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_refl _
    · exact le_of_lt (lt_of_lt_of_le ((sf _ _ hs).1 (.inr hk)) (ih p hp))
  | branch hs hk ha r ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_refl _
    · have h2 := (sf _ _ hs).2 _ _ _ hk
      refine le_of_lt (lt_of_lt_of_le ?_ (ih p hp))
      split <;> simp [h2.1, h2.2]
  | plain hs hk r ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_refl _
    · exact le_of_lt (lt_of_lt_of_le ((sf _ _ hs).1 (.inl hk)) (ih p hp))

/-- The steps after an arm run's first are later than its start. -/
theorem armRun_tail_gt {s : opt_verify.seg.Segment} (sf : SegFwd s) {st : Nat} {arms : List Std.U32}
    {q : Nat × Nat} {t : List (Nat × Nat)} (r : ArmRun s st arms (q :: t)) : ∀ p ∈ t, st < p.1 := by
  cases r with
  | stop => intro p hp; cases hp
  | fail => intro p hp; cases hp
  | pass hs hk hf r =>
    exact fun p hp => lt_of_lt_of_le ((sf _ _ hs).1 (.inr hk)) (armRun_ge sf r p hp)
  | float hs hk hf r =>
    exact fun p hp => lt_of_lt_of_le ((sf _ _ hs).1 (.inr hk)) (armRun_ge sf r p hp)
  | branch hs hk ha r =>
    intro p hp
    have h2 := (sf _ _ hs).2 _ _ _ hk
    refine lt_of_lt_of_le ?_ (armRun_ge sf r p hp)
    split <;> simp [h2.1, h2.2]
  | plain hs hk r =>
    exact fun p hp => lt_of_lt_of_le ((sf _ _ hs).1 (.inl hk)) (armRun_ge sf r p hp)

/-- A run starting at `st'` inside the tail of a run from `st` starts later. -/
theorem lt_of_tail {s : opt_verify.seg.Segment} (sf : SegFwd s) {st st' : Nat}
    {arms arms' : List Std.U32} {q : Nat × Nat} {t : List (Nat × Nat)}
    (r : ArmRun s st arms (q :: t)) (r' : ArmRun s st' arms' t) : st < st' := by
  obtain ⟨c, t', rfl⟩ := r'.head
  exact armRun_tail_gt sf r (st', c) (List.mem_cons_self ..)

theorem u32_le_none (x : Std.U32) : x.val ≤ ssa_sym.sym.NONE.val := by
  rw [BeamcProofs.CertCheck.Coh.none_val]
  have := x.hmax
  simp at this
  omega

/-- **`tgt_event`'s passed barriers**: an accepted event adds at most its own barrier. -/
theorem tgtEvent_bars {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∀ b ∈ ps1.bars.val, b ∈ ps.bars.val ∨ ∃ step op imm args, ev = .Barrier step op imm args ∧
      b.step = step := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as ⟨v, v1, l, v2, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, i8r, v6, v7', v8', v9g, vals⟩ with h0
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar3, st1, cur1⟩
    change (if b = true then _ else _) = _ at h
    split at h
    · peel_bind h
      peel_bind h as ⟨st3, l1, gce⟩
      peel_bind h as v11 with hpush
      ok_inj h
      obtain ⟨-, -, -, rfl, -⟩ := h
      obtain ⟨hb3, -⟩ := BeamcProofs.CertCheck.EventBarrier.loop0_ps h0
      dsimp only at hb3
      have hv11 := BeamcProofs.Ssa.push_ok _ _ _ hpush
      intro bb hb
      have hm : bb ∈ v11.val := hb
      rw [hv11, hb3] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact .inl hm
      · simp only [List.mem_singleton] at hm
        exact .inr ⟨step, op, imm, args, rfl, by rw [hm]⟩
    · ok_inj h
      exact absurd h.1.1 (by unfold certcheck.CC_SYNC opt_verify.VALID; decide)
  | Branch step cond taken =>
    simp only at h
    peel_bind h
    peel_bind h
    ok_inj h
    obtain ⟨-, -, -, rfl, -⟩ := h
    exact fun b hb => .inl hb
  | Fails step fails failed =>
    simp only at h
    peel_bind h
    peel_bind h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h
      exact absurd h.1.1 (by unfold certcheck.CC_END opt_verify.VALID; decide)
    · ok_inj h
      obtain ⟨-, -, -, rfl, -⟩ := h
      exact fun b hb => .inl hb
  | Gc _ =>
    simp only at h
    peel_bind h
    peel_bind h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h
      obtain ⟨-, -, -, rfl, -⟩ := h
      exact fun b hb => .inl hb
    · peel_bind h
      ok_inj h
      obtain ⟨-, -, -, rfl, -⟩ := h
      exact fun b hb => .inl hb
  | End _ e =>
    simp only at h; ok_inj h; simp at h
  | Bad x =>
    simp only at h; ok_inj h
    obtain ⟨-, -, -, rfl, -⟩ := h
    exact fun b hb => .inl hb

/-- **The walk invariant**: every passed barrier's step is below the cursor (at a state that is not
a rejection), and a state stopped at a barrier stopped at a plain step. -/
def BarsBelow (s : opt_verify.seg.Segment) (y : BeamcProofs.RouteB.Checker.Walk.WState)
    (ps : certcheck_mach.path_check.P) : Prop :=
  ((y.2.2.2.2 = false → ∀ k, y.2.2.2.1 ≠ .Bad k) →
    ∀ b ∈ ps.bars.val, b.step.val < y.2.2.1.step.val) ∧
  (y.2.2.2.2 = false → ∀ step op imm a, y.2.2.2.1 = .Barrier step op imm a →
    ∃ stp, s.steps.val[y.2.2.1.step.val]? = some stp ∧ Plain stp.kind)

set_option maxHeartbeats 1000000 in
theorem barsBelow_walk {s : opt_verify.seg.Segment} (sf : SegFwd s) {ch : Slice Std.U32}
    {tr : List (Nat × Nat)} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P}
    (w : WalkRun s ch x0 ps0 n y ps) (h0 : x0.2.2.2.2 = true) (c0 : CurRun s ch x0.2.2.1 tr)
    (hb0 : ps0.bars.val = []) : BarsBelow s y ps := by
  induction w with
  | refl =>
    unfold BarsBelow
    refine ⟨fun _ b hb => by rw [hb0] at hb; simp at hb, fun h => by rw [h0] at h; cases h⟩
  | @iter n y z ps w' hit ih =>
    have I := runInv_walk w' h0 c0
    have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hit
    unfold BarsBelow at ih ⊢
    have old := ih.1 (fun h => by rw [hr] at h; cases h)
    obtain ⟨ar, st, cur, ev, run⟩ := y
    obtain ⟨ar', st', cur', ev', run'⟩ := z
    simp only at hr old
    subst hr
    unfold BeamcProofs.RouteB.Checker.Walk.Iter at hit
    simp only at hit
    rcases I.1 rfl with run0 | hn
    swap
    · have e := body_none hn hit
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      exact ⟨fun hz => absurd rfl (hz rfl _), fun _ _ _ _ _ he => by cases he⟩
    by_cases hbad : run' = false ∧ ∃ k, ev' = .Bad k
    · obtain ⟨rfl, k, rfl⟩ := hbad
      exact ⟨fun hz => absurd rfl (hz rfl k), fun _ _ _ _ _ he => by cases he⟩
    have nb : run' = false → ∀ k, ev' ≠ .Bad k := fun hf k he => hbad ⟨hf, k, he⟩
    have le : cur.step.val ≤ cur'.step.val := by
      obtain ⟨c, tr', hd, hcase⟩ := iter_cursor hit nb run0
      unfold CurRun at run0
      rw [hd] at run0
      rcases hcase with ⟨-, cr⟩ | ⟨-, -, cr | ⟨-, hnone⟩⟩ | ⟨-, rfl, -⟩
      · unfold CurRun at cr; exact le_of_lt (lt_of_tail sf run0 cr)
      · unfold CurRun at cr; exact le_of_lt (lt_of_tail sf run0 cr)
      · rw [hnone]; exact u32_le_none _
      · exact le_refl _
    refine ⟨fun _ b hb => lt_of_lt_of_le (old b hb) le, fun hf step op imm a he => ?_⟩
    subst hf
    subst he
    obtain ⟨-, rfl, stp0, hs, hpl⟩ := body_barrier hit rfl
    exact ⟨stp0, hs, hpl⟩
  | @event n ar st cur ev ps ar2 st2 ps1 cur2 w' ht ih =>
    unfold BarsBelow at ih ⊢
    refine ⟨fun _ b hb => ?_, fun h => by cases h⟩
    show b.step.val < cur2.step.val
    have I := runInv_walk w' h0 c0
    obtain ⟨hbar, hkeep⟩ := tgtEvent_cur ht
    rcases I.2 rfl with ⟨k, hev, hk⟩ | ⟨hmv, -⟩ | ⟨op, imm, a, stp, hev, hs, -⟩ | ⟨r, hev, -⟩
    · simp only at hev
      subst hev
      unfold certcheck_mach.path_check.tgt_event at ht
      simp only at ht
      ok_inj ht
      exact absurd ht.1.1 hk
    · simp only at hmv
      have nb : (false = false → ∀ k, ev ≠ .Bad k) := fun _ k he => by
        rcases hmv with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> rw [he] at h' <;> cases h'
      have nbar : ∀ step op imm args, ev ≠ .Barrier step op imm args := fun _ _ _ _ he => by
        rcases hmv with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> rw [he] at h' <;> cases h'
      rw [hkeep nbar]
      rcases tgtEvent_bars ht b hb with hb' | ⟨_, _, _, _, he, -⟩
      · exact ih.1 nb b hb'
      · exact absurd he (nbar _ _ _ _)
    · simp only at hev hs
      obtain ⟨stp', hs', rfl⟩ := hbar _ _ _ _ hev
      rw [hs] at hs'
      cases hs'
      obtain ⟨stp1, hs1, hpl⟩ := ih.2 rfl _ _ _ _ hev
      rw [hs] at hs1
      cases hs1
      have hlt : cur.step.val < stp.next.val := ((sf _ _ hs).1 (.inl hpl))
      show b.step.val < stp.next.val
      rcases tgtEvent_bars ht b hb with hb' | ⟨step, _, _, _, he, hbs⟩
      · have nb : (false = false → ∀ k, ev ≠ .Bad k) := fun _ k he' => by rw [hev] at he'; cases he'
        exact lt_trans (ih.1 nb b hb') hlt
      · rw [hev] at he
        simp only [certcheck_mach.Ev.Barrier.injEq] at he
        rw [hbs, ← he.1]
        exact hlt
    · simp only at hev
      subst hev
      unfold certcheck_mach.path_check.tgt_event at ht
      simp only at ht
      ok_inj ht
      simp at ht

/-- **BAR-STEP-ONCE** at a barrier event of a walk from a running start with no passed barrier. -/
theorem barStep_once {s : opt_verify.seg.Segment} (sf : SegFwd s) {ch : Slice Std.U32}
    {tr : List (Nat × Nat)} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {step op : Std.U32}
    {imm : alloc.vec.Vec Std.U64} {a : alloc.vec.Vec Std.U32} {ps : certcheck_mach.path_check.P}
    (w : WalkRun s ch x0 ps0 n (ar, st, cur, .Barrier step op imm a, false) ps)
    (h0 : x0.2.2.2.2 = true) (c0 : CurRun s ch x0.2.2.1 tr) (hb0 : ps0.bars.val = []) :
    ∀ b ∈ ps.bars.val, b.step ≠ step := by
  have B := barsBelow_walk sf w h0 c0 hb0
  have I := runInv_walk w h0 c0
  rcases I.2 rfl with ⟨k, hev, -⟩ | ⟨hmv, -⟩ | ⟨op', imm', a', stp, hev, -, -⟩ | ⟨r, hev, -⟩
  · cases hev
  · rcases hmv with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
  · simp only [certcheck_mach.Ev.Barrier.injEq] at hev
    intro b hb hbs
    have := B.1 (fun _ k he => by cases he) b hb
    simp only at this
    rw [hbs, hev.1] at this
    exact lt_irrefl _ this
  · cases hev

end BeamcProofs.CertCheck.BarStepOnce
