import BeamcProofs.CertCheck.CutEndLabel
import BeamcProofs.CertCheck.EventBarrier
import BeamcProofs.CertCheck.SegCheckSound

/-! # BAR-STEP-ONCE: a walk passes a barrier step once (LV, for BAR-RES-NEW)

At a `Barrier` event of the tgt walk, the event's step is not yet among the walk record's passed
barriers (`ps.bars`), so the paired results of that step are pending (`PendPin.Pend`). The walk's
cursor only moves forward: `check_segment`'s step shapes (`SegFwd`, rule 1's `listed_ok`: an `End`
has no successor, a `Branch`'s arms and every other step's `next` are later steps) make every arm
run's later steps larger (`armRun_tail_gt`), a walk iteration moves the cursor along the run
(`iter_cursor`), and an accepted barrier moves it to the step's `next` (`tgtEvent_cur`). Every
passed barrier's step stays below the cursor (`BarsBelow`), and an event's barrier sits at the
cursor (`RunInv`).

`SegFwd` (rule 1's `fwd`) comes from `check_segment`'s acceptance: `segFwd_of_check_segment`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarStepOnce

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArmsReach
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutEndLabel
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)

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
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, v11a, vmv, vps, vsd, vals⟩ with h0
    obtain ⟨hb3, -⟩ := BeamcProofs.CertCheck.EventBarrier.loop0_ps h0
    dsimp only at hb3
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as prev
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar3, st1, cur1⟩
    have fin : ∀ {v11 : alloc.vec.Vec certcheck_mach.path_check.Bar} {e : Std.U32},
        alloc.vec.Vec.push v3 ({ step, op, imm, args, results := res, epoch := e } :
          certcheck_mach.path_check.Bar) = ok v11 →
        ∀ bb ∈ v11.val, bb ∈ ps.bars.val ∨ ∃ step' op' imm' args',
          certcheck_mach.Ev.Barrier step op imm args = .Barrier step' op' imm' args' ∧ bb.step = step' := by
      intro v11 e hpush bb hm
      rw [BeamcProofs.Ssa.push_ok _ _ _ hpush, hb3] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact .inl hm
      · simp only [List.mem_singleton] at hm
        exact .inr ⟨step, op, imm, args, rfl, by rw [hm]⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h
      peel_bind h
      peel_bind h as b1
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h as v11 with hpush
        peel_bind h as ps1' with hrm
        peel_bind h as ⟨ar4, st3, ps2'⟩ with hap
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, -, rfl, -⟩ := e
        have hbars_eq : ps2'.bars = v11 := by
          have h1 : ps2'.bars = ps1'.bars := by
            unfold certcheck_mach.path_check.apply_src_projs at hap
            obtain ⟨⟨_, _, _⟩, -, hap⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hap
            have e' := Result.ok_injective hap
            simp only [Prod.mk.injEq] at e'; obtain ⟨-, -, rfl⟩ := e'; rfl
          have h2 : ps1'.bars = v11 := by
            obtain ⟨out, hout⟩ := BeamcProofs.CertCheck.EventBarrier.remap_src_projs_eq hrm
            rw [hout]
          exact h1.trans h2
        rw [hbars_eq]
        exact fin hpush
      · peel_bind h
        peel_bind h
        peel_bind h
        peel_bind h as v11 with hpush
        peel_bind h as ps1' with hrm
        peel_bind h as ⟨ar4, st3, ps2'⟩ with hap
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, -, rfl, -⟩ := e
        have hbars_eq : ps2'.bars = v11 := by
          have h1 : ps2'.bars = ps1'.bars := by
            unfold certcheck_mach.path_check.apply_src_projs at hap
            obtain ⟨⟨_, _, _⟩, -, hap⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hap
            have e' := Result.ok_injective hap
            simp only [Prod.mk.injEq] at e'; obtain ⟨-, -, rfl⟩ := e'; rfl
          have h2 : ps1'.bars = v11 := by
            obtain ⟨out, hout⟩ := BeamcProofs.CertCheck.EventBarrier.remap_src_projs_eq hrm
            rw [hout]
          exact h1.trans h2
        rw [hbars_eq]
        exact fin hpush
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
    try simp only at h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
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


/-! ## `SegFwd` from acceptance (Fable P2 on #1986) -/

/-- `fwd t i n` accepts only a later index. -/
theorem fwd_lt {t : Std.U32} {i n : Std.Usize} (h : opt_verify.seg.fwd t i n = ok true) :
    i.val < t.val := by
  unfold opt_verify.seg.fwd at h
  split at h
  · obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 : i1 = UScalar.cast .Usize t := (Result.ok_injective hi1).symm
    subst e1
    split at h
    · rename_i hgt
      have hcv : (UScalar.cast .Usize t).val = t.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have : i.val < (UScalar.cast .Usize t).val := by
        first | exact hgt | scalar_tac
      omega
    · cases Result.ok_injective h
  · cases Result.ok_injective h

/-- The forward condition of one step, as `SegFwd` states it. -/
def StepFwd (i : Nat) (stp : opt_verify.seg.SymStep) : Prop :=
  ((Plain stp.kind ∨ stp.kind = opt_verify.seg.StepKind.Float) → i < stp.next.val) ∧
    ∀ (c th el : Std.U32), stp.kind = opt_verify.seg.StepKind.Branch c th el → i < th.val ∧ i < el.val

/-- `check_segment_loop1.body`'s shape test (`ok2`), verbatim from the extraction. -/
def shapeOk (ss : opt_verify.seg.SymStep) (li : Std.U32) (i n : Std.Usize) (shape : Std.U8)
    (t e2 : Std.U32) : Result Bool :=
  if shape = 0#u8
  then
    if ss.next = opt_verify.seg.NONE
    then ok (li = 1#u32)
    else ok false
  else
    if shape = 1#u8
    then
      if ss.next = opt_verify.seg.NONE
      then
        if li = 0#u32
        then
          do
          let b ← opt_verify.seg.fwd t i n
          if b
          then opt_verify.seg.fwd e2 i n
          else ok false
        else ok false
      else ok false
    else if li = 0#u32
         then opt_verify.seg.fwd ss.next i n
         else ok false

/-- **`check_segment`'s shape test gives the step's forward condition.** -/
theorem stepFwd_of_shape {i n : Std.Usize} {li : Std.U32} {ss : opt_verify.seg.SymStep}
    {r : Std.U8 × Std.U32 × Std.U32}
    (hs : opt_verify.seg.step_shape ss.kind = ok r)
    (h2 : shapeOk ss li i n r.1 r.2.1 r.2.2 = ok true) : StepFwd i.val ss := by
  unfold opt_verify.seg.step_shape at hs
  refine ⟨fun hk => ?_, fun c th el hk => ?_⟩
  · have h3 : r = (2#u8, opt_verify.seg.NONE, opt_verify.seg.NONE) := by
      rcases hk with hk | hk
      · revert hs; cases hkk : ss.kind <;> simp_all [Plain] <;> intro hs <;> exact (Result.ok_injective hs).symm
      · rw [hk] at hs; exact (Result.ok_injective hs).symm
    subst h3
    unfold shapeOk at h2
    rw [if_neg (by decide), if_neg (by decide)] at h2
    split at h2
    · exact fwd_lt h2
    · cases Result.ok_injective h2
  · rw [hk] at hs
    have h3 := (Result.ok_injective hs).symm
    subst h3
    unfold shapeOk at h2
    dsimp only at h2
    rw [if_neg (show ¬ (1#u8 = 0#u8) by decide), if_pos rfl] at h2
    split at h2
    · split at h2
      · obtain ⟨b, hb, h2⟩ := (bind_eq_ok _ _ _).mp h2
        split at h2
        · rename_i hbt
          subst hbt
          exact ⟨fwd_lt hb, fwd_lt h2⟩
        · cases Result.ok_injective h2
      · cases Result.ok_injective h2
    · cases Result.ok_injective h2

set_option maxHeartbeats 1000000 in
/-- **`SegFwd` of an accepted segment** (rule 1's `fwd`, `check_segment`'s step loop; Fable P2 on
#1986): every step of a segment `check_segment` accepts meets the forward condition. -/
theorem segFwd_of_check_segment {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    (h : opt_verify.seg.check_segment ar s = ok true) : SegFwd s := by
  unfold opt_verify.seg.check_segment at h
  obtain ⟨listed, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ok1, listed1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only at h
  obtain ⟨ok2, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have hok2 : ok2 = true := by
    by_contra hn
    have : ok2 = false := by simpa using hn
    subst this
    exact absurd (BeamcProofs.CertCheck.SegCheckSound.loop2_false h) (by simp)
  subst hok2
  unfold opt_verify.seg.check_segment_loop1 at hl
  have main : ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
      StepFwd j stp := by
    refine loop_success
      (fun (y : Bool × Usize) => opt_verify.seg.check_segment_loop1.body ar s.steps
        (alloc.vec.Vec.len s.steps) listed1 y.1 y.2)
      (fun y => y.1 = true → ∀ (j : Nat) (stp : opt_verify.seg.SymStep), j < y.2.val →
        s.steps.val[j]? = some stp → StepFwd j stp)
      (fun b => b = true → ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
        StepFwd j stp)
      ?_ ?_ (ok1, 0#usize) true (fun _ j _ hj => by simp at hj) hl rfl
    · rintro ⟨okb, i⟩ y' hy hb
      try dsimp only at hy hb ⊢
      unfold opt_verify.seg.check_segment_loop1.body at hb
      by_cases hi : i < alloc.vec.Vec.len s.steps
      · rw [if_pos hi] at hb
        by_cases hok : okb = true
        · rw [if_pos hok] at hb
          obtain ⟨li, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨ss, hss, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨r, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
          try simp only at hb
          obtain ⟨o2, ho2, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨o3, ho3, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨o4, ho4, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have e := Result.ok_injective hb
          simp only [ControlFlow.cont.injEq] at e
          subst e
          obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hss
          have hi2v : i2.val = i.val + 1 := by
            have := UScalar.add_equiv i 1#usize
            rw [hi2] at this; simp at this; omega
          intro ho4t j stp hj hjs
          simp only at ho4t hj
          subst ho4t
          rw [hi2v] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hy hok j stp hj hjs
          · rw [List.getElem?_eq_getElem hlt] at hjs
            cases hjs
            have h3 : o3 = true := by
              by_contra hn; rw [if_neg hn] at ho4; exact hn (Result.ok_injective ho4)
            have h2 : o2 = true := by
              by_contra hn; rw [if_neg hn] at ho3; rw [← Result.ok_injective ho3] at h3
              exact hn h3
            subst h2
            exact stepFwd_of_shape hr ho2
        · rw [if_neg hok] at hb; cases Result.ok_injective hb
      · rw [if_neg hi] at hb; cases Result.ok_injective hb
    · rintro ⟨okb, i⟩ b hy hb
      try dsimp only at hy hb ⊢
      unfold opt_verify.seg.check_segment_loop1.body at hb
      by_cases hi : i < alloc.vec.Vec.len s.steps
      · rw [if_pos hi] at hb
        by_cases hok : okb = true
        · rw [if_pos hok] at hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          try simp only at hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          cases Result.ok_injective hb
        · rw [if_neg hok] at hb
          have e := Result.ok_injective hb
          simp only [ControlFlow.done.injEq] at e
          subst e
          intro ht; exact absurd ht hok
      · rw [if_neg hi] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro ht j stp hjs
        have hjl : j < s.steps.val.length := (List.getElem?_eq_some_iff.mp hjs).1
        have : ¬ i.val < (alloc.vec.Vec.len s.steps).val := hi
        simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
        exact hy ht j stp (by omega) hjs
  intro i stp hs
  exact main i stp hs

end BeamcProofs.CertCheck.BarStepOnce
