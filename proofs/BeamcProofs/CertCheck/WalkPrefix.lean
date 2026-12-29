import BeamcProofs.CertCheck.CutTrace
import BeamcProofs.CertCheck.Walk
import BeamcProofs.CertCheck.BarrierRow

/-!
# The target walk only grows the arena

`iter_grows_v`: `Walk.iter_grows` with the no-`Bad` premise weakened to what an accepted walk
gives (a stopped iteration's `Bad` code is `VALID`, which no `Bad` the walk body returns has:
`CM_ALIAS`, `CM_CHOICE`, `CM_SEGMENT`), and the collection's growth asked of `apply_gc` itself
(V2's `WalkGcStep.applyGc_grow`). `walkRun_grow`: a `WalkRun` grows the arena from its start to
every state an accepted path passes, given that `finish_barrier` grows it (`BarGrows`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.Walk

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.ApplyWrites
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.SegStep

/-- No `Bad` code the walk body returns (`CM_ALIAS`, `CM_CHOICE`, `CM_SEGMENT`) is `VALID`. -/
local macro "cm_ne" : tactic => `(tactic| simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE,
  certcheck_mach.CM_SEGMENT, opt_verify.VALID])

set_option maxHeartbeats 3000000 in
/-- **One iteration of the target walk only grows the arena** (prefix, overflow kept). The step at the
cursor is `stp`; a write step's machine effect is `eff`; a step without writes (a branch, a taken
failure, a barrier's or an end's operands) keeps the reads; a collection is `gc`
(`Collect.cohCollect`); an accepted path has no `Bad` event. -/
theorem iter_grows_v (R : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (nobad : run' = false → ∀ k, ev' = certcheck_mach.Ev.Bad k → k = opt_verify.VALID)
    (gcG : ∀ (roots kept : Slice opt_verify.seg.Loc) (room : U32) (entered : Bool) (arF : Arena)
      (stF : MState),
      certcheck_mach.apply_gc ar st roots kept room entered = ok (true, arF, stF) →
        Grow (ar, st) (arF, stF)) :
    Grow (ar, st) (ar', st') := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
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
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        exact grow_of_step (substS R hs).1.1
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, hev, -⟩ := e
          obtain rfl : b = true := by assumption
          exact grow_trans (grow_of_step (substS R hs).1.1) (applyWrites_grows R hw)
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        obtain rfl : b = true := by assumption
        exact applyWrites_grows R hw
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact applyWrites_grows R hw
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
  case h_3 op imm args hk =>
    -- Barrier
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP` (main): resolve, refuse a bitmap base, apply the writes, carry the frame, new epoch
      obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
      -- CMP-OPERANDS: both operands are terms
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
      obtain ⟨⟨b1, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b1 = true then _ else _) = _ at h
      split at h
      · obtain rfl : b1 = true := by assumption
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        have g1 := grow_of_step (chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1
        have g2 : Grow (ar1, st1) (ar2, st2) := applyWrites_grows R hw
        exact grow_trans g1 g2
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    exact grow_of_step (chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1
  case h_4 k ro ke rm hk =>
    -- Gc
    obtain ⟨⟨b, ar1, st1⟩, hg, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b
    · try simp only [Bool.false_eq_true, ↓reduceIte] at h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne)
    · try simp only [↓reduceIte] at h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact gcG _ _ _ _ _ _ hg
  case h_5 cond th el hk =>
    -- Branch
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have fin : ar' = ar2 ∧ st' = st2 := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := fin
    obtain ⟨e21, -⟩ := branchFacts_shape hb
    rw [e21]; exact (grow_of_step (substS R hs).1.1 : Grow (ar, st) (ar1, st1))
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact applyWrites_grows R hw
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
  case h_7 hk =>
    -- End
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by cm_ne))
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    exact grow_of_step (chain_resolveEnd (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1

end BeamcProofs.CertCheck.Walk

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk
open ControlFlow

/-- **A collection only grows the arena** (V2's `WalkGcStep.applyGc_grow`, from `apply_gc`
acceptance alone). -/
def GcGrows : Prop :=
  (∀ (ar arF : BeamcCore.Opt.ssa_sym.sym.Arena) (st stF : certcheck_mach.MState)
    (roots kept : Slice opt_verify.seg.Loc) (room : Std.U32) (entered : Bool),
    certcheck_mach.apply_gc ar st roots kept room entered = ok (true, arF, stF) →
      Grow (ar, st) (arF, stF)) ∧
  -- a collection boundary (`gc_boundary`, a collecting barrier's too) only grows the arena
  BarrierGcGrowsP

/-- **An accepted barrier only grows the arena** (`finish_barrier`, P1's barrier). -/
def BarGrows : Prop :=
  ∀ (ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (s : opt_verify.seg.Segment)
    (st st1 : certcheck_mach.MState) (step : Std.U32) (res terms : Slice Std.U32)
    (cur cur1 : certcheck_mach.Cursor),
    certcheck_mach.finish_barrier ar s st step res terms cur = ok (true, ar2, st1, cur1) →
      Grow (ar, st) (ar2, st1)

/-- `BarGrows` holds (`CutTrace.finishBarrier_grow`: `finish_barrier` collects through
`gc_boundary`). -/
theorem barGrows (gcG : GcGrows) : BarGrows :=
  fun _ _ _ _ _ _ _ _ _ _ h => finishBarrier_grow gcG.2 h

/-- An iteration runs only from a running state. -/
theorem iter_running {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y z : BeamcProofs.RouteB.Checker.Walk.WState}
    (h : BeamcProofs.RouteB.Checker.Walk.Iter s choices y z) : y.2.2.2.2 = true := by
  rcases y with ⟨ar, st, cur, ev, run⟩
  cases run
  · unfold BeamcProofs.RouteB.Checker.Walk.Iter certcheck_mach.next_event_loop.body at h
    simp at h
  · rfl

set_option maxHeartbeats 1000000 in
/-- An iteration at a cursor with no step keeps the arena and the state. -/
theorem iter_nostep {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev ev' : certcheck_mach.Ev} {run' : Bool}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (cont (ar', st', cur', ev', run')))
    (hn : s.steps.val[cur.step.val]? = none) : ar' = ar ∧ st' = st := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact ⟨e.1.symm, e.2.1.symm⟩
  split at h
  · have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact ⟨e.1.symm, e.2.1.symm⟩
  obtain ⟨stp', hidx, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, -⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  rw [hcv] at hlt
  rw [List.getElem?_eq_getElem hlt] at hn
  cases hn

/-- `tgt_event_loop1` (the barrier's result nodes) only grows the arena. -/
theorem tgt_event_loop1_grow {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {nres : Std.Usize}
    {res vals : alloc.vec.Vec Std.U32} {r : Std.Usize} {out}
    (h : certcheck_mach.path_check.tgt_event_loop1 ar nres res vals r = ok out) :
    Grow (ar, st) (out.1, st) := by
  unfold certcheck_mach.path_check.tgt_event_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => Grow (ar, st) (x.1, st))
    (fun y => Grow (ar, st) (y.1, st)) ?_ ?_ _ _ ⟨List.prefix_refl _, id⟩ h
  · rintro ⟨a, rs, k⟩ x' hg step
    unfold certcheck_mach.path_check.tgt_event_loop1.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · peel_bind step as ⟨a1, rs1⟩ with hm
      peel_bind step as k1
      ok_inj step; subst step
      rw [ite_eq_iff] at hm
      rcases hm with ⟨-, hm⟩ | ⟨-, hm⟩
      · peel_bind hm as i1
        peel_bind hm as rs2
        ok_inj hm; obtain ⟨rfl, -⟩ := hm; exact hg
      · peel_bind hm as ⟨i1, a2⟩ with hf
        peel_bind hm as rs2
        ok_inj hm; obtain ⟨rfl, -⟩ := hm
        have g := BeamcProofs.CertCheck.Rebuild.fresh_grow hf
        exact grow_trans hg ⟨g.1, g.2.1⟩
    · simp at step
  · rintro ⟨a, rs, k⟩ y hg step
    unfold certcheck_mach.path_check.tgt_event_loop1.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · peel_bind step as ⟨a1, rs1⟩
      peel_bind step as k1
      simp at step
    · ok_inj step; subst step; exact hg

private theorem apply_src_projs_grow {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P} {at_ : Std.U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar', st', ps')) :
    Grow (ar, st) (ar', st') := by
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨ar1, st1, v⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -⟩ := e
  unfold certcheck_mach.path_check.apply_src_projs_loop at hl
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => Grow (ar, st) (y.1, st))
    (fun y => Grow (ar, st) (y.1, st)) ?_ ?_ _ _ ⟨List.prefix_refl _, id⟩ hl
  · rintro ⟨a, s, ws, kl, i⟩ x' hg step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as p
      peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr
      peel_bind step as i1
      ok_inj step; subst step
      split at hbr
      · peel_bind hbr as bk
        peel_bind hbr as ⟨s2, w1⟩
        change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, ws1, kl1) at hbr
        split at hbr
        · peel_bind hbr as b
          peel_bind hbr as v3
          peel_bind hbr as b1
          peel_bind hbr as v4
          peel_bind hbr as v5
          peel_bind hbr as i1'
          obtain ⟨⟨k, a2⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨ad, a3⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨l, a4⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          peel_bind hbr as v6
          have e := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, -, -, -⟩ := e
          have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
          have g2 := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd
          have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
          exact grow_trans hg ⟨g1.1.trans (g2.1.trans g3.1), fun h => g3.2 (g2.2.1 (g1.2 h))⟩
        · peel_bind hbr as kl2
          have e := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, -, -, -⟩ := e; exact hg
      · have e := Result.ok_injective hbr
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -, -, -⟩ := e; exact hg
    · simp at step
  · rintro ⟨a, s, ws, kl, i⟩ y hg step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as p
      peel_bind step as ⟨a1, s1, ws1, kl1⟩
      peel_bind step as i1
      simp at step
    · ok_inj step; subst step; exact hg

/-- **An accepted event only grows the arena** (a barrier: its result nodes, then
`finish_barrier`; every other event keeps the arena). -/
theorem tgt_event_grow (bar : BarGrows) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    Grow (ar, st) (ar2, st2) := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h as i
    peel_bind h as ss
    peel_bind h as nres
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', vals⟩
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
    · generalize hr : (((opt_verify.VALID, none), ar2, st2, ps1, cur2) :
          (Std.U8 × Option opt_verify.seg.SegEnd) × BeamcCore.Opt.ssa_sym.sym.Arena ×
            certcheck_mach.MState × certcheck_mach.path_check.P × certcheck_mach.Cursor) = rr at h
      peel_bind h
      peel_bind h
      peel_bind h as b1
      have fin : ar2 = ar3 → Grow (ar, st) (ar2, st2) := by
        intro e; subst e
        subst hb
        have g := grow_trans (tgt_event_loop1_grow (st := st) hl) (bar _ _ _ _ _ _ _ _ _ _ hf)
        exact ⟨g.1, g.2⟩
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h; peel_bind h; peel_bind h; peel_bind h; peel_bind h; peel_bind h
        peel_bind h as ⟨ar4, st3, ps2⟩ with hap
        have e := Result.ok_injective h
        rw [Prod.mk.injEq] at e
        obtain ⟨-, e2⟩ := e
        rw [Prod.mk.injEq] at e2
        obtain ⟨rfl, e3⟩ := e2
        rw [Prod.mk.injEq] at e3
        obtain ⟨rfl, -⟩ := e3
        subst hb
        have g1 := grow_trans (tgt_event_loop1_grow (st := st) hl) (bar _ _ _ _ _ _ _ _ _ _ hf)
        have ga := apply_src_projs_grow hap
        subst hr
        exact grow_trans g1 ga
      · peel_bind h; peel_bind h; peel_bind h; peel_bind h; peel_bind h
        peel_bind h as ⟨ar4, st3, ps2⟩ with hap
        have e := Result.ok_injective h
        rw [Prod.mk.injEq] at e
        obtain ⟨-, e2⟩ := e
        rw [Prod.mk.injEq] at e2
        obtain ⟨rfl, e3⟩ := e2
        rw [Prod.mk.injEq] at e3
        obtain ⟨rfl, -⟩ := e3
        subst hb
        have g1 := grow_trans (tgt_event_loop1_grow (st := st) hl) (bar _ _ _ _ _ _ _ _ _ _ hf)
        have ga := apply_src_projs_grow hap
        subst hr
        exact grow_trans g1 ga
    · ok_inj h
      exact absurd h.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])
  | Branch step cond taken =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact ⟨List.prefix_refl _, id⟩
  | Fails step fails failed =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      (ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact ⟨List.prefix_refl _, id⟩)
  | Gc _ =>
    try simp only at h
    peel_bind h
    peel_bind h
    peel_bind h as l
    peel_bind h as b
    peel_bind h as v
    peel_bind h as i
    peel_bind h as prev
    peel_bind h as now
    peel_bind h as v1
    ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact ⟨List.prefix_refl _, id⟩
  | End _ e => simp only at h; ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact ⟨List.prefix_refl _, id⟩
  | Bad x => simp only at h; ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h; exact ⟨List.prefix_refl _, id⟩

/-- **The target walk only grows the arena**: from its start to every state of the run that is
running or whose stop the path accepts (a `Bad` stop's code `VALID`: none, by `cm_ne`). -/
theorem walkRun_grow (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) (bar : BarGrows) {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} (h : WalkRun s choices x0 ps0 n y ps)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) :
    Grow (x0.1, x0.2.1) (y.1, y.2.1) := by
  induction h with
  | refl => exact ⟨List.prefix_refl _, id⟩
  | @iter n y z ps hw hi ih =>
    have g0 := ih (.inl (iter_running hi))
    rcases y with ⟨ar, st, cur, ev, run⟩
    rcases z with ⟨ar', st', cur', ev', run'⟩
    have hr : run = true := iter_running hi
    subst hr
    unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
    refine grow_trans g0 ?_
    rcases hs : s.steps.val[cur.step.val]? with _ | stp
    · obtain ⟨rfl, rfl⟩ := iter_nostep hi hs
      exact ⟨List.prefix_refl _, id⟩
    · refine iter_grows_v R s choices stp hi hs
        ?_ (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)
      intro hf k hk
      rcases hy with hy | hy
      · simp only at hy; rw [hy] at hf; cases hf
      · exact hy k hk
  | @event n ar st cur ev ps ar2 st2 ps1 cur2 hw ht ih =>
    have hb : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
      intro k hk
      subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      simp only at ht
      ok_inj ht
      first | exact ht.1.1 | exact ht.1
    exact grow_trans (ih (.inr hb)) (tgt_event_grow bar ht)

end BeamcProofs.CertCheck.CutWalk
