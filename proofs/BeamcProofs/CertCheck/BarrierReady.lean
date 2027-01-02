import BeamcProofs.CertCheck.SyncRecord
import BeamcProofs.CertCheck.SrcNextPair
import BeamcProofs.SsaSym.SrcRowBarrier

/-!
# Both sides come to a barrier (EVENT-STEP; LV)

`stop_chain`: the target walk's step that stops at a barrier only resolves its operands, so the coherent
valuation moves to the stop (`stop_coh`). `barrier_ready`: from the cut walk's invariant at such a step,
the source runs silently to the row (or `TailCallBif`) that pairs the barrier, with the walk's position
(`SrcAtPos`) there; its record's next unpaired barrier is this one.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Chain CohAtW CohAtP Facts FrameStable)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Extend (NoNewVal)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env)
open BeamcProofs.SsaSym.Ext (ResSteps ResVia Quiet)
open BeamcProofs.Spec FullMachine

set_option maxHeartbeats 3000000 in
/-- **The step that stops at a barrier** resolves the barrier's operands and changes nothing else. -/
theorem stop_chain (R : Reads) {lits : certcheck_word.Lits} (s : opt_verify.seg.Segment)
    (choices : Slice Std.U32) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {step op imm args}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', .Barrier step op imm args, false))) :
    Chain R lits (ar, st) (ar', st') := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
  obtain ⟨stp, hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  case h_1 hk =>
    -- Float
    split at h
    · split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', _, false)) at h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨e1, e2, -, eev, erun⟩ := e
        first | (cases erun; done) | (cases eev; done)
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', _, false)) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, eev, erun⟩ := e
          first | (cases erun; done) | (cases eev; done)
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', _, false)) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, eev, erun⟩ := e
        first | (cases erun; done) | (cases eev; done)
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', _, false)) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, eev, erun⟩ := e
      first | (cases erun; done) | (cases eev; done)
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
  case h_3 op imm args hk =>
    -- Barrier
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP`: the writes, then `new_epoch`
      obtain ⟨⟨a, ar0, st0⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨hb, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
      -- CMP-OPERANDS: both operands are terms
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
      obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', _, false)) at h
      split at h
      · obtain ⟨carry, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st2, hne, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, eev, erun⟩ := e
        cases eev
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, eev, erun⟩ := e
    subst e1 e2
    exact BeamcProofs.CertCheck.Walk.chain_resolveAll R hr
  case h_4 k ro ke rm hk =>
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', _, false)) at h
    split at h <;>
      (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
  case h_5 cond th el hk =>
    -- Branch
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', _, false)) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      cases e.2.2.2.1
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', _, false)) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, eev, erun⟩ := e
      first | (cases erun; done) | (cases eev; done)
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
  case h_7 hk =>
    -- End
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', _, false)) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; cases e.2.2.2.1)
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, eev, erun⟩ := e
    first | (cases erun; done) | (cases eev; done)

/-- The coherent valuation at the stop. -/
theorem stop_coh {P : WEnv → Prop} (hP : FrameStable P) {R : Reads} {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Barrier step op imm args, false))
    (fa : Facts ar) (nnv : NoNewVal (wArena y.1) (wArena ar))
    {Zn : BeamcProofs.CertCheck.Region.Zones} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    (c : CohAtP P Zn R hv cm ma vn pin lits (y.1, y.2.1)) :
    CohAtP P Zn R hv cm ma vn pin lits (ar, st) := by
  have hr := iter_running hi
  obtain ⟨ar0, st0, cur0, ev0, run0⟩ := y
  simp only at hr
  subst hr
  exact (stop_chain R s choices hi).2.2 fa nnv hP c

variable {World : Type}

/-- The source side's static facts for the function of `X` at the valuation `Es`. -/
abbrev Statics (X : CutCtx World) (Es : Env) : Prop :=
  SrcStatics X.linked X.runtime X.code X.names X.f X.base X.m X.entry X.link Es

/-- `ps'.readable` only marks a subset of what `ps.readable` marks (`true` implies `true`). -/
def ReadableSub (ps' ps : certcheck_mach.path_check.P) : Prop :=
  ∀ v : Nat, ps'.readable.val[v]? = some true → ps.readable.val[v]? = some true

theorem ReadableSub.refl (ps : certcheck_mach.path_check.P) : ReadableSub ps ps :=
  fun _ h => h

theorem ReadableSub.trans {a b c : certcheck_mach.path_check.P}
    (h1 : ReadableSub a b) (h2 : ReadableSub b c) : ReadableSub a c :=
  fun v hv => h2 v (h1 v hv)

theorem ReadableSub.of_eq {ps' ps : certcheck_mach.path_check.P}
    (h : ps'.readable = ps.readable) : ReadableSub ps' ps :=
  fun v hv => by rwa [← h]

/-- `DeadIsMapGet` is preserved across arena growth, `ReadableSub`, and any state satisfying `EnvDenote`. -/
theorem deadIsMapGet_of_env {f : BeamcCore.Opt.ssa.SsaFunction} {entry : List BeamcCore.Opt.ssa.ValId}
    {ar0 arS : BeamcCore.Opt.ssa_sym.sym.Arena} {ps0 psS psT : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {Es : Env}
    {regs : Nat → Option BeamcProofs.Spec.FullVal} {pos : Nat × Nat}
    (pre : ar0.nodes.val <+: arS.nodes.val) (vin : VnIn ar0 vn)
    (hnd : DeadIsMapGet ar0 ps0 psT vn Es) (hread : ReadableSub psS ps0)
    (hb : arS.nodes.val.length < 4294967295)
    (env : BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es f entry psS regs pos) :
    DeadIsMapGet arS psS psT vn Es :=
  DeadIsMapGet.grow pre vin hnd

private theorem switch_is_tuple_readable {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {ta : Bool} {b : Std.U8} {v : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.switch_is_tuple ar ps px ta v w = ok (b, ar', ps', w')) :
    ps'.readable = ps.readable := by
  unfold certcheck_mach.path_check.switch_is_tuple at h
  cases ta
  · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl h)
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
  replace h := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl h
  obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨cond, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
  cases o with
  | none =>
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
  | some d =>
    obtain ⟨⟨jj, ar2, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases jj
    · obtain ⟨⟨jj1, ar3, w2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases jj1
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        rw [← e.2.2.1]
      · obtain ⟨dv, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        rw [← e.2.2.1]
    · obtain ⟨dv, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      rw [← e.2.2.1]

private theorem src_switch_readable {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {val : BeamcCore.Opt.ssa.ValId}
    {kind : BeamcCore.Opt.ssa.SwitchKind} {cs : Slice BeamcCore.Opt.ssa.SwitchCase}
    {dflt : BeamcCore.Opt.ssa.BlockId} {dargs : Slice BeamcCore.Opt.ssa.ValId}
    {arm : Std.U32} {w w' : Std.U64} {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_switch ar f px ps val kind cs dflt dargs arm w =
      ok (.Edge t a, ar', ps', w')) : ps'.readable = ps.readable := by
  have bad : ∀ {c : Std.U8} {a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {p1 : certcheck_mach.path_check.P}
      {d1 : Std.U64}, ok (certcheck_mach.path_check.SrcOut.Bad c, a1, p1, d1) ≠
      ok (certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w') := fun e => by
    have e' := Result.ok_injective e; simp at e'
  unfold certcheck_mach.path_check.src_switch at h
  obtain ⟨ta, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨vi0, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases cv : vi0 >= alloc.vec.Vec.len f.val_types
  · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t cv h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteP_f cv h
  obtain ⟨vt0, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b10, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hb10 : b10
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb10 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hb10 h
  obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases c2 : i > Slice.len cs
  · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t c2 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteP_f c2 h
  obtain ⟨⟨v, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c3 : ar1.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c3 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c3 h
  by_cases c4 : v = BeamcCore.CertCheck.ssa_sym.sym.NONE
  · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t c4 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteP_f c4 h
  obtain ⟨⟨t0, art, pst, wt⟩, ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c4b : art.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c4b h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c4b h
  by_cases ct2 : t0 = 2#u8
  · replace h := BeamcProofs.SsaSym.Ext.iteP_t ct2 h
    by_cases cne : (i != cs.len) = true
    · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t cne h) bad
    replace h := BeamcProofs.SsaSym.Ext.iteP_f cne h
    obtain ⟨⟨ea, ar3⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases c7 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c7 h) bad
    replace h := BeamcProofs.SsaSym.Ext.iteB_f c7 h
    obtain ⟨b3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases c8 : b3
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c8 h) bad
    replace h := BeamcProofs.SsaSym.Ext.iteB_f c8 h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
    exact switch_is_tuple_readable ht
  replace h := BeamcProofs.SsaSym.Ext.iteP_f ct2 h
  obtain ⟨last, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨v1, v2, i3, b1, ps1, w1, ok1⟩, hlp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c5 : b1
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c5 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c5 h
  cases c6 : ok1
  · exact absurd (BeamcProofs.SsaSym.Ext.iteB_f c6 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_t c6 h
  obtain ⟨⟨tb, targs⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ea, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c7 : ar2.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c7 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c7 h
  obtain ⟨b3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c8 : b3
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c8 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c8 h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  rw [← e.2.2.1]
  unfold certcheck_mach.path_check.src_switch_loop at hlp
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
      certcheck_mach.path_check.P × Std.U64 × Bool × Std.Usize) => st.2.2.2.2.1.readable = ps.readable)
    (fun (r : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
      certcheck_mach.path_check.P × Std.U64 × Bool) => r.2.2.2.2.1.readable = ps.readable)
    ?_ ?_ _ _ (switch_is_tuple_readable ht) hlp
  · rintro ⟨n1, t1, f1, o1, p1, w1, k1, j1⟩ x' I1 step
    dsimp only at step
    unfold certcheck_mach.path_check.src_switch_loop.body at step
    cases k1
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl step); simp at e
    replace step := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl step
    by_cases hlt : j1 < last
    swap
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteP_f hlt step); simp at e
    replace step := BeamcProofs.SsaSym.Ext.iteP_t hlt step
    obtain ⟨sc, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨⟨cd, a2⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨⟨a3, p3, w3, o3⟩, hmid, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨o4, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨j2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    cases ControlFlow.cont.inj (Result.ok_injective step)
    show p3.readable = ps.readable
    by_cases hcn : cd = BeamcCore.CertCheck.ssa_sym.sym.NONE
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteP_t hcn hmid)
      simp only [Prod.mk.injEq] at e
      rw [← e.2.1]; exact I1
    replace hmid := BeamcProofs.SsaSym.Ext.iteP_f hcn hmid
    obtain ⟨⟨od, p2⟩, hnd, hmid⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hmid
    obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    cases od with
    | none =>
      have e := Result.ok_injective hmid
      simp only [Prod.mk.injEq] at e
      rw [← e.2.1]; exact I1
    | some d =>
      obtain ⟨⟨jj, a4, w4⟩, -, hmid⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hmid
      cases jj
      · simp only [Bool.false_eq_true, ↓reduceIte] at hmid
        obtain ⟨⟨a5, w5, b5⟩, -, hmid⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hmid
        have e := Result.ok_injective hmid
        simp only [Prod.mk.injEq] at e
        rw [← e.2.1]; exact I1
      · simp only [↓reduceIte] at hmid
        obtain ⟨dv, -, hmid⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hmid
        have e := Result.ok_injective hmid
        simp only [Prod.mk.injEq] at e
        rw [← e.2.1]; exact I1
  · rintro ⟨n1, t1, f1, o1, p1, w1, k1, j1⟩ r I1 step
    dsimp only at step
    unfold certcheck_mach.path_check.src_switch_loop.body at step
    cases k1
    · cases ControlFlow.done.inj (Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl step)); exact I1
    replace step := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl step
    by_cases hlt : j1 < last
    swap
    · cases ControlFlow.done.inj (Result.ok_injective (BeamcProofs.SsaSym.Ext.iteP_f hlt step)); exact I1
    replace step := BeamcProofs.SsaSym.Ext.iteP_t hlt step
    obtain ⟨sc, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨⟨cd, a2⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨⟨a3, p3, w3, o3⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨o4, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨j2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    have e := Result.ok_injective step
    simp at e

/-- A `src_term` edge keeps `ReadableSub`. -/
theorem src_term_edge_readableSub {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps1 : certcheck_mach.path_check.P} {bu : Std.Usize} {arm : Std.U32} {w w1 : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
    (hb : f.blocks.val[bu.val]? = some blk) (ht : BeamcProofs.RouteB.Cut.Word.EdgeTerm blk.term)
    (h : certcheck_mach.path_check.src_term ar f px ps bu arm w = ok (.Edge t a, ar1, ps1, w1)) :
    ReadableSub ps1 ps := by
  rcases ht with hj | ⟨val, kind, cs, df, da, htm⟩
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, _, -, -, -, hcase⟩ :=
      BeamcProofs.SsaSym.Ext.src_term_goto h hb hj
    rcases hcase with ⟨-, -, rfl, -⟩ | ⟨-, -, d, ps2, hnd, -, -, dv, -, hps⟩ |
      ⟨-, -, d, ps2, ar2, w2, ar3, w3, hnd, -, -, -, -, hbj, -⟩
    · exact ReadableSub.refl _
    · obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      rw [hps]
      exact ReadableSub.of_eq (by dsimp only; rw [hnd_eq])
    · obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      obtain ⟨-, c2, arJ, hjc, hc2, -⟩ := BeamcProofs.SsaSym.Ext.branch_join_step_join hbj
      obtain ⟨t0, ar1', psL, saved, -, -, hl0, -, -, -, hl1⟩ := BeamcProofs.SsaSym.Ext.join_cond_some hjc hc2
      have sh := BeamcProofs.SsaSym.Ext.join_loop0_shape hl0 (BeamcProofs.SsaSym.Ext.L0Shape.start ps2)
      have js := (BeamcProofs.SsaSym.Ext.join_loop1_shape sh hl1).1
      exact fun v hv => by
        have h1 := js.1 v hv
        rwa [hnd_eq] at h1
  · unfold certcheck_mach.path_check.src_term at h
    obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    have heq : f.blocks.val[bu.val]'lt = blk := Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hb)
    obtain ⟨uses, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ops, arS⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hov : arS.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hb1 : b1
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb1 h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1 h
    rw [heq, htm] at h
    exact ReadableSub.of_eq (src_switch_readable h)

/-- A silent src run only keeps a subset of `readable`. -/
theorem sil_readableSub {Ls : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {b k b' k' : Nat} {st st' : SSt}
    (run : Sil Ls f px b k st b' k' st') : ReadableSub st'.2.1 st.2.1 := by
  induction run with
  | refl => exact ReadableSub.refl _
  | row bu kk n _ h np _ _ ih =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, _, _, -, -, htn⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_next h np
    refine ih.trans (ReadableSub.of_eq ?_)
    rcases htn with ⟨-, -, hps, -⟩ | ⟨-, -, -, -, _, _, -, -, -, hps, -⟩ | ⟨-, -, -, _, _, _, _, _, -, -, -, -, -, -, hps, -⟩ | ⟨-, _, _, _, _, -, -, -, -, -, hps, -⟩
    · dsimp only; rw [hps]
    · exact hps
    · exact hps
    · exact hps
  | taken bu kk n _ h np bind _ _ ih =>
    obtain ⟨_, -, -, hbp, -⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec bind
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, htk'⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_taken h
    refine ih.trans ((ReadableSub.of_eq hbp).trans (ReadableSub.of_eq ?_))
    rcases htk' with ⟨-, _, _, _, _, htk⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, hcb⟩
    swap
    · exact absurd np (fun heq => by
        obtain ⟨-, -, -, -, _, _, -, -, -, -, -, -, -, -, hnp1, -⟩ :=
          BeamcProofs.SsaSym.Ext.call_bif_apply_row_left_meta hcb
        have hnpv := congrArg UScalar.val heq
        omega)
    rcases htk with ht | he | hp
    · obtain ⟨-, _, _, _, _, -, hnd, -, -, -, _, -, hps⟩ := ht
      obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      dsimp only
      rw [hps]
      dsimp only
      rw [hnd_eq]
    · exact absurd np (BeamcProofs.SsaSym.Ext.takenExc_pairs he)
    · exact absurd np (by
        obtain ⟨-, -, key, r, ar3, ps1, w1, -, hpb, -, -, hbo⟩ := hp
        have hnp1 := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
        unfold certcheck_mach.path_check.prim_bo_row at hbo
        obtain ⟨i2, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
        split at hbo
        · exact absurd (Result.ok_injective hbo) (by simp)
        · obtain ⟨⟨zero, ar1⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i3, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i4, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨⟨raised, ar2⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          change (if ar2.overflow = true then _ else _) = _ at hbo
          split at hbo
          · exact absurd (Result.ok_injective hbo) (by simp)
          · obtain ⟨⟨o, ps2⟩, hnd, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
            cases o with
            | none => exact absurd (Result.ok_injective hbo) (by simp)
            | some x =>
              obtain ⟨b, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
              split at hbo
              · obtain ⟨⟨j, ar4, w2⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                change (if ar4.overflow = true then _ else _) = _ at hbo
                split at hbo
                · exact absurd (Result.ok_injective hbo) (by simp)
                · split at hbo
                  · obtain ⟨s, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                    obtain ⟨b1, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                    split at hbo
                    · obtain ⟨ps3, hcl, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                      have heq := Result.ok_injective hbo
                      obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
                      obtain ⟨⟨_, _, hcl_ps⟩, -⟩ := BeamcProofs.SsaSym.Ext.clear_defs_ok hcl
                      have hcl_eq : ps3.next_pair = ps2.next_pair := by rw [hcl_ps]
                      have heq_np := congrArg (fun x => x.2.2.1.next_pair.val) heq
                      dsimp only at heq_np
                      have hnpv := congrArg UScalar.val np
                      rw [← heq_np, hcl_eq, hnd_eq, hnp1] at hnpv
                      omega
                    · exact absurd (Result.ok_injective hbo) (by simp)
                  · exact absurd (Result.ok_injective hbo) (by simp)
              · exact absurd (Result.ok_injective hbo) (by simp))
  | term bu n arm hb ht h bind _ _ ih =>
    obtain ⟨_, -, -, hbp, -⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec bind
    have htr := src_term_edge_readableSub hb ht h
    exact ih.trans ((ReadableSub.of_eq hbp).trans htr)

/-- A silent src run only grows the arena. -/
theorem sil_fr {Ls : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt} {b k b' k' : Nat} {st st' : SSt}
    (run : Sil Ls f px b k st b' k' st') : BeamcProofs.RouteB.Checker.ArenaFrame.Fr st.1 st'.1 := by
  induction run with
  | refl => exact BeamcProofs.RouteB.Checker.ArenaFrame.Fr.refl _
  | row _ _ _ _ h _ _ _ ih => exact (rowFr f px _ _ _ _ _ _ _ _ _ _ h).trans ih
  | taken _ _ _ _ h _ _ _ _ ih => exact (rowFr f px _ _ _ _ _ _ _ _ _ _ h).trans ih
  | term _ _ _ _ _ h _ _ _ ih => exact (termFr f px _ _ _ _ _ _ _ _ _ h).trans ih

/-- **Both sides at the barrier.** At a target step that stops at a barrier the walk accepts, from the
invariant before the step: the source runs, with no observable event, to the row or the `TailCallBif`
that pairs the barrier, where the walk's position and `Ok` hold.
Premises besides the invariant's parts (`side` / `aliveLt`: what the walk's environment predicate says of
the epoch): `S`, the source function's static facts; `typed` (**SRC-TYPED**), the
source arena at the sync point is typed; `termL`
(**TERM-LANE**); `nnv` (NO-NEW-VALUE). -/
theorem barrier_ready (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {Es : Env}
    -- the target's valuation before the step
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {P : WEnv → Prop} (hP : FrameStable P)
    (coh : CohAtP P Zn RT hv cm ma vn npin psT.lits (y.1, y.2.1)) (fa : Facts ar)
    (side : ∀ E, P E → E.epoch = st.epoch.val ∧ EnvSpan X.linked Es psT.gc_epochs.val E ∧
      ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv → ∀ u ∈ alv.val,
        ((wArena ar)[u.val]?.any isValueNode) = true → E.live u.val)
    (aliveLt : ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv →
      ∀ u ∈ alv.val, u.val < ar.nodes.val.length)
    (nnv : NoNewVal (wArena y.1) (wArena ar))
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → BeamcProofs.SsaSym.valLane v = .Term)
    -- the source's side
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    {b k : Nat} {arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS : certcheck_mach.path_check.P}
    {σs : State World}
    (sy : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS)
    (hnp : psS.next_pair.val = psT.bars.val.length) (hmod : σs.currentModule = X.m)
    (hpcσ : σs.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + k)
    (env : BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es X.f X.entry psS
      σs.frame.regs (b, k))
    (S : Statics X Es) (link : ValLinkV arS arS vn Es)
    (noDeadVal : ∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v → vn i = some (t, v) →
      ∀ u, arS.nodes.val[i]? ≠ some (.Val u))
    (eps : EpsOk X.linked X.f Es arS psS y.2.1.epoch.val)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b, k))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs)
    (typed : BeamcProofs.SsaSym.TypedOps X.f (BeamcProofs.SsaSym.Ext.absArena arS))
    (ltOk : ∀ ps : certcheck_mach.path_check.P, ps.lit_tuples = X.abi.lit_tuples →
      BeamcProofs.RouteB.Cut.Word.LitTuplesOk Es ps) :
    ∃ (hpx : pi.val < X.cert.paths.val.length) (x' : WSt) (b' : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
      (bu : Std.Usize) (fr : Std.U32) (z : BState) (σ1 : State World) (tr : BeamcProofs.Spec.Trace),
      Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' ∧
      RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z ∧
      PairsAt X.f X.cert.paths.val[pi.val] sb bu fr z ∧
      z.2.1.next_pair.val = psT.bars.val.length ∧
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1 ∧
      CohAtP P Zn RT hv cm ma vn npin psT.lits (ar, st) ∧
      BeamcProofs.RouteB.Checker.ArenaFrame.Fr arS z.1 ∧ BeamcProofs.SsaSym.Ext.ProcKeep σs σ1 ∧
      ReadableSub z.2.1 psS := by
  have coh' := stop_coh hP hi fa nnv coh
  obtain ⟨-, -, -, hnb, ⟨res, hbar⟩, -⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have more : psS.next_pair.val < psS0.bars.val.length := by
    rw [hnp]; exact (List.getElem?_eq_some_iff.mp hbar).1
  obtain ⟨ok0, -⟩ := ok_at_barrier R gcG hA ht hy hs hpc hsg hi hte coh' fa termL sy hnp side aliveLt S.envT link noDeadVal eps
    typed ltOk
  obtain ⟨_, hpx, wS, x', b', sb, bu, fr, z, h1, h2, h3, h4, h5⟩ := src_to_next hA hs sy hnb more
  obtain ⟨σ1, tr, st1, er1, at1, pk1⟩ := sil_quiet S h3 σs ⟨hmod, hpcσ, env, reach, ok0, safe⟩
  exact ⟨hpx, x', b', sb, bu, fr, z, σ1, tr, h1, h2, h5, by rw [h4]; exact hnp, st1, er1, at1, coh', sil_fr h3, pk1,
    sil_readableSub h3⟩

end BeamcProofs.CertCheck.CutWalk
