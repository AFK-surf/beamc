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
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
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
    {regs : BeamcProofs.Spec.FullSsa.RegFile} {pos : Nat × Nat}
    (pre : ar0.nodes.val <+: arS.nodes.val) (vin : VnIn ar0 vn)
    (hnd : DeadIsMapGet ar0 ps0 psT vn Es) (hread : ReadableSub psS ps0)
    (hb : arS.nodes.val.length < 4294967295)
    (env : BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es f entry psS regs pos) :
    DeadIsMapGet arS psS psT vn Es := by
  intro i t v hd hv
  have hi : i < ar0.nodes.val.length := vin i _ hv
  have hd0 : BeamcProofs.RouteB.Cut.Word.DeadRaw ar0 Es i t v := by
    obtain ⟨ht, hw, ⟨u, hu, hnl⟩ | ⟨k, hk, hfn⟩⟩ := hd
    · have hl : ar0.nodes.val[i]? = some (.Val u) := by
        obtain ⟨x, hx⟩ := List.getElem?_eq_some_iff.mp (show (ar0.nodes.val[i]'(hi)) = ar0.nodes.val[i] from rfl)
        have hpx := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hi)
        rw [hpx] at hu
        exact Option.some.inj hu ▸ List.getElem?_eq_getElem hi
      exact ⟨ht, hw, .inl ⟨u, hl, hnl⟩⟩
    · have hl : ar0.nodes.val[i]? = some (.FnPtr k) := by
        have hpx := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hi)
        rw [hpx] at hk
        exact Option.some.inj hk ▸ List.getElem?_eq_getElem hi
      exact ⟨ht, hw, .inr ⟨k, hl, hfn⟩⟩
  obtain ⟨hm, hl⟩ := hnd i t v hd0 hv
  refine ⟨hm, fun u hu => ⟨fun he => ?_, fun hr => (hl u ?_).2 (hread u.val hr)⟩⟩
  · have hlt : i < arS.nodes.val.length := (List.getElem?_eq_some_iff.mp hu).1
    have hne : i ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE.val := by
      simp [BeamcCore.CertCheck.ssa_sym.sym.NONE]; omega
    have hr := (env.1 u i he hne).2
    obtain ⟨x, hx⟩ := env.2.2.2.2 u i he hne
    rw [hx] at hr
    exact deadRaw_not_denote hd (BeamcProofs.SsaSym.Ext.RegIs.some hr)
  · have hpx := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hi)
    rw [hpx] at hu
    exact Option.some.inj hu ▸ List.getElem?_eq_getElem hi

/-- A `src_term` edge keeps `ReadableSub`. -/
theorem src_term_edge_readableSub {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps1 : certcheck_mach.path_check.P} {bu : Std.Usize} {arm : Std.U32} {w w1 : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
    (hb : f.blocks.val[bu.val]? = some blk) (ht : BeamcProofs.RouteB.Checker.SrcSilent.EdgeTerm blk.term)
    (h : certcheck_mach.path_check.src_term ar f px ps bu arm w = ok (.Edge t a, ar1, ps1, w1)) :
    ReadableSub ps1 ps := by
  have hg : ∃ cond edges arS,
      BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto arS f px ps bu cond edges arm w =
        ok (.Edge t a, ar1, ps1, w1) := by
    unfold certcheck_mach.path_check.src_term at h
    obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    have heq : f.blocks.val[bu.val]'lt = blk := Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hb)
    obtain ⟨uses, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ops, arS⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · cases Result.ok_injective h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · cases Result.ok_injective h
    have termCase : ∀ {ts : BeamcCore.Opt.ssa_sym.ssa.TermSym},
        (match ts with
          | .Goto cond edges =>
            BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto arS f px ps bu cond edges arm w
          | _ => _) = ok (.Edge t a, ar1, ps1, w1) →
        ∃ cond edges arS,
          BeamcCore.CertCheck.certcheck_mach.path_check.srcGoto arS f px ps bu cond edges arm w =
            ok (.Edge t a, ar1, ps1, w1) := by
      intro ts hts
      cases ts with
      | Goto cond edges => exact ⟨cond, edges, arS, hts⟩
      | Exit _ => cases Result.ok_injective hts
      | Raise _ => cases Result.ok_injective hts
      | Call _ _ _ => cases Result.ok_injective hts
      | TailCall _ _ => cases Result.ok_injective hts
      | TailCallBif _ _ _ => cases Result.ok_injective hts
      | Unreach => cases Result.ok_injective hts
    rw [heq] at h
    rcases ht with ⟨d, args, htm⟩ | ⟨c, t1, a1, t2, a2, htm⟩ | ⟨val, kind, cs, df, da, htm⟩
    · rw [htm] at h
      obtain ⟨ts, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      exact termCase h
    · rw [htm] at h
      obtain ⟨ts, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      exact termCase h
    · rw [htm] at h
      obtain ⟨ts, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      exact termCase h
  obtain ⟨cond, edges, arS, hgo⟩ := hg
  obtain ⟨e, -, -, -, hcase⟩ := BeamcProofs.SsaSym.Ext.srcGoto_edge hgo
  rcases hcase with ⟨-, -, rfl, -⟩ | ⟨-, -, d, ps2, -, -, hnd, -, -, hps, -⟩ |
    ⟨-, -, d, ps2, ar2, w2, hnd, -, -, hbj, -⟩
  · exact ReadableSub.refl ps
  · have hnd_r : ps2.readable = ps.readable := (BeamcProofs.SsaSym.Ext.next_dec_shape hnd).2.2.1
    rw [hps]
    exact .of_eq (by dsimp only; exact hnd_r)
  · have hnd_r : ps2.readable = ps.readable := (BeamcProofs.SsaSym.Ext.next_dec_shape hnd).2.2.1
    obtain ⟨-, c2, arJ, hjc, hc2, -⟩ := BeamcProofs.SsaSym.Ext.branch_join_step_join hbj
    obtain ⟨t0, ar1', psL, saved, -, -, hl0, -, -, -, hl1⟩ := BeamcProofs.SsaSym.Ext.join_cond_some hjc hc2
    have sh := BeamcProofs.SsaSym.Ext.join_loop0_shape hl0
    have js := (BeamcProofs.SsaSym.Ext.join_loop1_shape sh hl1).1
    exact fun v hv => by rw [← hnd_r]; exact js.1 v hv

/-- A silent src run only keeps a subset of `readable`. -/
theorem sil_readableSub {Ls : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {b k b' k' : Nat} {st st' : SSt}
    (run : Sil Ls f px b k st b' k' st') : ReadableSub st'.2.1 st.2.1 := by
  induction run with
  | refl => exact ReadableSub.refl _
  | row bu kk n _ h np _ _ ih =>
    have hread : _ = _ := by
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, _, -, -, -, htn⟩ :=
        BeamcProofs.SsaSym.Ext.src_row_next h np
      rcases htn with ⟨-, -, rfl, -⟩ | ⟨-, -, -, _, _, -, -, -, hrd, -⟩ | ⟨-, _, _, _, _, -, -, -, -, -, hrd, -⟩
      · rfl
      · exact hrd
      · exact hrd
    exact ih.trans (.of_eq (by dsimp only; exact hread))
  | taken bu kk n _ h np bind _ ih =>
    have hbp : _ = _ := (BeamcProofs.SsaSym.Ext.bind_params_spec bind).2.2.2.1
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, _, -, -, -, htk, -⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_taken h
    have hread : _ = _ := by
      rcases htk with ht | he | hp
      · obtain ⟨-, _, _, _, _, -, hnd, -, -, -, _, -, rfl⟩ := ht
        exact (BeamcProofs.SsaSym.Ext.next_dec_shape hnd).2.2.1
      · exact absurd np (BeamcProofs.SsaSym.Ext.takenExc_pairs he)
      · exact absurd np (BeamcProofs.SsaSym.Ext.takenPrim_pairs hp)
    exact ih.trans ((.of_eq hbp).trans (.of_eq (by dsimp only; exact hread)))
  | term bu n arm hb ht h bind _ ih =>
    have hbp : _ = _ := (BeamcProofs.SsaSym.Ext.bind_params_spec bind).2.2.2.1
    have htr := src_term_edge_readableSub hb ht h
    exact ih.trans ((.of_eq hbp).trans (by exact htr))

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
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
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
    (eps : EpsOk X.linked X.f Es arS psS y.2.1.epoch.val)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b, k))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs)
    (typed : BeamcProofs.SsaSym.TypedOps X.f (BeamcProofs.SsaSym.Ext.absArena arS)) :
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
  obtain ⟨ok0, -⟩ := ok_at_barrier R gcG hA ht hy hs hpc hsg hi hte coh' fa termL sy hnp side aliveLt S.envT link eps
    typed
  obtain ⟨_, hpx, wS, x', b', sb, bu, fr, z, h1, h2, h3, h4, h5⟩ := src_to_next hA hs sy hnb more
  obtain ⟨σ1, tr, st1, er1, at1, pk1⟩ := sil_quiet S h3 σs ⟨hmod, hpcσ, env, reach, ok0, safe⟩
  exact ⟨hpx, x', b', sb, bu, fr, z, σ1, tr, h1, h2, h5, by rw [h4]; exact hnp, st1, er1, at1, coh', sil_fr h3, pk1,
    sil_readableSub h3⟩

end BeamcProofs.CertCheck.CutWalk
