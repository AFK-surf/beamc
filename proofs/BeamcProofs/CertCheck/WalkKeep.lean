import BeamcProofs.RouteB.Checker.Walk
import BeamcProofs.CertCheck.BarrierRow

/-!
# The walk invariant with its environment's frame kept (LV, CutWalk `Inv` step)

`CohAt` hides its environment. The cut walk invariant `Inv` also needs what a non-collecting step
keeps of it (`Extend.Keeps`: the value layer's meanings `valNode`, the heap view, the entry sp /
ctx, the known CSR words): `CohAtK Zn R lits a K` is `CohAt` with an environment that keeps the
frame of `K`. Every move of the walk but a collection keeps it (`cohMove`, `cohSubst`, `segStep`
build `Extend.Ex`, which changes none of these), so the walk lemmas hold for `CohAtK` with the same
`K` (`cohAtK_step`, the `Gc` case a premise like `cohAt_step`'s).
-/

namespace BeamcProofs.CertCheck.Walk

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.ApplyWrites
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.SegStep
open BeamcProofs.CertCheck.TermCmpSubst
open BeamcProofs.Sim (cmpCond)

variable {Zn : BeamcProofs.CertCheck.Region.Zones}

/-- `CohAt` whose environment keeps the frame of `K`. -/
def CohAtK (Zn : BeamcProofs.CertCheck.Region.Zones) (R : Reads) (lits : certcheck_word.Lits)
    (a : Arena × MState) (K : WEnv) : Prop :=
  Below a ∧ BelowM a ∧ BeamcProofs.CertCheck.Region.RegionBelow a.2 a.1.nodes.val.length ∧
    (∀ p ∈ lits.v.val, p.1.val < a.1.nodes.val.length) ∧
    ∃ E ρ φ, Keeps K E ∧ Coh Zn R a.1 a.2 E ρ φ ∧ OpqFree E ∧
      BeamcProofs.CertCheck.LiveWalk.Cov E.live a.1 a.2 ∧
      LitsTrue ρ lits ∧ BeamcProofs.CertCheck.LiveWalk.LitsRL E.live a.1 lits

variable {lits : certcheck_word.Lits}

theorem cohAtK_substR (R : Reads) {ar ar' : Arena} {st st' : MState} {n r : U32} {K : WEnv}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) (c : CohAtK Zn R lits (ar, st) K)
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) :
    Below (ar', st') ∧ BelowM (ar', st') ∧
      BeamcProofs.CertCheck.Region.RegionBelow st' ar'.nodes.val.length ∧
      (∀ p ∈ lits.v.val, p.1.val < ar'.nodes.val.length) ∧
      ∃ E ρ φ, Keeps K E ∧ Coh Zn R ar' st' E ρ φ ∧ OpqFree E ∧
        BeamcProofs.CertCheck.LiveWalk.Cov E.live ar' st' ∧
        LitsTrue ρ lits ∧ BeamcProofs.CertCheck.LiveWalk.LitsRL E.live ar' lits ∧
        (r ≠ ssa_sym.sym.NONE → ∀ T : Arena, BeamcProofs.CertCheck.AddSound.Grows ar' T →
          T.overflow = false → T.nodes.val.length ≤ 4294967295 → Arena.WF (wArena T) →
          MachTree (wArena T) n.val → BeamcProofs.CertCheck.LiveStep.ReachL E.live (wArena T) r.val) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hk, hc, opq, cv, lt, ll⟩ := c
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  have ss := (substS R h).1
  obtain ⟨ba', -⟩ := ss.2 ba no
  obtain ⟨-, E', ρ', φ', hc', opq', -, -, ρold, hl, hk'⟩ := cohSubst R hc ba bm rb h wf fu opq no sm nnv
  obtain ⟨cv', rr⟩ := BeamcProofs.CertCheck.LiveWalk.cov_subst R (fun _ => ba) h cv
  exact ⟨ba', belowM_mono ss.1 bm, regionBelow_mono ss.1 rb,
    fun p hp => lt_of_lt_of_le (lb p hp) ss.1.1.1.length_le, E', ρ', φ', hk.trans hk'.1, hc', opq',
    cv'.monoL hl, lt.extend lb ρold, fun p hp => ((ll p hp).mono ss.1.1).monoL hl,
    fun hr T g no sm wf mt y hy hv => hl y (rr hr T g no sm wf mt y hy hv)⟩

theorem cohAtK_subst (R : Reads) {ar ar' : Arena} {st st' : MState} {n r : U32} {K : WEnv}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) (c : CohAtK Zn R lits (ar, st) K)
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) : CohAtK Zn R lits (ar', st') K := by
  obtain ⟨a, b, c', lb, E, ρ, φ, hk, hc, opq, cv, lt, ll, -⟩ := cohAtK_substR R h c fa nnv
  exact ⟨a, b, c', lb, E, ρ, φ, hk, hc, opq, cv, lt, ll⟩

/-- A move of the walk that keeps `CohAtK` once its end arena has its facts. -/
def ChainK (R : Reads) (lits : certcheck_word.Lits) (a b : Arena × MState) : Prop :=
  Step a b ∧ (Facts b.1 → NoNewVal (wArena a.1) (wArena b.1) → ∀ {Zn K}, CohAtK Zn R lits a K →
    CohAtK Zn R lits b K)

theorem chainK_refl (R : Reads) (a : Arena × MState) : ChainK R lits a a :=
  ⟨step_refl a, fun _ _ {_ _} c => c⟩

theorem chainK_trans {R : Reads} {a b c : Arena × MState} (h1 : ChainK R lits a b)
    (h2 : ChainK R lits b c) : ChainK R lits a c :=
  ⟨step_trans _ _ _ h1.1 h2.1, fun fc nc {_ _} ca =>
    have nv := nc.split (wArena_prefix h1.1.1.1) (wArena_prefix h2.1.1.1)
    h2.2 fc nv.2 (h1.2 (facts_back h2.1 fc) nv.1 ca)⟩

theorem chainK_subst (R : Reads) {ar ar' : Arena} {st st' : MState} {n r : U32}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) : ChainK R lits (ar, st) (ar', st') :=
  ⟨(substS R h).1.1, fun fa nnv {_ _} c => cohAtK_subst R h c fa nnv⟩

theorem chainK_resolveAll (R : Reads) {ar : Arena} {st : MState} {xs : Slice U32}
    {out : alloc.vec.Vec U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.resolve_all ar st xs = ok (out, ar', st')) :
    ChainK R lits (ar, st) (ar', st') := by
  unfold certcheck_mach.resolve_all certcheck_mach.resolve_all_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × alloc.vec.Vec U32 × Usize) =>
      certcheck_mach.resolve_all_loop.body xs x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => ChainK R lits (ar, st) (x.1, x.2.1))
    (fun y => ChainK R lits (ar, st) (y.2.1, y.2.2)) ?_ ?_ _ _ (chainK_refl R _) h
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
      exact chainK_trans c1 (chainK_subst R hs)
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

theorem chainK_of_eq {R : Reads} {a : Arena × MState} {ar' : Arena} {st' : MState} {α : Type}
    {x y : α} (h : (ok (x, a.1, a.2) : Result (α × Arena × MState)) = ok (y, ar', st')) :
    ChainK R lits a (ar', st') := by
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, rfl⟩ := e
  exact chainK_refl R _

set_option maxHeartbeats 2000000 in
/-- **`resolve_end` is a chain of substitutions** (an end's operands). -/
theorem chainK_resolveEnd (R : Reads) {ar ar' : Arena} {st st' : MState}
    {e : opt_verify.seg.SegEnd} {o : Option opt_verify.seg.SegEnd}
    (h : certcheck_mach.resolve_end ar st e = ok (o, ar', st')) : ChainK R lits (ar, st) (ar', st') := by
  unfold certcheck_mach.resolve_end at h
  cases e
  case Edge blk args =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c1 := chainK_resolveAll (lits := lits) R hr
    split at h
    · exact chainK_trans c1 (chainK_of_eq h)
    · obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h <;> exact chainK_trans c1 (chainK_of_eq h)
  case Return vals =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c1 := chainK_resolveAll (lits := lits) R hr
    split at h <;> exact chainK_trans c1 (chainK_of_eq h)
  case TailCall callee imm args =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c1 := chainK_resolveAll (lits := lits) R hr
    obtain ⟨⟨ar2, st2, cl⟩, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c2 : ChainK R lits (ar1, st1) (ar2, st2) := by
      split at hm
      · obtain ⟨_, -, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact chainK_refl R _
      · obtain ⟨_, -, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact chainK_refl R _
      · obtain ⟨⟨x, ar3, st3⟩, hs, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact chainK_subst R hs
    have c12 := chainK_trans c1 c2
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact chainK_trans c12 (chainK_of_eq h)
    split at h
    · exact chainK_trans c12 (chainK_of_eq h)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    exact chainK_trans c12 (chainK_of_eq h)
  case Raise cls reason =>
    obtain ⟨⟨c, ar1, st1⟩, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r, ar2, st2⟩, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have c12 := chainK_trans (lits := lits) (chainK_subst R h1) (chainK_subst R h2)
    split at h
    · exact chainK_trans c12 (chainK_of_eq h)
    change (if r = ssa_sym.sym.NONE then _ else _) = ok (o, ar', st') at h
    split at h <;> exact chainK_trans c12 (chainK_of_eq h)
  case Unreachable => exact chainK_of_eq h

/-- **An accepted `apply_writes` keeps `CohAtK`**, when it writes no term comparison: `CohAtK`
carries no `CmpInv` (`Walk.cohAtP_write'` has the comparison). -/
theorem cohAtK_write' (R R' : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    {K : WEnv}
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) (c : CohAtK Zn R lits (ar, st) K)
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) (sia : InArena (ar', st'))
    (eff : ∀ {Zn} E ρ φ, Coh Zn R ar st E ρ φ → Keeps K E → StepEffect (wArena ar) E R R' ws.val)
    (swf : SegWF (wArena ar) ws) (noCmp : ¬ CmpWrites (wArena ar) ws.val) :
    CohAtK Zn R' lits (ar', st') K := by
  obtain ⟨mtv, nfv, mta, nfr⟩ := swf
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hk, hc, opq, cv, lt, ll⟩ := c
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  obtain ⟨E', ρ', φ', hc', opq', -, -, ρold, hl, hk'⟩ :=
    segStep R R' hc ba bm rb h (eff E ρ φ hc hk) mtv (fun h => absurd h noCmp) nfv mta nfr
      wf fu opq no sm nnv
  have g := applyWrites_grows R h
  exact ⟨sia.1, sia.2.1, sia.2.2, fun p hp => lt_of_lt_of_le (lb p hp) g.1.length_le, E', ρ', φ',
    hk.trans hk'.1, hc', opq', (BeamcProofs.CertCheck.LiveWalk.cov_applyWrites R (fun _ => ba) h cv mtv
      (fun k hk an wd hl => (mta k hk an wd hl).1)).monoL hl,
    lt.extend lb ρold, fun p hp => ((ll p hp).mono g).monoL hl⟩

/-- **A branch keeps `CohAtK`** (`cohAt_branch`; `branch_facts` keeps the environment). -/
theorem cohAtK_branch (R : Reads) {ar ar1 ar2 : Arena} {st st1 st2 : MState} {cond c : U32}
    {taken : Bool} {K : WEnv}
    (hs : certcheck_mach.subst ar st cond = ok (c, ar1, st1))
    (hb : certcheck_mach.branch_facts ar1 st1 c taken = ok (ar2, st2))
    (c0 : CohAtK Zn R lits (ar, st) K) (fa : Facts ar1) (nnv : NoNewVal (wArena ar) (wArena ar1))
    (facts : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ →
      BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2)
    (mt : MachTree (wArena ar) cond.val) :
    CohAtK Zn R lits (ar2, st2) K := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hk, hc, opq, cv, lt, ll, rc⟩ := cohAtK_substR R hs c0 fa nnv
  have cv2 := BeamcProofs.CertCheck.LiveWalk.cov_branchFacts hb cv
    (BeamcProofs.CertCheck.LiveWalk.rl_of_subst rc mt (substS R hs).1.1.1.1)
  obtain ⟨rfl, t, z, rfl⟩ := branchFacts_shape hb
  refine ⟨ba, bm, ⟨rb.1, rb.2⟩, lb, E, ρ, φ, hk, ?_, opq, cv2, lt, ll⟩
  exact ⟨hc.pv, hc.fv, ⟨hc.hm.regs, hc.hm.flags, hc.hm.mem, hc.hm.facts⟩, hc.noOvf, hc.small, hc.mem8,
    facts E ρ φ hc⟩

set_option maxHeartbeats 3000000 in
/-- **One iteration of the target walk keeps `CohAtK`** (`cohAt_step` with the frame of `K` kept;
a collection is the premise `gc`, as there). -/
theorem cohAtK_step (R R' : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep) {K : WEnv}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (c : CohAtK Zn R lits (ar, st) K) (fa : Facts ar') (sia : InArena (ar', st'))
    (nnv : NoNewVal (wArena ar) (wArena ar'))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (eff : ∀ {Zn} A S, ((A, S) = (ar, st) ∨ ∃ cond c, certcheck_mach.subst ar st cond = ok (c, A, S)) →
      ∀ E ρ φ, Coh Zn R A S E ρ φ → Keeps K E →
      StepEffect (wArena A) E R R' (alloc.vec.Vec.deref stp.writes).val)
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes))
    (noCmp : ¬ CmpWrites (wArena ar) (alloc.vec.Vec.deref stp.writes).val)
    (keep : (stp.kind ≠ .Stutter ∧ stp.kind ≠ .Join ∧ stp.kind ≠ .Float) → R' = R)
    (failR : ∀ p, ev' = certcheck_mach.Ev.Fails cur.step p true → R' = R)
    (branch : ∀ cond th el, stp.kind = .Branch cond th el → ∀ c ar1 st1,
      certcheck_mach.subst ar st cond = ok (c, ar1, st1) →
      ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st')
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (gc : ∀ k ro ke rm, stp.kind = .Gc k ro ke rm → CohAtK Zn' R' lits (ar', st') K)
    (bifcmp : ∀ imm args ro, stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro →
      CohAtK Zn R' lits (ar', st') K)
    (zn : (∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) → Zn' = Zn)
    (bmt : ∀ cond th el, stp.kind = .Branch cond th el → MachTree (wArena ar) cond.val) :
    CohAtK Zn' R' lits (ar', st') K := by
  by_cases hgc : ∃ k ro ke rm, stp.kind = .Gc k ro ke rm
  · obtain ⟨k, ro, ke, rm, hk⟩ := hgc
    exact gc k ro ke rm hk
  obtain rfl := zn (fun k ro ke rm e => hgc ⟨k, ro, ke, rm, e⟩)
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
        rw [failR p (by rw [← hev]; simp [h81])]
        exact (chainK_subst R hs).2 fa nnv c
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, hev, -⟩ := e
          obtain rfl : b = true := by assumption
          have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar2, st2)) (applyWrites_grows R hw) fa
          have nv := nnv.split (wArena_prefix (substS R hs).1.1.1.1)
            (wArena_prefix (applyWrites_grows R hw).1)
          have c1 := (chainK_subst R hs).2 fa1 nv.1 c
          exact cohAtK_write' R R' hw c1 fa nv.2 sia (fun E ρ φ hc hk => eff ar1 st1 (.inr ⟨_, _, hs⟩) E ρ φ hc hk)
            (SegWF.mono (wArena_prefix (substS R hs).1.1.1.1) swf)
            (fun hw => noCmp (swf.cmpWrites_back (wArena_prefix (substS R hs).1.1.1.1) hw))
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        obtain rfl : b = true := by assumption
        exact cohAtK_write' R R' hw c fa nnv sia (fun E ρ φ hc hk => eff ar st (.inl rfl) E ρ φ hc hk) swf noCmp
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
      exact cohAtK_write' R R' hw c fa nnv sia (fun E ρ φ hc hk => eff ar st (.inl rfl) E ρ φ hc hk) swf noCmp
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_3 op imm args hk =>
    -- Barrier
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP`: a target-only epoch boundary (BIFCMP-FLOAT-NOT-BARRIER), the premise `bifcmp`
      rename_i hop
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
    obtain ⟨rfl, rfl, -, hev, -⟩ := e
    rw [keep ⟨by rw [hk]; simp, by rw [hk]; simp, by rw [hk]; simp⟩]
    exact (chainK_resolveAll R hr).2 fa nnv c
  case h_4 k ro ke rm hk =>
    -- Gc
    exact absurd ⟨k, ro, ke, rm, hk⟩ hgc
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
    rw [keep ⟨by rw [hk]; simp, by rw [hk]; simp, by rw [hk]; simp⟩]
    have fin : ar' = ar2 ∧ st' = st2 := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := fin
    obtain ⟨e21, -⟩ := branchFacts_shape hb
    exact cohAtK_branch R hs hb c (by rw [← e21]; exact fa) (by rw [← e21]; exact nnv)
      (fun E ρ φ hc => branch cond th el hk cc ar1 st1 hs E ρ φ hc) (bmt cond th el hk)
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, hev, -⟩ := e
      obtain rfl : b = true := by assumption
      exact cohAtK_write' R R' hw c fa nnv sia (fun E ρ φ hc hk => eff ar st (.inl rfl) E ρ φ hc hk) swf noCmp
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
    rw [keep ⟨by rw [hk]; simp, by rw [hk]; simp, by rw [hk]; simp⟩]
    exact (chainK_resolveEnd R hr).2 fa nnv c

/-- **One iteration keeps `CohAtK`** (`cohAt_iter`). -/
theorem cohAtK_iter {R R' : Reads} {s : opt_verify.seg.Segment} {choices : Slice U32}
    {x x' : BeamcProofs.RouteB.Checker.Walk.WState} {stp : opt_verify.seg.SymStep} {K : WEnv}
    (h : BeamcProofs.RouteB.Checker.Walk.Iter s choices x x')
    {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {hv hv' : BeamcProofs.Sim.HeapView}
    {ma : Nat → Option BeamcProofs.Sim.Memory} {pin pin' : Nat → Option (BitVec 64)}
    (p : BeamcProofs.RouteB.Checker.Walk.StepPrem Zn Zn' R R' hv hv' ma pin pin' lits s x x' stp) (fa : Facts x'.1)
    (noCmp : ¬ CmpWrites (wArena x.1) (alloc.vec.Vec.deref stp.writes).val)
    (gcK : ∀ k ro ke rm, stp.kind = .Gc k ro ke rm →
      CohAtK Zn' R' lits (BeamcProofs.RouteB.Checker.Walk.pair x') K)
    (bifK : ∀ imm args ro, stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro →
      CohAtK Zn R lits (BeamcProofs.RouteB.Checker.Walk.pair x) K →
      CohAtK Zn R' lits (BeamcProofs.RouteB.Checker.Walk.pair x') K)
    (c : CohAtK Zn R lits (BeamcProofs.RouteB.Checker.Walk.pair x) K) :
    CohAtK Zn' R' lits (BeamcProofs.RouteB.Checker.Walk.pair x') K := by
  obtain ⟨ar, st, cur, ev, run⟩ := x
  obtain ⟨ar', st', cur', ev', run'⟩ := x'
  have hr : run = true := BeamcProofs.RouteB.Checker.Walk.iter_running h
  subst hr
  exact cohAtK_step R R' s choices stp h p.hstp c fa p.sia p.nnv p.nobad
    (fun A S h E ρ φ hc _ => p.eff A S h E ρ φ hc trivial) p.swf noCmp p.keep p.failR
    p.branch gcK (fun imm args ro hk => bifK imm args ro hk c) p.zn p.bmt

end BeamcProofs.CertCheck.Walk
