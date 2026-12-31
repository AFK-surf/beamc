import BeamcProofs.RouteB.Checker.CutCompose
import BeamcProofs.CertCheck.CutChecked
import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.CertCheck.ApplyGcSpec
import BeamcProofs.CertCheck.PendFreeIter

/-!
# The step obligation of the cut hop's `Checked` instance (LV)

`CutCompose.StepOb` and `CutChecked.StepOb` are the same statement. `stepGlue_cut` gives
`CutCompose.StepOb` for `cutChecked` from `stepOb_cut`, whose named premises are `GcGrows`,
`StepHop` and `StepSrc`. `GcGrows` is proved here (`gcGrows`, from V2's `applyGc_grow` and
`gcBoundary_grow`); `StepHop` and `StepSrc` were the rows CUT-P-STEP-HOP / CUT-P-STEP-SRC
(closed, #2359), and nothing else is assumed for the step.
-/

namespace BeamcProofs.RouteB.Checker.CutStepGlue

open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- Some machine reads; `applyGc_grow` / `gcBoundary_grow` hold for any. -/
private def reads0 : BeamcProofs.SsaSym.W.Reads := ⟨fun _ => 0, fun _ => 0, none, none, none⟩

/-- **`GcGrows` holds** (closes BARRIER-GC-GROWS): a collection (`apply_gc`) and a collection
boundary (`gc_boundary`) only grow the arena, by `WalkGcStep.applyGc_grow` and
`ApplyGcSpec.gcBoundary_grow` (main). -/
theorem gcGrows : GcGrows :=
  ⟨fun _ _ _ _ _ _ _ _ h => BeamcProofs.CertCheck.WalkGcStep.applyGc_grow reads0 h,
   fun _ _ _ _ _ _ _ _ h =>
     have g := BeamcProofs.CertCheck.ApplyGcSpec.gcBoundary_grow reads0 h
     ⟨g.1, g.2⟩⟩

/-- **The step obligation of the cut hop** from `StepHop` and `StepSrc` (`stepOb_cut` with
`gcGrows` and `PendFreeIter.pendFree_iter`, a silent walk step keeping `PendFree`). -/
theorem stepGlue_cut {X : CutCtx World}
    {mabi : BeamcProofs.Sim.MachEv.Abi} {paths : List BeamcProofs.RouteB.Checker.CPath}
    {M : Nat} {cutRank : Nat → Nat} {T : BeamcProofs.CertCheck.CutChecked.MTrace X mabi} {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} {W : BeamcProofs.CertCheck.CutWalk.SegCalls}
    {cm : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (hCB : ∀ x, Cut x → B x.1 ∧ x.2 ≤ E x.1)
    (hop : StepHop X mabi T B Cut E W cm ma pw paths) (src : StepSrc X mabi T B Cut E W cm ma pw paths Exit)
    (postBar : ∀ k0 entryCsr pin c π i σs σt',
      ∀ pi ci ar0 w0 tr, InvPath X c π (i + 1) pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
        (hs : ci.val < X.segs.val.length)
        y psT lits ar st cur ev ps' ar2 st2 st3 cur2 bar_cont rd smf_allow,
      TgtAt X pi ci ar0 w0 i y psT lits →
      BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
        (Aeneas.Std.alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false) →
      BeamcCore.CertCheck.certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
        Aeneas.Std.Result.ok ((BeamcCore.CertCheck.opt_verify.VALID, none), ar2, st2, ps', cur2) →
      BeamcCore.CertCheck.certcheck_mach.path_check.barrier_conts X.f X.cert.cut.paths.val[pi.val]
        X.cert.paths.val[pi.val] = Aeneas.Std.Result.ok bar_cont →
      BeamcCore.CertCheck.certcheck_mach.path_check.smf_allow_vals X.f X.cert.cut.paths.val[pi.val]
        (Aeneas.Std.alloc.vec.Vec.deref rd) = Aeneas.Std.Result.ok smf_allow →
      BeamcProofs.CertCheck.SrcMustFacts.postEv X.f (Aeneas.Std.alloc.vec.Vec.deref bar_cont)
        (Aeneas.Std.alloc.vec.Vec.deref smf_allow) ar2 st st2 ev st3 →
      BeamcProofs.CertCheck.Walk.Facts ar2 →
      InvBody X entryCsr pin c (cm k0) (ma k0) (pw k0) W σs σt' pi ci ar0 w0
        (ar2, st2, cur2, BeamcCore.CertCheck.certcheck_mach.Ev.Bad
          BeamcCore.CertCheck.certcheck_mach.CM_SEGMENT, true) ps' →
      InvBody X entryCsr pin c (cm k0) (ma k0) (pw k0) W σs σt' pi ci ar0 w0
        (ar2, st3, cur2, BeamcCore.CertCheck.certcheck_mach.Ev.Bad
          BeamcCore.CertCheck.certcheck_mach.CM_SEGMENT, true) ps') :
    BeamcProofs.RouteB.Checker.CutCompose.StepOb (cutChecked X mabi paths M cutRank T B Cut E W cm ma pw Exit) :=
  stepOb_cut gcGrows (BeamcProofs.CertCheck.PendFreeIter.pendFree_iter X) hCB hop src postBar

end BeamcProofs.RouteB.Checker.CutStepGlue

namespace BeamcProofs.RouteB.Checker.CutStepGlue

open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **Rule 10, an exit is final on the tgt side** (`exit_final`): every `MachEv` edge leaves a
running state, so an exit relation that only relates stopped target states (returned, raised,
exited) has no target step after it. -/
theorem exitFinal_cut {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {paths : List BeamcProofs.RouteB.Checker.CPath} {M : Nat} {cutRank : Nat → Nat} {T : BeamcProofs.CertCheck.CutChecked.MTrace X mabi} {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} {W : BeamcProofs.CertCheck.CutWalk.SegCalls}
    {cm : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (stopped : ∀ σs σt, Exit σs σt → σt.outcome ≠ .running) :
    ExitFinalOb (cutChecked X mabi paths M cutRank T B Cut E W cm ma pw Exit) := by
  intro σs σt ev σt' hx hs
  apply stopped _ _ hx
  have running : ∀ {a : BeamcProofs.Sim.MachEv.State World} {e b},
      (semOf X mabi).tgtStep a e b → a.outcome = .running := by
    intro a e b h
    cases h <;> assumption
  have hs' : T.astep B E σt ev σt' := hs
  rcases hs' with hs' | ⟨kr, ⟨-, hlt, -, -, -, hlen⟩, -, -⟩
  · unfold BeamcProofs.CertCheck.CutChecked.MTrace.hop at hs'
    rcases hs' with ⟨-, -, -, hrun, -⟩ | ⟨-, -, hlt, -, -, hlen, -⟩
    · exact hrun
    exact running (T.step σt.1 (hlen σt.1 hlt))
  · exact running (T.step σt.1 (hlen σt.1 (by omega)))

end BeamcProofs.RouteB.Checker.CutStepGlue
