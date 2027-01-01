import BeamcProofs.CertCheck.StayOf
import BeamcProofs.CertCheck.SmfForEs
import BeamcProofs.RouteB.Checker.CutPathsOf

/-!
# `SrcMove` from its three kinds of step (SRC-MOVE; LV)

Which way the source goes at a step of a listed path is the certificate's (`p.shape.src i`), and every accepted path of
the step agrees with it (`src_of_run`, from `PathsOf` and `CutShape.shape_determined`). So `srcMove_of` needs a premise
per kind of step:

* `SrcStay`: before the last step, not at a paired call: the step shows no event, and each path has its target half
  (`StayTgt`: `br`, `ctxAddr`, `pc`, `gc`, `swf`). The source stays, and no path sees a `Barrier`
  (`PairedStep.srcAt_iff`);
* `SrcCall`: before the last step, at a paired call: each path's target half (`CallTgt`) and the call's row
  (`CallMove.call_move`'s `ret`);
* `SrcLast`: the path's last step, to the end cut's contract or the exit (CUT-P-ENDS).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallMove

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutShape (choiceAt srcAt shape_determined)
open BeamcProofs.CertCheck.TgtCover (PathOfCut)
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.RouteB.Checker.CutPathsOf (PathsOf cpathOf)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **Before a path's last step, not at a paired call** (named premise; BRANCH-HOP, GC-TGT, OPEN-SIDE per path). -/
def SrcStay (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (T : MTrace X mabi)
    (B : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (W : SegCalls)
    (cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (paths : List CPath) : Prop :=
  ∀ k0 entryCsr pin c π i σs k ev k' (p : CPath), T.ATrav B Cut E k0 i k → EmptyPos X W Cut c π i k →
    Inv X entryCsr pin (cm k0) (ma k0) (pw k0) W c π i σs (T.st k.1) → p ∈ paths →
    Extends p c π i → OnArm X entryCsr pin c π i p (T.st k.1) → AheadX X σs (T.st k.1) →
    (semOfTrace X mabi T B E).tgtStep k ev k' → i + 1 < p.shape.len → p.shape.src i = false →
    (semOfTrace X mabi T B E).erase ev = [] ∧ AheadX X σs (T.st k'.1) ∧
      (∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
          y psT lits ar st cur ev' ps' ar2 st2 cur2,
        TgtAt X pi ci ar0 w0 i y psT lits →
        InvBody X entryCsr pin c (cm k0) (ma k0) (pw k0) W σs (T.st k.1) pi ci ar0 w0 y psT →
        Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
          (ar, st, cur, ev', false) →
        certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev' =
          ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
        (∀ a b d e, ev' ≠ .Barrier a b d e) →
        StayTgt X entryCsr entryCsr pin c (cm k0) (ma k0) (pw k0) W σs (T.st k.1) (T.st k'.1) pi ci ar0 w0
          X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y psT ps' ev' ar2 st2 cur2) ∧
      (∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
          (hs : ci.val < X.segs.val.length)
          y psT lits ar st cur ev' ps' ar2 st2 st3 cur2 q q' Zn vn npin,
        TgtAt X pi ci ar0 w0 i y psT lits →
        Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
          (ar, st, cur, ev', false) →
        certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev' =
          ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
        BeamcProofs.CertCheck.Walk.Facts ar2 →
        smfStep { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
          ar2 ps' st2 ev' q st3 q' →
        (∃ w1 ar3 st0 stM env rd ar4 br bf trs sp ar4s st2s ps0 al smf0,
          StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st0 env rd lits ∧
          AliveRun X.f X.cert X.abi ci.val ar0 al ∧
          certcheck_mach.path_check.paired_results ar3 X.f X.cert.cut.paths.val[pi.val]
            X.cert.paths.val[pi.val] (alloc.vec.Vec.deref rd) = ok (some br, ar4) ∧
          certcheck_mach.path_check.term_results ar4 X.f (alloc.vec.Vec.deref br) = ok trs ∧
          BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st0 = ok stM ∧
          alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) X.bifs = ok bf ∧
          certcheck_mach.path_check.src_projs X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] = ok sp ∧
          certcheck_mach.path_check.apply_src_projs ar4 stM
            { startP env rd lits bf br trs al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp }
            ssa_sym.sym.NONE = ok (ar4s, st2s, ps0) ∧
          certcheck_mach.path_check.smf_cur_init ar4s X.f st2s (startBlkOf X.cert ci)
            X.cert.cut.paths.val[pi.val] = ok smf0 ∧
          WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
            { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
            (ar4s, st2s, { step := 0#u32, choice := 0#u32 },
              certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
            ps0 (smf0, w1) i y psT q) →
        BeamcProofs.CertCheck.Walk.CohAtP
          (CutEnvV X entryCsr pin (ma k0 pi ar0 w0) Zn npin
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
          Zn (Reads.ofState (seen X W ci (T.st k'.1)
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog (T.st k'.1)) (cm k0 pi ar0 w0) (ma k0 pi ar0 w0)
          vn npin ps'.lits (ar2, st2) →
        BeamcProofs.CertCheck.Walk.AliveIn ar2 ps' st2.epoch →
        (∀ a b cc, ev' = .Branch a b cc →
          SrcPart X c σs pi ci ar0 w0 psT vn (pw k0 pi ar0 w0) st2.epoch.val
            (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog (T.st k'.1)) npin)) →
        BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 vn →
        BeamcProofs.CertCheck.VnLane.VnLane vn →
        (∃ Es, SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
          X.cert.cut.paths.val[pi.val] Es ar2 q.1 ∧ Es.literal = X.link.literal ∧
          BeamcProofs.SsaSym.EnvTyped X.f Es ∧ X.SrcNames Es) →
        (∀ Es, SmfForEs X pi ci ar0 w0 psT Es →
          SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
            X.cert.cut.paths.val[pi.val] Es ar2 q.1) →
        BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st3 vn ∧
          (∀ v, ViewFacts X.f Zn npin ar2 st2 v → ViewFacts X.f Zn npin ar2 st3 v) ∧
          (∀ E ρ,
            BeamcProofs.RouteB.Checker.MachInv.PathVal (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) E ρ →
            E.valNode = vn →
            BeamcProofs.CertCheck.Walk.Pinned npin ar2.nodes.val.length ρ →
            BeamcProofs.CertCheck.LiveWalk.Cov E.live ar2 st2 →
            ViewFacts X.f Zn npin ar2 st2 E.view →
            (∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
            BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2 →
            BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st3) ∧
          (∃ Es, SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
            X.cert.cut.paths.val[pi.val] Es ar2 q'.1 ∧ Es.literal = X.link.literal ∧
            BeamcProofs.SsaSym.EnvTyped X.f Es ∧ X.SrcNames Es))

/-- **Before a path's last step, at a paired call** (named premise): each path's target half (`CallTgt`: BAR-TGT,
OPEN-SIDE, SRC-ROW-AT-DST), the prophecy `cm` at the slot the call opens (`SlotOpens`) and the call's row
(`call_move`'s `ret`; CUT-WORLD-AHEAD's `AheadX` after it). -/
def SrcCall (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (T : MTrace X mabi)
    (B : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (W : SegCalls)
    (cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (paths : List CPath) : Prop :=
  ∀ k0 entryCsr pin c π i σs k ev k' (p : CPath), T.ATrav B Cut E k0 i k → EmptyPos X W Cut c π i k →
    Inv X entryCsr pin (cm k0) (ma k0) (pw k0) W c π i σs (T.st k.1) → p ∈ paths →
    Extends p c π i → OnArm X entryCsr pin c π i p (T.st k.1) → AheadX X σs (T.st k.1) →
    (semOfTrace X mabi T B E).tgtStep k ev k' → i + 1 < p.shape.len → p.shape.src i = true →
    NoArithAt X c (push π i (p.choice i)) i ∧
    (∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
        step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
      InvBody X entryCsr pin c (cm k0) (ma k0) (pw k0) W σs (T.st k.1) pi ci ar0 w0 y psT →
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, .Barrier step op imm args, false) →
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
      CallTgt X entryCsr entryCsr pin c (cm k0) (ma k0) (pw k0) W σs (T.st k.1) (T.st k'.1) pi ci ar0 w0
        X.segs.val[ci.val] y psT ps' ar st cur step ar2 st2 cur2 ∧
      ∃ RR H, pw k0 pi = pwOf X RR H ci pi ∧
        H (i + 1) = BeamcProofs.Sim.MachEv.heapView X.arch X.prog (T.st k'.1) ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen X W ci (T.st k'.1) (restart ar2 st2 cur2)).m) ∧
    SlotOpens X c (cm k0) (push π i (p.choice i)) i (T.st k'.1) ∧
    ∀ (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 → AtBarrier X.f X.base σ1 → ProcKeep σs σ1 →
      ∃ e σ', BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) σ1 = .next e σ' ∧
        eraseInternalEvents e = (semOfTrace X mabi T B E).erase ev ∧ AheadX X σ' (T.st k'.1) ∧
        ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
          ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
            step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
          Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
            (ar, st, cur, .Barrier step op imm args, false) →
          certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
            ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
            CallEnd X (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog (T.st k'.1))
              (Reads.ofState (seen X W ci (T.st k'.1) (restart ar2 st2 cur2)).m) st2 bar.results.val σ1 σ'

/-- **A path's last step** (named premise, CUT-P-ENDS): the source's rest of the path, into the end cut's contract or
the exit. -/
def SrcLast (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (T : MTrace X mabi)
    (B : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (W : SegCalls)
    (cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (paths : List CPath)
    (Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop) : Prop :=
  ∀ k0 entryCsr pin c π i σs k ev k' (p : CPath), T.ATrav B Cut E k0 i k → EmptyPos X W Cut c π i k →
    Inv X entryCsr pin (cm k0) (ma k0) (pw k0) W c π i σs (T.st k.1) → p ∈ paths →
    Extends p c π i → OnArm X entryCsr pin c π i p (T.st k.1) → AheadX X σs (T.st k.1) →
    (semOfTrace X mabi T B E).tgtStep k ev k' → ¬ i + 1 < p.shape.len →
    ∃ σs' evs, (semOfTrace X mabi T B E).erase evs = (semOfTrace X mabi T B E).erase ev ∧
      (if p.shape.src i then (semOfTrace X mabi T B E).SrcPlus σs evs σs'
       else σs' = σs ∧ evs = []) ∧
      ((Cut k' ∧ ∃ entryCsr' pin', CutContract X entryCsr' pin' p.shape.endCut σs' (T.st k'.1) ∧
          AheadX X σs' (T.st k'.1)) ∨
        Exit σs' (T.st k'.1))

/-- **Every accepted run of the step moves the source as the listed path says.** -/
theorem src_of_run {X : CutCtx World} {paths : List CPath} (hP : PathsOf X paths) {p : CPath} (hp : p ∈ paths)
    {c : Nat} {π : Nat → Nat} {i : Nat} (hext : Extends p c π i) {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {tr : List (Nat × Nat)}
    (hr : RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr) (hsg : ci.val < X.segs.val.length) :
    ∃ moves, p.shape.src i = srcAt X.segs.val[ci.val] tr moves i := by
  obtain ⟨x, c1, hx, hs, t, -, r, rfl⟩ := (hP p).mp hp
  obtain ⟨e1, l1, ch1⟩ := hext
  obtain ⟨hci, -, ⟨hpc, hsg', r'⟩, hlt, hpre⟩ := hr
  simp only [cpathOf] at e1 l1 ch1 hpre ⊢
  have e : c1 = ci.val := by omega
  subst e
  refine ⟨_, (shape_determined r r' (fun _ => rfl) l1 (by omega) ?_).1⟩
  intro j hj
  rw [hpre j (by omega)]
  unfold push
  split
  · rename_i h; rw [h]
  · exact ch1 j (by omega)

/-- **A listed path is an accepted run of its step.** -/
theorem run_of_listed {X : CutCtx World} {paths : List CPath} (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0) {p : CPath} (hp : p ∈ paths)
    {c : Nat} {π : Nat → Nat} {i : Nat} (hext : Extends p c π i) (hlt : i + 1 < p.shape.len) :
    ∃ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr := by
  obtain ⟨x, c1, hx, hs, t, po, r, rfl⟩ := (hP p).mp hp
  obtain ⟨pi, ci, ar0, w0, rfl, rfl, hA⟩ := acc x c1 hs po
  obtain ⟨e1, l1, ch1⟩ := hext
  simp only [cpathOf] at e1 l1 ch1 hlt ⊢
  refine ⟨pi, ci, ar0, w0, t, by omega, hA, ⟨hx, hs, r⟩, hlt, ?_⟩
  intro j hj
  unfold push
  split
  · rename_i h; rw [h]
  · exact ch1 j (by omega)

/-- **Where the listed path keeps the source, no accepted run of the step sees a `Barrier`.** -/
theorem noBarrier_of_stay {X : CutCtx World} {paths : List CPath} (hP : PathsOf X paths) {p : CPath} (hp : p ∈ paths)
    {c : Nat} {π : Nat → Nat} {i : Nat} (hext : Extends p c π i) (hsrc : p.shape.src i = false) {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {tr : List (Nat × Nat)}
    (hr : RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hs : ci.val < X.segs.val.length) {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) : ∀ a b d e, ev ≠ .Barrier a b d e := by
  intro a b d e he
  obtain ⟨moves, hm⟩ := src_of_run hP hp hext hr hs
  have := (srcAt_iff hr.2.2.1 ht hs hi (fun _ => nobad_of_event hr.2.2.1 ht hpc hs hi hte)
    (by have := hr.2.2.2.1; omega) moves).mpr ⟨rfl, a, b, d, e, he⟩
  rw [← hm, hsrc] at this
  cases this

/-- **`EventPrem` at one accepted run's event where the source stays**, from what the machine owes it (`StayTgt`). -/
theorem eventPrem_stay (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} {paths : List CPath} (hP : PathsOf X paths)
    {p : CPath} (hp : p ∈ paths) {c : Nat} {π : Nat → Nat} {i : Nat} (hext : Extends p c π i)
    (hsrc : p.shape.src i = false) {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (hr : RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
      {entryCsr entryCsr' : Nat → BitVec 64}
    {pin : EntryPin} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {y : WState} {psT ps' : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa : Facts ar2)
    (prem : (∀ a b d e, ev ≠ .Barrier a b d e) →
      StayTgt X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y psT ps' ev ar2 st2 cur2) :
    EventPrem X entryCsr entryCsr' pin c cm ma pw W σs σs σt σt' pi ci ar0 w0 X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y psT ps' ar st cur ev ar2 st2 cur2 := by
  have nbar := noBarrier_of_stay hP hp hext hsrc hr hpc hs ht hi hte
  have P := stayPrem_of R0 gcG ht hs hb hi hte fa nbar (prem nbar)
  exact
    { nobad := nobad_of_event hr.2.2.1 ht hpc hs hi hte
      nofail := P.nofail
      smfEs := fun hnbB arS psS Es vn hety hlit hnames hvl hdead heps arS0 psS0 wS0 hsS hsrcS hterms hco' hEs => by
        have h := prem nbar
        rcases event_cases hte (nobad_of_event hr.2.2.1 ht hpc hs hi hte) P.nofail with
          ⟨a, o, im, xs, rfl⟩ | ⟨k, rfl⟩ | ⟨a, cc, t, rfl⟩
        · exact absurd rfl (hnbB _ _ _ _)
        · exact smfForEs_of_nonbranch R0 gcG ht hpc hs hi hte (by simp)
            (BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow hi
              (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte)).1
            (by
              have hr := BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R0 hte
              cases hr with
              | same ng _ _ _ => exact absurd rfl (ng _)
              | lit _ _ _ ng _ _ _ _ _ _ _ => exact absurd rfl (ng _)
              | gc _ _ _ _ _ _ _ hlit hbar _ ha => simp [measureP, hlit, hbar, ha])
            hEs
        · exact h.smfBr a cc t rfl arS psS Es vn hety hlit hnames hvl hdead heps arS0 psS0 wS0 hsS hsrcS hterms hco' hEs
      br := P.br
      op := P.op
      mv := P.mv
      gc := fun k hk => ⟨rfl, P.gc k hk⟩
      bar := fun a b d e he => absurd he (nbar a b d e) }

/-- **What the machine and the call's row owe at a paired call** (`SrcCall`'s conclusion at one step), over the step's
accepted runs: `na`, the call is no arithmetic one; `tgt`, each one's target half; `ret`, where the source is when the call has returned (`Q`: past the
row, `Moved`, or still at a tail BIF's) and what every path reads of its answer. -/
structure CallRuns (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls) (π' : Nat → Nat) (i : Nat)
    (σs : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (Q : State World → State World → Prop) : Prop where
  na : NoArithAt X c π' i
  tgt : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
      step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
    InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false) →
    certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
    CallTgt X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] y psT ps' ar st cur step
      ar2 st2 cur2 ∧
    ∃ RR H, pw pi = pwOf X RR H ci pi ∧ H (i + 1) = BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt' ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m
  ret : ∀ (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace),
    ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 → AtBarrier X.f X.base σ1 → ProcKeep σs σ1 →
    ∃ σ', Q σ1 σ' ∧
      ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
          step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
        Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
          (ar, st, cur, .Barrier step op imm args, false) →
        certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
          ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          CallEnd X (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
            (Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m) st2 bar.results.val σ1 σ'

/-- **At a paired call every accepted run of the step sees an event, and it is a `Barrier`.** -/
theorem barrier_of_move {X : CutCtx World} {paths : List CPath} (hP : PathsOf X paths) {p : CPath} (hp : p ∈ paths)
    {c : Nat} {π : Nat → Nat} {i : Nat} (hext : Extends p c π i) (hsrc : p.shape.src i = true) {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {tr : List (Nat × Nat)}
    (hr : RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr) (hs : ci.val < X.segs.val.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {ch : Slice Std.U32} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' : certcheck_mach.MState}
    {cur' : certcheck_mach.Cursor} {ev' : certcheck_mach.Ev} {run' : Bool}
    (hi : Iter X.segs.val[ci.val] ch y (ar', st', cur', ev', run')) (nb : run' = false → ∀ k, ev' ≠ .Bad k) :
    run' = false ∧ ∃ a b d e, ev' = .Barrier a b d e := by
  obtain ⟨moves, hm⟩ := src_of_run hP hp hext hr hs
  exact (srcAt_iff hr.2.2.1 ht hs hi nb (by have := hr.2.2.2.1; omega) moves).mp (hm.symm.trans hsrc)

/-- **The source's move at a paired call of a listed path** (`call_move` at the path's step): the silent run to the
call's row, where it is after the call, and every accepted run's `EventPrem` there. -/
theorem call_at (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} (S : CallStat X) {paths : List CPath}
    (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0)
    {p : CPath} (hp : p ∈ paths) {c : Nat} {π : Nat → Nat} {i : Nat} (hext : Extends p c π i)
    (hlt : i + 1 < p.shape.len) (hsrc : p.shape.src i = true) {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {Q : State World → State World → Prop}
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt)
    (runs : CallRuns X entryCsr entryCsr' pin c cm ma pw W (push π i (p.choice i)) i σs σt σt' Q) :
    ∃ σ1 tr1 σ', ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧ eraseInternalEvents tr1 = [] ∧
      ProcKeep σs σ1 ∧ Q σ1 σ' ∧
      ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur ev' ps'
          ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
        InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
        Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
          (ar, st, cur, ev', false) →
        certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev' =
          ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
        (AtTail X σ1 ↔ LeftAt X c pi ci ar0 w0 ps'.bars.val.length) ∧
        EventPrem X entryCsr entryCsr' pin c cm ma pw W σs σ' σt σt' pi ci ar0 w0 X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y psT ps' ar st cur ev' ar2 st2 cur2 := by
  obtain ⟨pi, ci, ar0, w0, tr, hr⟩ := run_of_listed hP acc hp hext hlt
  obtain ⟨hpc, hsg, -⟩ := id hr.2.2.1
  obtain ⟨moves, hm⟩ := src_of_run hP hp hext hr hsg
  obtain ⟨σ1, tr1, σ', run, er1, pk, hQ, evt⟩ := call_move R0 gcG S hI
    (fun j hj => by unfold push; rw [if_neg (by omega)]) runs.na hr hpc hsg (hm.symm.trans hsrc)
    (fun pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hb hi hte fa => by
      have h := runs.tgt pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hb hi
        hte fa
      exact ⟨callPrem_of R0 gcG hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hs hb hi hte fa h.1, h.2⟩) runs.ret
  refine ⟨σ1, tr1, σ', run, er1, pk, hQ, ?_⟩
  intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev' ps' ar2 st2 cur2 ht hb hi hte fa
  obtain ⟨-, _, _, _, _, rfl⟩ := barrier_of_move hP hp hext hsrc hr hs ht hi
    (fun _ => nobad_of_event hr.2.2.1 ht hpc hs hi hte)
  exact evt pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur _ _ _ _ ps' ar2 st2 cur2 ht hb hi hte fa

/-- **SRC-MOVE** from the three kinds of step. -/
theorem srcMove_of (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} (S : CallStat X)
    {mabi : BeamcProofs.Sim.MachEv.Abi} {T : MTrace X mabi} {B : Nat → Prop} {Cut : Nat × Nat → Prop}
    {E : Nat → Nat} {W : SegCalls} {cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {paths : List CPath}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop} (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0)
    (stay : SrcStay X mabi T B Cut E W cm ma pw paths) (call : SrcCall X mabi T B Cut E W cm ma pw paths)
    (last : SrcLast X mabi T B Cut E W cm ma pw paths Exit) :
    SrcMove X mabi T B Cut E W cm ma pw paths Exit := by
  intro k0 entryCsr pin c π i σs k ev k' p htv hat hI hp hext harm hA hstep
  by_cases hlt : i + 1 < p.shape.len
  · cases hsrc : p.shape.src i with
    | false =>
      obtain ⟨her, hA', prem, hsmfFacts⟩ := stay k0 entryCsr pin c π i σs k ev k' p htv hat hI hp hext harm hA hstep hlt hsrc
      refine ⟨σs, [], ((semOfTrace X mabi T B E).erase_nil).trans her.symm,
        by rw [if_neg Bool.false_ne_true]; exact ⟨rfl, rfl⟩, fun _ => ⟨hA', ?_, ?_, hsmfFacts⟩,
        fun h => absurd hlt h⟩
      · intros; rfl
      · intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev' ps' ar2 st2 cur2 ht hb hi hte fa
        exact eventPrem_stay R0 gcG hP hp hext hsrc hr hpc hs ht hb hi hte fa
          (prem pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev' ps' ar2 st2 cur2 ht hb hi hte fa)
    | true =>
      obtain ⟨na, prem, -, ret⟩ := call k0 entryCsr pin c π i σs k ev k' p htv hat hI hp hext harm hA hstep hlt hsrc
      obtain ⟨σ1, tr1, σ', run, er1, -, ⟨e, hres, her, hA'⟩, evt⟩ :=
        call_at (Q := Moved X (T.st k'.1) ev) R0 gcG S hP acc hp hext hlt hsrc hI ⟨na, prem, fun σ1 tr1 h1 h2 h3 => by
          obtain ⟨e, σ', a, b, c, d⟩ := ret σ1 tr1 h1 h2 h3
          exact ⟨σ', ⟨e, a, b, c⟩, d⟩⟩
      have her : eraseInternalEvents (tr1 ++ e) = eraseInternalEvents ev := by
        simp [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er1, her]
      refine ⟨σ', List.append tr1 e, her, ?_, fun _ => ⟨hA', ?_, fun pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev'
        ps' ar2 st2 cur2 ht hb hi hte fa => (evt pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev' ps' ar2 st2 cur2
          ht hb hi hte fa).2, ?_⟩, fun h => absurd hlt h⟩
      · rw [if_pos rfl]
        exact srcPlus_of run hres
      · intro pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy'
        exfalso
        obtain ⟨ar', st', cur', ev', run'⟩ := y'
        simp only at hy'
        subst hy'
        cases (barrier_of_move hP hp hext hsrc hr hs ht hi (fun h => by cases h)).1
      · intro pi ci ar0 w0 tr hr hpc hpx hs y psT lits ar st cur ev' ps' ar2 st2 st3 cur2 q q' Zn vn npin
          ht hi hte _ hsmf _ _ _ _ hnf _ hsmfDen _
        obtain ⟨_, _, _, _, rfl⟩ := (barrier_of_move hP hp hext hsrc hr hs ht hi
          (fun _ => nobad_of_event hr.2.2.1 ht hpc hs hi hte)).2
        obtain ⟨hq1, hst3⟩ := hsmf.nonbranch (fun _ _ _ h => by cases h)
        rw [hq1, hst3]
        exact ⟨hnf, fun _ h => h, fun _ _ _ _ _ _ _ _ h => h, hsmfDen⟩
  · obtain ⟨σs', evs, her, hsrc, hend⟩ := last k0 entryCsr pin c π i σs k ev k' p htv hat hI hp hext harm hA hstep hlt
    exact ⟨σs', evs, her, hsrc, fun h => absurd h hlt, fun _ => hend⟩

end BeamcProofs.CertCheck.CallMove
