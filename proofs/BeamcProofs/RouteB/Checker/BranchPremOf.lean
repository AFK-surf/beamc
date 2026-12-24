import BeamcProofs.CertCheck.BranchFactsOf
import BeamcProofs.CertCheck.EventStep
import BeamcProofs.CertCheck.NoNewValue
import BeamcProofs.RouteB.Checker.BranchHopOf

/-!
# What `StepSrc.event` is given at a branch (BRANCH-HOP; LV)

`branchPrem_of`: `BranchPrem` whole, at a `Branch` event before an accepted path's last step, for `SrcMove`'s `br`
(`SrcMoveOf.SrcStay`). The machine half is `branchHop_event`. Its choice is `OnArm`'s: `ArmTaken` speaks of the word of
the condition's node under a coherent valuation, `InvBody` has one, and the word is the machine's condition
(`choice_of_armTaken`). BRANCH-FACTS is `BranchFactsOf.branchFactsAt_of`. Named premise besides `branchHop_event`'s:
that the walk's arena grew from the producer's and from the one `check_segment` read (ON-ARM's `pre`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.BranchHopOf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.CutChecked (ArmTaken)
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.MachInv (wArena optWord)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **The choice the walk took is the machine's** (`branchHop_event`'s `arm`), where the flags define the condition. -/
theorem choice_of_armTaken {g : Nat} (T : TableOf P g) (no : (P.W g).arF.overflow = false)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {σs : FullMachine.State World} {σt : MachEv.State World}
    {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    (hs : ci.val < (P.X g).segs.val.length) (pre : (P.W g).arF.nodes.val <+: y.1.nodes.val)
    (hb : InvBody (P.X g) entryCsr pin c cm ma pw (P.W g) σs σt pi ci ar0 w0 y psT) {choices : Slice U32}
    (arm : ArmTaken (P.X g) entryCsr pin σt (P.X g).segs.val[ci.val] choices y)
    {stp : opt_verify.seg.SymStep} {cd th el : U32}
    (hstp : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp) (hk : stp.kind = .Branch cd th el)
    {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {cond : beamc_core.mach.Cond} {l : U32} {b : Bool} {ch : U32}
    (hc : (P.W g).C ci y.2.2.1.step.val = some ca) (hop : ca.op = .Jcc cond l)
    (hch : choices.val[y.2.2.1.choice.val]? = some ch) (hcd : σt.m.condition cond = some b) :
    b = decide (ch.val = 0) := by
  obtain ⟨Zn, vn, npin, hco, -⟩ := hb
  have here : seen (P.X g) (P.W g) ci σt y = σt := by
    refine if_neg ?_
    rintro ⟨c1, h1, ⟨-, _, _, _, _, -, h, -⟩, -⟩
    rw [hc] at h1
    cases h1
    rw [hop] at h
    cases h
  rw [here] at hco
  obtain ⟨-, -, -, -, E, ρ, φ, hcoh, -, -, -, -, -, -, -, -, -, -, hp⟩ := hco
  have w := (arm stp ch hstp hch Zn E ρ φ hcoh hp.1).1 cd th el hk
  obtain ⟨c', cond', l', hc', hop', hw⟩ := branch_evalC (T.inv ci hs) no hstp hk pre
  rw [hc] at hc'
  cases hc'
  rw [hop] at hop'
  cases hop'
  rw [hw E ρ σt.m, hcd] at w
  generalize decide (ch.val = 0) = d at w ⊢
  cases b <;> cases d <;> first | rfl | (simp [optWord, boolWord] at w)

/-- **`BranchPrem`** at a `Branch` event before an accepted path's last step. -/
theorem branchPrem_of {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
      P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (hg : g < P.nfun) (F : FnFacts P g) (T : TableOf P g) {k k' : Nat} (hlt : k < k') (hin : InLen τ.len k')
    (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (E0 : EntryLabel P g)
    (R : BranchRun P τ.st k)
    -- the accepted path, at its step `i`
    {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted (P.X g) pi ci ar0 w0) (ct : PathTrace (P.X g) pi ci tr) {i : Nat} (hi1 : i + 1 < tr.length)
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt (P.X g) pi ci ar0 w0 i y psT lits) (hpc : pi.val < (P.X g).cert.cut.paths.val.length)
    (hs : ci.val < (P.X g).segs.val.length)
    -- the producer's arena, and the one the segment's check read
    (no : (P.W g).arF.overflow = false) (preF : (P.W g).arF.nodes.val <+: y.1.nodes.val)
    {arC : BeamcCore.Opt.ssa_sym.sym.Arena} (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena arC)) (preC : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC (P.X g).segs.val[ci.val] = ok true)
    -- the invariant before the event, and the event
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {σs : FullMachine.State World}
    (hb : InvBody (P.X g) entryCsr pin c cm ma pw (P.W g) σs (τ.st k) pi ci ar0 w0 y psT)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step cc : U32} {taken : Bool} {ps' : certcheck_mach.path_check.P}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter (P.X g).segs.val[ci.val]
      (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Branch step cc taken, false))
    (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Branch step cc taken) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa : Facts ar2)
    (arm : ArmTaken (P.X g) entryCsr pin (τ.st k) (P.X g).segs.val[ci.val]
      (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y) :
    BranchPrem (P.X g) entryCsr pin c (cm pi ar0 w0) (ma pi ar0 w0) (pw pi ar0 w0) (P.W g) pi ci ar0 w0 σs σs (τ.st k)
        (τ.st k')
      (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT cc taken := by
  obtain ⟨n1, n2⟩ := BeamcProofs.CertCheck.NoNewValue.event_noNew (Reads.ofState (τ.st k).m) hA ct hi1 ht hpc hs hi hte
  have g1 := BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow hi (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte)
  have g2 := BeamcProofs.CertCheck.CutWalk.tgt_event_grow
    (BeamcProofs.CertCheck.CutWalk.barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
  have tpc : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
    exact h
  refine ⟨rfl, arm, fun stp cond th el hstp hk => ?_,
    BeamcProofs.CertCheck.NoNewValue.NoNewVal.trans n1 n2 (BeamcProofs.CertCheck.Coh.wArena_prefix g2.1),
    BeamcProofs.CertCheck.BranchFactsOf.branchFactsAt_of BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows hA ht
      (BeamcProofs.RouteB.Checker.Walk.iter_running hi) cc taken st2,
    branchHop_event h0 hz thunk hg F T hlt hin hB nB E0 R hs tpc chk hi hte
      fun stp cd th el ca cond l b ch hstp hk hc hop hch hcd =>
        choice_of_armTaken T no hs preF hb arm hstp hk hc hop hch hcd⟩
  refine BeamcProofs.CertCheck.NoNewValue.cnd_of_check wf chk preC hstp hk fun e => ?_
  -- the condition is a node, so it is not `NONE`
  obtain ⟨_, _, _, _, _, -, -, -, -, hn⟩ := step_branch (T.inv ci hs) no hstp hk
  have h1 := (List.getElem?_eq_some_iff.mp hn).1
  have h2 := preF.length_le
  have h3 := (g1.1.trans g2.1).length_le
  have h4 := fa.2.2.2.1
  dsimp only at h3 h4
  rw [e, seg_none_u32] at h1
  omega

end BeamcProofs.RouteB.Checker.BranchHopOf
