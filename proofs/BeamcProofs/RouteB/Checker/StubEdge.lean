import BeamcProofs.CertCheck.OpenTgt
import BeamcProofs.RouteB.Checker.EdgeAtPc

/-!
# `TgtPc` back from a cold stub whose way back is a cut (OPEN-SIDE with EDGE-AT-PC; LV)

After the `Gc` event of a `Jcc` to a cold stub the walk restarts at the call's `End Edge`, where the stub's `back` is a
cut, and the machine is at that cut's `Label`, whether the `Jcc` was taken or not. `tgtPc_stubEdge` puts the machine's
half (`OpenTgt.tgtPc_backEdge`) and the edge's position (`EdgeAtPc.edgeAt_back`) together: `StayTgt.pc` at such a step.
-/

namespace BeamcProofs.RouteB.Checker.StubEdge

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.OpenTgt (BackAtPc tgtPc_backEdge)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.Sim

variable {World : Type}

/-- **`TgtPc` at the restart behind a cold stub that comes back at a cut.** -/
theorem tgtPc_stubEdge {P : WProg World} {g : Nat} (F : FnFacts P g) {pin : EntryPin} {ci : Usize}
    {σt σt' : MachEv.State World} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (ht : TgtPc (P.X g) (P.W g) pin ci σt y)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci y.2.2.1.step.val = some c)
    (spR : c.pB.ri.sp.val = (P.X g).arch.spReg) (ctxR : c.pB.ri.ctx.val = (P.X g).arch.ctxReg)
    {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l) {sb : mach_verify.segprod.Stub}
    (stub : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb))
    -- the event's step is no `End`, the restart's is
    {a a' : SymStep} (hs : ci.val < (P.X g).segs.val.length)
    (ha : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) (hk : a.kind ≠ .End)
    (hc' : (P.W g).C ci y'.2.2.1.step.val = some c)
    (ha' : (P.X g).segs.val[ci.val].steps.val[y'.2.2.1.step.val]? = some a') (hk' : a'.kind = .End)
    {p : Nat} (back : BackAtPc (P.X g) σt σt' c.sp p) (at' : AtBack P σt' sb) :
    TgtPc (P.X g) (P.W g) pin ci σt' y' := by
  obtain ⟨hf, _, _, _, -, I, -⟩ := id ht
  have hg : σt'.func = g := back.func.trans (hf.trans F.func)
  have nEnd : ¬ EndOp c.op := by rw [ho]; simp [EndOp]
  have nT : ¬ TailRes (P.W g) c := by
    exact fun t => t.2.1.ne_jcc _ _ ho
  have nE : ¬ EdgeStep (P.W g) c y.2.2.1.step.val ∧ ¬ HandlerClobStep (P.W g) c y.2.2.1.step.val := by
    refine ⟨?_, ?_⟩
    · rintro ⟨hr, -, b, hb, hbk⟩
      obtain ⟨c1, hc1, o, -⟩ := I.get _ _ ha
      rw [hc] at hc1
      cases hc1
      cases o with
      | stepped hst _ _ _ => rw [hr] at hst; cases hst
      | inCall _ hb' same _ =>
        rw [hb] at hb'
        cases hb'
        have s := same.1
        rw [hbk] at s
        exact hk (kind_of_skel s (fun _ _ _ h => by cases h))
    · rintro ⟨hr, -, -, b, -, hb, hbk, -⟩
      obtain ⟨c1, hc1, o, -⟩ := I.get _ _ ha
      rw [hc] at hc1
      cases hc1
      cases o with
      | stepped hst _ _ _ => rw [hr] at hst; cases hst
      | inCall _ hb' same _ =>
        rw [hb] at hb'
        cases hb'
        have s := same.1
        rw [hbk] at s
        have := kind_of_skel s (fun _ _ _ h => by cases h)
        cases this.symm.trans hk
  exact tgtPc_backEdge ht hc spR ctxR nEnd nT nE hc'
    (EdgeAtPc.edgeAt_back F hs I ha' hk' hc' ho hg stub at') back

end BeamcProofs.RouteB.Checker.StubEdge
