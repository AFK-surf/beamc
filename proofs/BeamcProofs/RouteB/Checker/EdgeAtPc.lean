import BeamcProofs.RouteB.Checker.MacroPred
import BeamcProofs.RouteB.Checker.WalkPos
import BeamcProofs.CertCheck.JccSteps
import BeamcProofs.CertCheck.SegprodFold

/-!
# The machine at a `Jcc`'s cut edge (EDGE-AT-PC, the premise `hpc` of `JccSteps.edgeAt_of`; LV)

When the walk is at the `End Edge` a `Jcc` call pushed, the machine is at the `Label` that edge leads to
(`CutWalk.EdgeAt`): after a taken branch it is the branch's own label (`edgeAt_taken`), after a cold stub the label
the stub jumps back to (`edgeAt_back`). The edge is a cut's, so the producer's position of the label is where the
function binds it (`FnFacts.edgePc`).
-/

namespace BeamcProofs.RouteB.Checker.EdgeAtPc

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.JccSteps (edgeAt_of inCall_end jcc_end)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {World : Type}

/-- A `Jcc`'s edge leads to one label. -/
theorem edgeLabel_unique {W : SegCalls} {c : Call W.mf W.sigs W.atoms} {l a b : U32}
    (h1 : EdgeLabel W c l a) (h2 : EdgeLabel W c l b) : a = b := by
  rcases h1 with ⟨h1, e1⟩ | ⟨sb, h1, e1⟩ <;> rcases h2 with ⟨h2, e2⟩ | ⟨sb', h2, e2⟩ <;>
    rw [h1] at h2 <;> cases Result.ok_injective h2 <;> exact e1.trans e2.symm

section
variable {P : WProg World} {mabi : MachEv.Abi} {g : Nat} (F : FnFacts P g) {ci : Usize}
  (hs : ci.val < (P.X g).segs.val.length)
  (I : Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 (P.X g).segs.val[ci.val].steps.val (P.W g).arF
    ((P.W g).C ci))
  {y : BeamcProofs.RouteB.Checker.Walk.WState} {a : SymStep}
  (ha : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) (hk : a.kind = .End)
  {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci y.2.2.1.step.val = some c)
  {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l)
  {σt : MachEv.State World} (hf : σt.func = g)
include F hs I ha hk hc ho hf

/-- **At the edge's `Label` the walk position is `EdgeAt`.** -/
theorem edgeAt_at {l' : U32} (hel : EdgeLabel (P.W g) c l l') (hop : opOf P σt = some (.Label l')) :
    EdgeAt (P.W g) c σt c.sp y := by
  refine edgeAt_of I ha hk hc ho fun l1 h1 => ?_
  obtain ⟨lo, b, hb, hbk⟩ := inCall_end I ha hk hc ho
  obtain ⟨-, l2, _, e, _, hl, -, -, -, hcc, ⟨hne, -⟩, -, -⟩ := jcc_end c ho lo hb hbk
  have h2 : EdgeLabel (P.W g) c l l2 := by
    rcases hl with ⟨h1, h2, -⟩ | ⟨sb, h1, h2, -⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨sb, h1, h2⟩
  rw [edgeLabel_unique h2 hel] at hcc
  rw [edgeLabel_unique h1 hel]
  have hat : (P.W g).mf.ops.val[σt.m.pc]? = some (.Label l') := by
    have h := hop
    unfold opOf MachEv.Prog.opAt at h
    rw [hf, F.code] at h
    exact h
  exact (F.edgePc ci hs _ c l' e _ hc hcc hne hat).symm

/-- **After a taken `Jcc` to a cut** (no cold stub at its label). -/
theorem edgeAt_taken {σ : MachEv.State World} {tr : BeamcProofs.Spec.Trace}
    (step : MachEvStep P.arch mabi P.prog P.tbl P.runtime σ tr σt)
    (hop : P.prog.opAt σ.func σ.m.pc = some (.Jcc cond l)) (hcond : σ.m.condition cond = some true)
    (noStub : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok none) :
    EdgeAt (P.W g) c σt c.sp y :=
  edgeAt_at F hs I ha hk hc ho hf
    (.inl ⟨(BeamcProofs.CertCheck.SegprodTrace.stub_at_congr (I.ok _ _ hc).pb.2 l).trans noStub, rfl⟩)
    (MacroPred.jccTaken_label step hop hcond)

/-- **Back from a cold stub whose way back is a cut**, whether the `Jcc` was taken or not. -/
theorem edgeAt_back {sb : mach_verify.segprod.Stub}
    (stub : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb)) (back : AtBack P σt sb) :
    EdgeAt (P.W g) c σt c.sp y :=
  edgeAt_at F hs I ha hk hc ho hf
    (.inr ⟨sb, (BeamcProofs.CertCheck.SegprodTrace.stub_at_congr (I.ok _ _ hc).pb.2 l).trans stub, rfl⟩) back

end

/-- **After a taken `handler_jcc` to a cut** (walk sits on the `Float [Reg cret := NONE]` clobber at
`len + 1`, right before `End Edge` at `len + 2`). -/
theorem edgeAt_taken_clob {P : WProg World} {mabi : MachEv.Abi} {g : Nat} (F : FnFacts P g) {ci : Usize}
    (hs : ci.val < (P.X g).segs.val.length)
    (I : Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 (P.X g).segs.val[ci.val].steps.val (P.W g).arF
      ((P.W g).C ci))
    {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci y.2.2.1.step.val = some c)
    {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l)
    {σt : MachEv.State World} (hf : σt.func = g)
    (hj : y.2.2.1.step.val = c.pB.steps.val.length + 1)
    {b b' : opt_verify.seg.SymStep}
    (hb : c.pA.steps.val[y.2.2.1.step.val]? = some b) (hbk : b.kind = .Float)
    (hb' : c.pA.steps.val[y.2.2.1.step.val + 1]? = some b') (hb'k : b'.kind = .End)
    {σ : MachEv.State World} {tr : BeamcProofs.Spec.Trace}
    (step : MachEvStep P.arch mabi P.prog P.tbl P.runtime σ tr σt)
    (hop : P.prog.opAt σ.func σ.m.pc = some (.Jcc cond l)) (hcond : σ.m.condition cond = some true)
    (noStub : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok none) :
    EdgeAt (P.W g) c σt c.sp y := by
  obtain ⟨hr, l2, _, e, _, hl, -, -, -, hcc, ⟨hne, -⟩, -, -⟩ := jcc_end c ho (by omega) hb' hb'k
  have h1 : EdgeLabel (P.W g) c l l :=
    .inl ⟨(BeamcProofs.CertCheck.SegprodTrace.stub_at_congr (I.ok _ _ hc).pb.2 l).trans noStub, rfl⟩
  have h2 : EdgeLabel (P.W g) c l l2 := by
    rcases hl with ⟨h1', h2', -⟩ | ⟨sb, h1', h2', -⟩
    · exact .inl ⟨h1', h2'⟩
    · exact .inr ⟨sb, h1', h2'⟩
  rw [edgeLabel_unique h2 h1] at hcc
  have hat : (P.W g).mf.ops.val[σt.m.pc]? = some (.Label l) := by
    have h := MacroPred.jccTaken_label step hop hcond
    unfold opOf MachEv.Prog.opAt at h
    rw [hf, F.code] at h
    exact h
  exact ⟨.inr ⟨hr, ⟨cond, l, ho⟩, hj, b, b', hb, hbk, hb', hb'k⟩, rfl, cond, l, l, ho, h1,
    (F.edgePc ci hs _ c l e _ hc hcc hne hat).symm⟩

end BeamcProofs.RouteB.Checker.EdgeAtPc
