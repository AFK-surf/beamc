import BeamcProofs.CertCheck.TailLandOf
import BeamcProofs.CertCheck.TailSaved

/-! # `TailCoh.tail_eff` from the producer's table (TAIL-COH, SEGPROD, P4)

The premises of `tail_eff` at a silent step of a tail resolver call, discharged: the step is the call's
`Float` (`tail_float_pos`), its writes are the producer's `frame_exit_writes` at the call's offset
(`tail_float_writes`), the machine is at the `FrameExit`, and the saved-CSR facts are `TailSaved`'s. -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.TailCohOf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace (Call Inv TailCall Grows intern_grows')
open BeamcProofs.CertCheck.SegprodSound (StepEffectPin XA CS ovf_of_grows)
open BeamcProofs.SsaSym.W
open BeamcProofs.Sim (MachEvStep)
open BeamcProofs.Sim.MachEv (Arch Prog)
open BeamcProofs.RouteB.Checker.MachInv (wArena)

/-- **The `Float` of a tail resolver call writes the producer's frame-exit reloads**, at the call's
offset, interned in an arena the segment's extends (`one_op_applyMfaPacked_tail`). -/
theorem tail_float_writes {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {steps : List opt_verify.seg.SymStep}
    {arF : XA} {C : Nat → Option (Call mf sigs atoms)} (I : Inv mf sigs atoms p0 steps arF C)
    {j : Nat} {c : Call mf sigs atoms} (hc : C j = some c) (ht : TailCall c)
    (hj : j = c.pB.steps.val.length + 1) {a : opt_verify.seg.SymStep} (ha : steps[j]? = some a) :
    ∃ ar ar', mach_verify.segprod.frame_exit_writes mf ar c.sp (UScalar.hcast .I64 mf.frame_size) =
        ok (a.writes, ar') ∧ Grows ar' arF := by
  obtain ⟨hr, func, k, hf, hop⟩ := ht
  have heq := c.eq
  rw [hr, hop] at heq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, ar3, ar4, _, _, _, _, _, hfw, _, hin, _, _, _, _, _, _, s1, _⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_tail hf heq
  obtain ⟨c', hc', o, -⟩ := I.get j a ha
  rw [hc] at hc'
  cases hc'
  cases o with
  | stepped hr' _ _ _ => rw [hr] at hr'; cases hr'
  | @inCall lo b hb same pre =>
    rw [hj, s1] at hb
    cases hb
    refine ⟨ar3, ar4, ?_, (intern_grows' hin).trans pre⟩
    rw [← same.2.1]
    exact hfw

/-- **TAIL-COH's machine half at the producer's step** (x86-64): at a silent step of a tail resolver
call, the machine's `FrameExit`, read through `seen` before and after, has the step's own writes as its
effect, and no register but the saved CSRs is written.

Left to the composition: the machine takes one step there (`h`; `TailLandOf.tailLand_of`'s `bnd`), the
function went through the producer (`hp`) and the program has its CSR mask (`hmask`, `ProgIn.mfIn`), the
register roles are the target's (`rsp`, `SegprodLand.landPrem_ri`), the walk's arena extends the
producer's, which did not overflow (`pre`, `no`), and the valuation's entry SP is the activation's
(`hE`, `WalkEnv`). -/
theorem tail_eff_of {World : Type} {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize}
    {s : opt_verify.seg.Segment} {choices : Slice U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} (harch : X.arch = Arch.x86)
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) (sf : BarStepOnce.SegFwd s)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y y') (hr : y'.2.2.2.2 = true)
    (hnx : y'.2.2.1.step ≠ opt_verify.seg.NONE)
    {c : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c) (htr : TailRes W c)
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {tr : BeamcProofs.Spec.Trace}
    (htp : TgtPc X W pin ci σt y)
    (h : MachEvStep X.arch X.mabi X.prog X.tbl X.runtime σt tr σt')
    (hp : BeamcProofs.RouteB.Checker.Callee.Produced W.mf)
    (hmask : X.prog.savedCsrMask X.func = W.mf.saved_csr_mask.val)
    (rsp : c.pB.ri.sp.val = X.arch.spReg)
    (pre : W.arF.nodes.val <+: y.1.nodes.val) (no : W.arF.overflow = false)
    {E : WEnv} {ρ : Nat → BitVec 64} (cs : CS E ρ y.1) (hE : E.spEntry = pin.sp) (ctxR : Nat) :
    ∃ stp sv, s.steps.val[y.2.2.1.step.val]? = some stp ∧ stp.kind = .Float ∧
      mach_verify.segprod.saved_csrs W.mf = ok sv ∧
      StepEffectPin (wArena y.1) E (Reads.ofState (seen X W ci σt y).m)
        (Reads.ofState (seen X W ci σt' y').m) stp.writes.val X.arch.spReg ctxR ∧
      ∀ r : U32, r.val ∉ sv.val.map (·.val) →
        BeamcProofs.RouteB.Checker.MachInv.NoWrite stp.writes.val (.Reg r) := by
  obtain ⟨stp, hstp, hfl, hj, hc2, hj2, hfe, -, hpc, hsp⟩ :=
    SegprodLand.tail_float_pos I sf hi hr hnx hc htr htp
  obtain ⟨hf, -, -, -, hops, -⟩ := htp
  obtain ⟨ar, ar', hfw, g⟩ := tail_float_writes I hc (tailCall_of_tailRes htr) hj hstp
  obtain ⟨sv, hsv⟩ : ∃ sv, mach_verify.segprod.saved_csrs W.mf = ok sv := by
    unfold mach_verify.segprod.frame_exit_writes at hfw
    obtain ⟨sv, hsv, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfw
    exact ⟨sv, hsv⟩
  obtain ⟨saved, room, hret⟩ := TailSaved.saved_prems hp hmask hsv
  have hop : X.prog.opAt σt.func σt.m.pc = some (.FrameExit W.mf.frame_size) := by
    rw [Prog.opAt, hf, hops, hpc]; exact hfe
  rw [rsp] at hsp
  obtain ⟨e, nw⟩ := TailCoh.tail_eff harch h ⟨c, hc, htr, by omega⟩ ⟨c, hc2, htr, by omega⟩
    ⟨ar, ar', hfw, g.1.trans pre, ovf_of_grows g no⟩ hop hsp hsv (by rw [harch, hf]; exact saved)
    room (by rw [harch]; exact hret) cs hE ctxR
  exact ⟨stp, sv, hstp, hfl, hsv, e, nw⟩

end BeamcProofs.CertCheck.TailCohOf
