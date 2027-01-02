import BeamcProofs.RouteB.Checker.CutUnwindEntry
import BeamcProofs.RouteB.Checker.UnwindPos

/-!
# Landing in a propagation code: the `unwind` contract (UNW-BOUNDARY, EXC-UNWIND-MULTI; LV)

`StepW`'s `.raise` arm and the raising case of its `.rtcall` arm ask for `WContract`'s `.unwind L` after the step: the
relation (`CutUnwindEntry`) and the positions (`UnwindPos`). Here the two together, at the machine step `i` of the call:

* `raise_lands`: a `CallRt Raise`;
* `bif_lands`: a runtime call of a builtin that raised;
* `resolver_lands`: a packed resolver whose builtin raised, in a call or a tail call;
* `prim_lands`: a primitive that raised (`ReRaise`);
* `arith_lands`: the runtime's addition or subtraction that raised (ARITH-CALL-RUN).

What is left to the arms: that the macro step ends with step `i` (the call the walk comes to, `OpenTgtOf.to_call`), and
the premises of `CutUnwindEntry` (N1 .. N5).
-/

namespace BeamcProofs.RouteB.Checker.UnwindLand

open Aeneas Aeneas.Std Result
open beamc_core
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.BranchHopOf (CutLabels InRes)
open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.UnwindPos
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
  {Stack : List (Kont World) → State World → MachEv.State World → Prop}

/-- The `unwind` contract is the relation with its positions and the callers (`CutWhole.UnwStacked`). -/
theorem contract_unwind (hP : P.unw = unwW P mabi) {L k e : Nat} {σs : State World} (hL : L ∈ P.ulens)
    (hu : unwW P mabi L 0 σs (R.T.st k)) (hp : R.UnwPos L 0 k) (land : UnwStacked P mabi R Stack σs k) :
    (wholeChecked P mabi R Stack).Contract (wc (.unwind L)) σs (k, e) := by
  show WContract P R Stack (wc (.unwind L)) σs (k, e)
  simp only [WContract, dec_wc]
  exact ⟨hL, by rw [hP]; exact hu, hp, land⟩

section Land
variable (hP : P.unw = unwW P mabi) (hA : UnwArch P.arch P.prog) (hRB : R.B = B P R.T.st)
  (hE : R.E = E P R.T.st R.T.len) (hW : ProducerOf P) (cl : ∀ g, g < P.nfun → CutLabels P g)
  {i : Nat} (hin : InLen R.T.len (i + 1)) {c : MachEv.Callee}
  (hc : P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = some c) {σs : State World}
  {ops : List mach.MachOp} {pcs : List Nat} (hL : pcs.length ∈ P.ulens)
  (hops : P.prog.funcs[(R.T.st i).func]? = some ops) (hpc : PropCode P.arch P.prog (R.T.st i).func ops pcs)
  (h0 : pcs[0]? = some ((R.T.st i).m.pc + 1)) (hpend : (R.T.st i).proc.pendingExit = none)
  (hfr : ∀ fr ∈ (R.T.st i).frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
    ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
  (hk : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl) (hres : (P.tbl.row c).resumes = .next)
include hP hA hRB hE hW cl hin hc hL hops hpc h0 hpend hfr hk hres

/-- **`StepW`'s `.raise`**, at the `CallRt Raise`. `hjmp`: the op after it is its `Jmp` to the propagation block. -/
theorem raise_lands {e : Exception} {l sf : U32}
    (hop : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some (.CallRt .Raise sf))
    (hjmp : ops[(R.T.st i).m.pc + 1]? = some (.Jmp l))
    (hsrc : ∃ pre g, RaiseFrom.RaisesFrom P.runtime P.code σs pre e g)
    (hsem : (P.tbl.row c).sem = .raise) (hcol : (P.tbl.row c).collects = false)
    (hbuf : (P.tbl.row c).TouchesBuf mabi (R.T.st i).m → MachEv.XExtraSep mabi P.prog (R.T.st i))
    (hcls0 : P.arch.arg (R.T.st i).m 1 ≠ 0) (hcls : mabi.excClassOf (P.arch.arg (R.T.st i).m 1) = some e.cls)
    (hrea : FullRepr (MachEv.heapView P.arch P.prog (R.T.st i)) (P.arch.arg (R.T.st i).m 2) e.reason)
    (htr : ∃ st, mabi.traceRepr (MachEv.heapView P.arch P.prog (R.T.st (i + 1)))
      (MachEv.ctxWord mabi (R.T.st (i + 1)) .excTrace) (R.T.st (i + 1)).proc.excTrace st)
    (land : UnwStacked P mabi R Stack σs (i + 1)) (e' : Nat) :
    R.T.ev i = [] ∧ (wholeChecked P mabi R Stack).Contract (wc (.unwind pcs.length)) σs (i + 1, e') := by
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hc (R.T.step i hin)
  obtain ⟨hev, hu⟩ := unwW_entry_raise hsrc hops hpc h0 (fun l' h => by rw [hjmp] at h; cases h)
    (fun a imm h => by rw [hjmp] at h; cases h) hpend hfr hsem hres hcol hk hbuf hcls0 hcls hrea hrow htr
  refine ⟨hev, contract_unwind hP hL hu ?_ land⟩
  have hR := hrow.1
  rw [hres] at hR
  obtain ⟨hpc', hfn, -⟩ := hR
  refine unwPos_raise hP hA hRB hE hW cl (p := (R.T.st i).m.pc) (l := l) (sf := sf) ?_ hpc' ?_ hL hu
  · show P.prog.opAt _ _ = _
    rw [hfn, hpc']
    simp [MachEv.Prog.opAt, hops, hjmp]
  · rw [hfn]
    exact hop

omit hW cl in
/-- **`StepW`'s `.rtcall` when the builtin raised**, at the call. The op after it is the check (`hc0`: against the
non-value) or what hands the non-value on; `hj0`: no lone `Jcc`. -/
theorem bif_lands (nres : ¬ CutWhole.ResolverCallee c) (hj0 : ∀ l, ops[(R.T.st i).m.pc + 1]? ≠ some (.Jcc .Eq l))
    (hc0 : ∀ a imm, ops[(R.T.st i).m.pc + 1]? = some (.CmpRI a imm) → imm.bv.signExtend 64 = MachEv.theNonValue)
    (remote : ¬ CutUnwind.LocalCheck P (R.T.st i).func (R.T.st i).m.pc)
    (hsem : (P.tbl.row c).sem = .bifDirect) (hz : mabi.excClassOf 0 = none)
    (hraised : ∀ (modAtom funAtom arity : Nat) (vals : List FullVal) (outcome : BifOutcome) (w₁ : World),
      P.prog.bifOfKey (P.arch.arg (R.T.st i).m 1).toNat = some (modAtom, funAtom, arity) →
      MachEv.ArgsRepr (MachEv.heapView P.arch P.prog (R.T.st i))
        ((List.range arity).map (fun j => P.arch.arg (R.T.st i).m (2 + j))) vals →
      P.runtime.bifStep (R.T.st i).proc.world (P.prog.modAtom (R.T.st i).func) modAtom funAtom vals =
        (outcome, w₁, R.T.ev i) →
      ∃ e trs g, outcome = .raised e ∧ eraseInternalEvents trs = eraseInternalEvents (R.T.ev i : Trace) ∧
        RaiseFrom.RaisesFrom P.runtime P.code σs trs e g)
    (land : UnwStacked P mabi R Stack σs (i + 1)) (e' : Nat) :
    eraseInternalEvents (R.T.ev i : Trace) = eraseInternalEvents (preOf P σs) ∧
      (wholeChecked P mabi R Stack).Contract (wc (.unwind pcs.length)) σs (i + 1, e') := by
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hc (R.T.step i hin)
  obtain ⟨e, trs, g, he, hs, hnv, hu⟩ := unwW_entry_bif hops hpc h0 hj0 hc0 hpend hfr hsem hres hk hz hrow hraised
  exact ⟨by rw [preOf_of_raisesFrom hs]; exact he.symm,
    contract_unwind hP hL hu (unwPos_bif hP hA hRB hE ⟨c, hc, nres, .inl hsem, hnv, remote⟩ hL hu) land⟩

variable (lp : ∀ g ops, P.prog.funcs[g]? = some ops → LP (P.W g).mf (P.W g).p0.label_pos)
    (below : ∀ g ops, P.prog.funcs[g]? = some ops → LabelsBelow (P.W g).mf)
include lp below

/-- **A resolver that raised** (RAISE-RESOLVER), at the resolver's call. `fold`: the producer goes over
the check; `hload`: the block loads the non-value. -/
theorem resolver_lands {r : U8} {imm : I32} (hr : AtResolver P (R.T.st i))
    (nh : ¬ AtHandlerResolver P (R.T.st i))
    (hcmp : ops[(R.T.st i).m.pc + 1]? = some (.CmpRI r imm)) (himm : imm.bv.signExtend 64 = 0)
    (hload : Loads ops pcs 0) (fold : ¬ StepAt P (R.T.st i).func ((R.T.st i).m.pc + 2))
    (hz : mabi.excClassOf 0 = none) (hraised : RowRaises P mabi (P.tbl.row c) σs (R.T.st i))
    (land : UnwStacked P mabi R Stack σs (i + 1)) (e' : Nat) :
    eraseInternalEvents (R.T.ev i : Trace) = eraseInternalEvents (preOf P σs) ∧
      (wholeChecked P mabi R Stack).Contract (wc (.unwind pcs.length)) σs (i + 1, e') := by
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hc (R.T.step i hin)
  obtain ⟨hz0, e, trs, g, he, hs, hu⟩ := unwW_entry_applyMfa hops hpc h0 (fun l' h => by rw [hcmp] at h; cases h)
    (fun a imm' h => by rw [hcmp] at h; cases h; exact himm) hload hpend hfr hres hk hz hrow hraised
  exact ⟨by rw [preOf_of_raisesFrom hs]; exact he.symm, contract_unwind hP hL hu
    (unwPos_resolver hP hA hRB hE hW cl lp below hin hr nh hz0 fold hL hu) land⟩

/-- **A primitive that raised**, at its call: it answers `0` as a resolver does, and `site` says its check is folded. -/
theorem prim_lands {r : U8} {imm : I32} {sf : U32}
    (hop : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some (.CallRt .Prim sf)) (ns : ¬ InStub P R.T.st i)
    (nh : ¬ ∃ q : Usize, ((R.T.st (i + 1)).m.pc + 1 = q.val + 2 ∨ (R.T.st (i + 1)).m.pc + 1 = q.val + 6) ∧
      BeamcCore.CertCheck.mach_verify.segprod.resolver_handler_call_at (P.W (R.T.st (i + 1)).func).p0 (P.W (R.T.st (i + 1)).func).mf q = ok true)
    (site : RetSite P (R.T.st i).func ((R.T.st i).m.pc + 1))
    (hcmp : ops[(R.T.st i).m.pc + 1]? = some (.CmpRI r imm)) (himm : imm.bv.signExtend 64 = 0)
    (hload : Loads ops pcs 0) (hz : mabi.excClassOf 0 = none)
    (hraised : RowRaises P mabi (P.tbl.row c) σs (R.T.st i))
    (land : UnwStacked P mabi R Stack σs (i + 1)) (e' : Nat) :
    eraseInternalEvents (R.T.ev i : Trace) = eraseInternalEvents (preOf P σs) ∧
      (wholeChecked P mabi R Stack).Contract (wc (.unwind pcs.length)) σs (i + 1, e') := by
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hc (R.T.step i hin)
  obtain ⟨-, e, trs, g, he, hs, hu⟩ := unwW_entry_applyMfa hops hpc h0 (fun l' h => by rw [hcmp] at h; cases h)
    (fun a imm' h => by rw [hcmp] at h; cases h; exact himm) hload hpend hfr hres hk hz hrow hraised
  have hR := hrow.1
  rw [hres] at hR
  obtain ⟨hpc', hfn, -⟩ := hR
  have hcmp' : P.prog.opAt (R.T.st i).func ((R.T.st i).m.pc + 1) = some (.CmpRI r imm) := by
    simp [MachEv.Prog.opAt, hops, hcmp]
  exact ⟨by rw [preOf_of_raisesFrom hs]; exact he.symm, contract_unwind hP hL hu
    (unwPos_prim hP hA hRB hE hW cl lp below hin hop hpc' hfn hcmp' site ns nh hL hu)
    land⟩

end Land

/-- **The runtime's addition, subtraction or send that raised** (ARITH-CALL-RUN, SEND-CALL-RUN), at its call: the code
after it is its window, if it has one, the folded check and the propagation block. -/
theorem arith_lands (hP : P.unw = unwW P mabi) (hA : UnwArch P.arch P.prog) (hRB : R.B = B P R.T.st)
    (hE : R.E = E P R.T.st R.T.len) {i : Nat} (hin : InLen R.T.len (i + 1)) {c : MachEv.Callee}
    (hc : P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = some c) {σs : State World}
    {ops : List mach.MachOp} {pcs : List Nat} (hL : pcs.length ∈ P.ulens)
    (hops : P.prog.funcs[(R.T.st i).func]? = some ops) (hpc : RunCode P.arch P.prog (R.T.st i).func ops pcs)
    (h0 : pcs[0]? = some ((R.T.st i).m.pc + 1)) (hpend : (R.T.st i).proc.pendingExit = none)
    (hfr : ∀ fr ∈ (R.T.st i).frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
      ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
    (hk : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl) (hres : (P.tbl.row c).resumes = .next)
    (nres : ¬ CutWhole.ResolverCallee c) (at_ : AtRtRaise P (R.T.st i))
    (hj0 : ∀ l, ops[(R.T.st i).m.pc + 1]? ≠ some (.Jcc .Eq l))
    (hc0 : ∀ r v, Carries ops pcs 0 r v → r = P.arch.retReg ∧ v = MachEv.theNonValue)
    (remote : ¬ CutUnwind.LocalCheck P (R.T.st i).func (R.T.st i).m.pc) (hz : mabi.excClassOf 0 = none)
    (hraised : RowThrows P mabi (P.tbl.row c) σs (R.T.st i))
    (land : UnwStacked P mabi R Stack σs (i + 1)) (e' : Nat) :
    eraseInternalEvents (R.T.ev i : Trace) = eraseInternalEvents (preOf P σs) ∧
      (wholeChecked P mabi R Stack).Contract (wc (.unwind pcs.length)) σs (i + 1, e') := by
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hc (R.T.step i hin)
  obtain ⟨hnv, e, trs, g, he, hs, hu⟩ := unwW_entry_throws hops hpc h0 hj0 hc0 hpend hfr hres hk hz hrow hraised
  exact ⟨by rw [preOf_of_raisesFrom hs]; exact he.symm,
    contract_unwind hP hL hu (unwPos_bif hP hA hRB hE ⟨c, hc, nres, .inr at_, hnv, remote⟩ hL hu) land⟩

end BeamcProofs.RouteB.Checker.UnwindLand
