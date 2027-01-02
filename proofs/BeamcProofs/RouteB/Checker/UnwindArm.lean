import BeamcProofs.RouteB.Checker.RowStep
import BeamcProofs.RouteB.Checker.UnwindLand

/-!
# `StepW`'s arms that enter a propagation code (UNW-BOUNDARY, EXC-UNWIND-MULTI; LV)

* `raise_arm`: `StepW`'s `.raise` clause, at a hop from the boundary whose walk is at the `CallRt Raise`;
* `bif_arm`: the raising case of its `.rtcall` clause, at a builtin's call;
* `prim_arm`: the same at a primitive that raised (`ReRaise`);
* `resolver_arm`: the same at a resolver that raised (RAISE-RESOLVER), a call's or a tail call's;
* `arith_arm`: the same at the runtime's addition or subtraction (ARITH-CALL-RUN).

`RowStep.op_step` gives the machine step the hop ends with, `UnwindLand` the contract after it. The premises speak
of `s`, the machine at the call: the boundary's state with the pc at the call's op; and of `σs`, the source at the row
that raises (`RaiseArm.raiseTo_of` from where an index's `Inv` has it, silent rows before).
-/

namespace BeamcProofs.RouteB.Checker.UnwindArm

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RowStep
open BeamcProofs.RouteB.Checker.UnwindLand
open BeamcProofs.RouteB.Checker.UnwindPos
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
  {Stack : List (Kont World) → State World → MachEv.State World → Prop}

section Arm
variable (hP : P.unw = unwW P mabi) (hA : UnwArch P.arch P.prog) (hRB : R.B = B P R.T.st)
  (hE : R.E = E P R.T.st R.T.len) (hW : ProducerOf P) (cl : ∀ g, g < P.nfun → CutLabels P g)
  (fr0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
  (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
  (Sh : P.Shared) {g : Nat} (T : TableOf P g) (hg : g < P.nfun)
  -- the hop, from the boundary where the walk is at the call
  {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hhop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1)
  (run : BranchRun P R.T.st k.1) {pin : EntryPin} {ci : Usize} {y : WState}
  (ht : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
  (hc : (P.W g).C ci y.2.2.1.step.val = some c) {cal : MachEv.Callee}
  (hcal : P.tbl.calleeAt P.prog g c.pos.val = some cal) (nres : ¬ CutWhole.ResolverCallee cal)
  -- the machine at the call, and the propagation code after it
  {s : MachEv.State World} (hs : s = movePc (R.T.st k.1) c.pos.val) {σs : State World}
  {ops : List beamc_core.mach.MachOp} {pcs : List Nat} (hL : pcs.length ∈ P.ulens)
  (hops : P.prog.funcs[s.func]? = some ops) (hpc : PropCode P.arch P.prog s.func ops pcs)
  (h0 : pcs[0]? = some (s.m.pc + 1)) (hpend : s.proc.pendingExit = none)
  (hfr : ∀ fr ∈ s.frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
    ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
  (hk : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl) (hres : (P.tbl.row cal).resumes = .next)
include hP hA hRB hE hW cl fr0 hz thunk Sh T hg hhop he run ht hc hcal nres hs hL hops hpc h0 hpend hfr hk hres

/-- **`StepW`'s `.raise` clause.** -/
theorem raise_arm {e : Exception} {l sf : U32} {g' : State World}
    (hop : P.prog.opAt s.func s.m.pc = some (.CallRt .Raise sf))
    (hjmp : ops[s.m.pc + 1]? = some (.Jmp l))
    (hsrc : RaiseFrom.RaisesFrom P.runtime P.code σs [] e g')
    (hsem : (P.tbl.row cal).sem = .raise) (hcol : (P.tbl.row cal).collects = false)
    (hbuf : (P.tbl.row cal).TouchesBuf mabi s.m → MachEv.XExtraSep mabi P.prog s)
    (hcls0 : P.arch.arg s.m 1 ≠ 0) (hcls : mabi.excClassOf (P.arch.arg s.m 1) = some e.cls)
    (hrea : FullRepr (MachEv.heapView P.arch P.prog s) (P.arch.arg s.m 2) e.reason)
    (htr : ∃ st, mabi.traceRepr (MachEv.heapView P.arch P.prog (R.T.st k'.1))
      (MachEv.ctxWord mabi (R.T.st k'.1) .excTrace) (R.T.st k'.1).proc.excTrace st)
    (land : UnwStacked P mabi R Stack σs k'.1) :
    eraseInternalEvents (ev : Trace) = eraseInternalEvents (preOf P σs) ∧ wdepthT R k' ≤ wdepthT R k ∧
      ∃ L, (wholeChecked P mabi R Stack).Contract (wc (.unwind L)) σs k' := by
  obtain ⟨i, -, rfl, rfl, hin, hsi, -, -, hr⟩ :=
    call_step hRB fr0 hz thunk T Sh (cl g hg) hg hhop he run ht hc hcal nres
  have hci : P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = some cal := by
    rw [hsi]
    show P.tbl.calleeAt P.prog (R.T.st k.1).func c.pos.val = _
    rw [ht.1.trans (Sh g hg).2.2.2.2.2]
    exact hcal
  obtain rfl : s = R.T.st i := hs.trans hsi.symm
  obtain ⟨h1, h2⟩ := raise_lands (Stack := Stack) hP hA hRB hE hW cl hin hci hL hops hpc h0 hpend hfr hk hres hop hjmp
    ⟨_, _, hsrc⟩ hsem hcol hbuf hcls0 hcls hrea htr land 0
  exact ⟨(congrArg eraseInternalEvents h1).trans (congrArg eraseInternalEvents (preOf_of_raisesFrom hsrc)).symm,
    depth_row rfl hsi hr (BeamcProofs.Sim.F0.step_call' hci (R.T.step i hin)).2 hres, _, h2⟩

omit hW in
/-- **`StepW`'s `.rtcall` clause, a builtin that raised**, whether the code after it checks (`hc0`) or hands the
non-value on. -/
theorem bif_arm (hj0 : ∀ l, ops[s.m.pc + 1]? ≠ some (.Jcc .Eq l))
    (hc0 : ∀ a imm, ops[s.m.pc + 1]? = some (.CmpRI a imm) → imm.bv.signExtend 64 = MachEv.theNonValue)
    (remote : ¬ CutUnwind.LocalCheck P s.func s.m.pc)
    (hsem : (P.tbl.row cal).sem = .bifDirect) (hz0 : mabi.excClassOf 0 = none)
    (hraised : ∀ (modAtom funAtom arity : Nat) (vals : List FullVal) (outcome : BifOutcome) (w₁ : World),
      P.prog.bifOfKey (P.arch.arg s.m 1).toNat = some (modAtom, funAtom, arity) →
      MachEv.ArgsRepr (MachEv.heapView P.arch P.prog s)
        ((List.range arity).map (fun j => P.arch.arg s.m (2 + j))) vals →
      P.runtime.bifStep s.proc.world (P.prog.modAtom s.func) modAtom funAtom vals = (outcome, w₁, ev) →
      ∃ e trs g, outcome = .raised e ∧ eraseInternalEvents trs = eraseInternalEvents (ev : Trace) ∧
        RaiseFrom.RaisesFrom P.runtime P.code σs trs e g)
    (land : UnwStacked P mabi R Stack σs k'.1) :
    eraseInternalEvents (ev : Trace) = eraseInternalEvents (preOf P σs) ∧ wdepthT R k' ≤ wdepthT R k ∧
      ∃ L, (wholeChecked P mabi R Stack).Contract (wc (.unwind L)) σs k' := by
  obtain ⟨i, -, rfl, rfl, hin, hsi, -, -, hr⟩ :=
    call_step hRB fr0 hz thunk T Sh (cl g hg) hg hhop he run ht hc hcal nres
  have hci : P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = some cal := by
    rw [hsi]
    show P.tbl.calleeAt P.prog (R.T.st k.1).func c.pos.val = _
    rw [ht.1.trans (Sh g hg).2.2.2.2.2]
    exact hcal
  obtain rfl : s = R.T.st i := hs.trans hsi.symm
  obtain ⟨h1, h2⟩ := bif_lands (Stack := Stack) hP hA hRB hE hin hci hL hops hpc h0 hpend hfr hk hres nres hj0 hc0
    remote hsem hz0 hraised land 0
  exact ⟨h1, depth_row rfl hsi hr (BeamcProofs.Sim.F0.step_call' hci (R.T.step i hin)).2 hres, _, h2⟩

/-- **`StepW`'s `.rtcall` clause, a primitive that raised**: its check, against `0`, is folded (`site`), and the
propagation block loads the non-value. -/
theorem prim_arm (lp : ∀ g ops, P.prog.funcs[g]? = some ops → LP (P.W g).mf (P.W g).p0.label_pos)
    (below : ∀ g ops, P.prog.funcs[g]? = some ops → LabelsBelow (P.W g).mf) {r : U8} {imm : I32} {sf : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.CallRt .Prim sf))
    (ns : ∀ i, InLen R.T.len i → R.T.st i = s → ¬ InStub P R.T.st i)
    (nh : ¬ ∃ q : Usize, (s.m.pc + 2 = q.val + 2 ∨ s.m.pc + 2 = q.val + 6) ∧
      BeamcCore.CertCheck.mach_verify.segprod.resolver_handler_call_at (P.W s.func).p0 (P.W s.func).mf q = ok true)
    (site : RetSite P s.func (s.m.pc + 1))
    (hcmp : ops[s.m.pc + 1]? = some (.CmpRI r imm)) (himm : imm.bv.signExtend 64 = 0) (hload : Loads ops pcs 0)
    (hz0 : mabi.excClassOf 0 = none) (hraised : RowRaises P mabi (P.tbl.row cal) σs s)
    (land : UnwStacked P mabi R Stack σs k'.1) :
    eraseInternalEvents (ev : Trace) = eraseInternalEvents (preOf P σs) ∧ wdepthT R k' ≤ wdepthT R k ∧
      ∃ L, (wholeChecked P mabi R Stack).Contract (wc (.unwind L)) σs k' := by
  obtain ⟨i, -, rfl, rfl, hin, hsi, -, -, hr⟩ :=
    call_step hRB fr0 hz thunk T Sh (cl g hg) hg hhop he run ht hc hcal nres
  have hci : P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = some cal := by
    rw [hsi]
    show P.tbl.calleeAt P.prog (R.T.st k.1).func c.pos.val = _
    rw [ht.1.trans (Sh g hg).2.2.2.2.2]
    exact hcal
  obtain rfl : s = R.T.st i := hs.trans hsi.symm
  obtain ⟨h1, h2⟩ := prim_lands (Stack := Stack) hP hA hRB hE hW cl hin hci hL hops hpc h0 hpend hfr hk hres lp below
    hop (ns i (hin.le (Nat.le_succ i)) rfl) (by
      obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hci (R.T.step i hin)
      have hR := hrow.1; rw [hres] at hR
      obtain ⟨hpc', hfn, -⟩ := hR
      rwa [hfn, hpc']) site hcmp himm hload hz0 hraised land 0
  exact ⟨h1, depth_row rfl hsi hr (BeamcProofs.Sim.F0.step_call' hci (R.T.step i hin)).2 hres, _, h2⟩

end Arm

/-- **`StepW`'s `.rtcall` clause at the runtime's addition, subtraction or send that raised** (ARITH-CALL-RUN,
SEND-CALL-RUN). -/
theorem arith_arm (hP : P.unw = unwW P mabi) (hA : UnwArch P.arch P.prog) (hRB : R.B = B P R.T.st)
    (hE : R.E = E P R.T.st R.T.len) (cl : ∀ g, g < P.nfun → CutLabels P g)
    (fr0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (Sh : P.Shared) {g : Nat} (T : TableOf P g) (hg : g < P.nfun)
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hhop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1)
    (run : BranchRun P R.T.st k.1) {pin : EntryPin} {ci : Usize} {y : WState}
    (ht : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci y.2.2.1.step.val = some c) {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog g c.pos.val = some cal) (nres : ¬ CutWhole.ResolverCallee cal)
    {s : MachEv.State World} (hs : s = movePc (R.T.st k.1) c.pos.val) {σs : State World}
    {ops : List beamc_core.mach.MachOp} {pcs : List Nat} (hL : pcs.length ∈ P.ulens)
    (hops : P.prog.funcs[s.func]? = some ops) (hpc : RunCode P.arch P.prog s.func ops pcs)
    (h0 : pcs[0]? = some (s.m.pc + 1)) (hpend : s.proc.pendingExit = none)
    (hfr : ∀ fr ∈ s.frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
      ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
    (hk : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl) (hres : (P.tbl.row cal).resumes = .next)
    (at_ : AtRtRaise P s) (hj0 : ∀ l, ops[s.m.pc + 1]? ≠ some (.Jcc .Eq l))
    (hc0 : ∀ r v, Carries ops pcs 0 r v → r = P.arch.retReg ∧ v = MachEv.theNonValue)
    (remote : ¬ CutUnwind.LocalCheck P s.func s.m.pc) (hz0 : mabi.excClassOf 0 = none)
    (hraised : RowThrows P mabi (P.tbl.row cal) σs s)
    (land : UnwStacked P mabi R Stack σs k'.1) :
    eraseInternalEvents (ev : Trace) = eraseInternalEvents (preOf P σs) ∧ wdepthT R k' ≤ wdepthT R k ∧
      ∃ L, (wholeChecked P mabi R Stack).Contract (wc (.unwind L)) σs k' := by
  obtain ⟨i, -, rfl, rfl, hin, hsi, -, -, hr⟩ :=
    call_step hRB fr0 hz thunk T Sh (cl g hg) hg hhop he run ht hc hcal nres
  have hci : P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = some cal := by
    rw [hsi]
    show P.tbl.calleeAt P.prog (R.T.st k.1).func c.pos.val = _
    rw [ht.1.trans (Sh g hg).2.2.2.2.2]
    exact hcal
  obtain rfl : s = R.T.st i := hs.trans hsi.symm
  obtain ⟨h1, h2⟩ := arith_lands (Stack := Stack) hP hA hRB hE hin hci hL hops hpc h0 hpend hfr hk hres nres at_ hj0 hc0
    remote hz0 hraised land 0
  exact ⟨h1, depth_row rfl hsi hr (BeamcProofs.Sim.F0.step_call' hci (R.T.step i hin)).2 hres, _, h2⟩

/-- **`StepW`'s `.rtcall` clause at a resolver that raised** (RAISE-RESOLVER): just after the resolver
is a boundary by `InProp`. `a`: the walk comes to the call over absorbed ops (`TgtPc`); `fold`: the producer goes over
the check; `hload`: the propagation block loads the non-value. -/
theorem resolver_arm (hP : P.unw = unwW P mabi) (hA : UnwArch P.arch P.prog) (hRB : R.B = B P R.T.st)
    (hE : R.E = E P R.T.st R.T.len) (hW : ProducerOf P) (cl : ∀ g, g < P.nfun → CutLabels P g)
    (fr0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (T : TableOf P g) (hg : g < P.nfun) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hhop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1)
    (hf : (R.T.st k.1).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry)
    {s : MachEv.State World} (hs : s = movePc (R.T.st k.1) c.pos.val) (hr : AtResolver P s)
    (nh : ¬ AtHandlerResolver P s) {σs : State World}
    {ops : List beamc_core.mach.MachOp} {pcs : List Nat} (hL : pcs.length ∈ P.ulens)
    (hops : P.prog.funcs[s.func]? = some ops) (hpc : PropCode P.arch P.prog s.func ops pcs)
    (h0 : pcs[0]? = some (s.m.pc + 1)) (hpend : s.proc.pendingExit = none)
    (hfr : ∀ fr ∈ s.frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
      ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
    (hk : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    (lp : ∀ g ops, P.prog.funcs[g]? = some ops → LP (P.W g).mf (P.W g).p0.label_pos)
    (below : ∀ g ops, P.prog.funcs[g]? = some ops → LabelsBelow (P.W g).mf)
    {r : U8} {imm : I32} (hcmp : ops[s.m.pc + 1]? = some (.CmpRI r imm)) (himm : imm.bv.signExtend 64 = 0)
    (hload : Loads ops pcs 0) (fold : ¬ StepAt P s.func (s.m.pc + 2)) (hz0 : mabi.excClassOf 0 = none)
    (hraised : ∀ cal, P.tbl.calleeAt P.prog s.func s.m.pc = some cal → RowRaises P mabi (P.tbl.row cal) σs s)
    (land : ∀ i, R.T.st i = s → k'.1 = i + 1 → UnwStacked P mabi R Stack σs (i + 1)) :
    eraseInternalEvents (ev : Trace) = eraseInternalEvents (preOf P σs) ∧ wdepthT R k' ≤ wdepthT R k ∧
      ∃ L, (wholeChecked P mabi R Stack).Contract (wc (.unwind L)) σs k' := by
  obtain ⟨cal, hcs, hcr⟩ := hr.1
  have hcal : P.tbl.calleeAt P.prog g c.pos.val = some cal := by
    have h := hcs
    rw [hs] at h
    have h' : P.tbl.calleeAt P.prog (R.T.st k.1).func c.pos.val = some cal := h
    rwa [hf] at h'
  have hopc : P.prog.opAt g c.pos.val = some c.op := by
    unfold MachEv.Prog.opAt
    rw [T.code]
    exact c.atOp
  obtain ⟨i, -, rfl, rfl, hin, hsi, -, -, hrun⟩ :=
    op_step hRB fr0 hz thunk T (cl g hg) hhop he run hf a (callee_plain hopc hcal).1 (callee_plain hopc hcal).2
      fun i _ hin hsi _ _ _ => by
      obtain rfl : s = R.T.st i := hs.trans hsi.symm
      obtain ⟨h1, -⟩ := unwW_entry_applyMfa (σs := σs) hops hpc h0 (fun l' h => by rw [hcmp] at h; cases h)
        (fun a imm' h => by rw [hcmp] at h; cases h; exact himm) hload hpend hfr (hW.next cal hcr) hk hz0
        (BeamcProofs.Sim.F0.step_call' hcs (R.T.step i hin)).2 (hraised cal hcs)
      exact .inr (.inr (.inr (.inl (.inr ⟨i, by omega, by omega, hr, nh, h1⟩))))
  obtain rfl : s = R.T.st i := hs.trans hsi.symm
  obtain ⟨h1, h2⟩ := resolver_lands (Stack := Stack) hP hA hRB hE hW cl hin hcs hL hops hpc h0 hpend hfr hk
    (hW.next cal hcr)
    lp below hr nh hcmp himm hload fold hz0 (hraised cal hcs) (land i rfl rfl) 0
  exact ⟨h1, depth_row rfl hsi hrun (BeamcProofs.Sim.F0.step_call' hcs (R.T.step i hin)).2 (hW.next cal hcr), _, h2⟩

end BeamcProofs.RouteB.Checker.UnwindArm
