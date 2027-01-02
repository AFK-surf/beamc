import BeamcProofs.RouteB.Checker.CutUnwind

/-!
# Entering the unwinding relation (LV, EXC-UNWIND-MULTI entry; lead 12-20 23:41)

`CutWhole.StepW`'s raise and raised-runtime-call arms land in `Contract (unwind L)`, i.e.
`CutUnwind.unwW … 0`. This file proves that landing from state-level facts, split as the lead
approved (12-20 23:41):

* **E-src** (`unwind_noHandler`, `step_raise_noHandler`, `lowEnds_raise`): with no handler in the
  source's frame or below (`NoHandlers`, N1), a lowered `Raise` ends the run in one step with the
  uncaught exit.
* **N3** (`RowKeepsNoExit`): a row step back into compiled code other than `RecvPeek` keeps
  `pendingExit = none` (#1947's `RowSat` exit clause, word for word). Not from "no signal carries
  an exit", which #1947 drops (Fable / B on #2060, lead 00:36). The raise's own
  `pendingExit = none` (`hpend`) is a hypothesis: after a `RecvPeek` that returned with a pending
  exit it is SCOPE-LANDING-PENDING's (Front C).
* **E-raise** (`unwW_entry_raise`): the `CallRt Raise` row (`RowSem.raise`, non-collecting) puts
  the non-value in `retReg` and the class / reason words in `ctx`, and resumes at the propagation
  code (`Jmp propagate`): `unwW L 0`.
* **E-bif** (`unwW_entry_bif`): a BIF row that raises (`RowSem.bifDirect`) records the exception
  (`ExcOf`) and returns the non-value; its events `tr` are what the source owes (`preOf`).
* **E-bif through the packed resolver** (`unwW_entry_applyMfa`, RAISE-RESOLVER): the same, with `0` returned; the code's
  `MovRI` loads the non-value.

What is left as hypotheses: N1 (no handler, CC_COVER + the src walk), N2 (every caller frame a
`PropSite` and `RetSite`, T11 fold), N4 (the class immediate and the reason word, the cut step's `raise_ok`),
N5 (the BIF's source outcome, EVENT-STEP's `u1raised` layer), and the trace word's denotation
(`Abi.traceRepr`, R-RT-Raise).
-/

namespace BeamcProofs.RouteB.Checker.CutUnwindEntry

open beamc_core
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker
open Aeneas

variable {World : Type}

/-! ## E-src: the source ends at once -/

/-- **No handler** in the source's frame or any continuation below it (N1). -/
def NoHandlers (σs : State World) : Prop :=
  σs.frame.handlers = [] ∧ ∀ c ∈ σs.stack, c.callHandler = none ∧ c.frame.handlers = []

/-- It reads the frame's handlers and the stack only. -/
theorem NoHandlers.keep {s s' : State World} (h : NoHandlers s)
    (hh : s.frame.handlers = [] → s'.frame.handlers = []) (hs : s'.stack = s.stack) :
    NoHandlers s' :=
  ⟨hh h.1, by rw [hs]; exact h.2⟩

theorem unwind_noHandler {process : Process World} {exc : Exception} :
    ∀ (stack : List Continuation) (frame : Frame), frame.handlers = [] →
      (∀ c ∈ stack, c.callHandler = none ∧ c.frame.handlers = []) →
      unwind process exc frame stack = .done [.evExit exc] (.exited exc)
  | [], frame, hf, _ => by
    rw [unwind.eq_def]
    simp [hf]
  | c :: rest, frame, hf, hs => by
    obtain ⟨h1, h2⟩ := hs c (List.mem_cons_self ..)
    rw [unwind.eq_def]
    simp only [hf, h1]
    exact unwind_noHandler rest c.frame h2 (fun c' hc' => hs c' (List.mem_cons_of_mem _ hc'))

/-- **A lowered `Raise` with no handler anywhere** ends the run with the uncaught exit. -/
theorem step_raise_noHandler (runtime : Runtime World) (code : Program) (t : State World)
    {cls : ExcClass} {reason : Operand}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.throwException cls reason (.constant .nil))))
    {x : FullVal} (defined : reason.read t.frame.regs = some x) (hn : NoHandlers t) :
    FullSsa.step runtime code t = .done [.evExit ⟨cls, x, .nil⟩] (.exited ⟨cls, x, .nil⟩) := by
  have hnil : (Operand.constant FullVal.nil).read t.frame.regs = some .nil := rfl
  simp only [FullSsa.step, State.currentModule, row, exec, execTerm, defined, hnil, State.raise]
  exact unwind_noHandler _ _ hn.1 hn.2

/-- `step_raise_noHandler` on the resumed step: the source's next step ends the run, owing
nothing (`pre = []`). -/
theorem lowEnds_raise (runtime : Runtime World) (code : Program) (t : State World)
    {cls : ExcClass} {reason : Operand}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.throwException cls reason (.constant .nil))))
    {x : FullVal} (defined : reason.read t.frame.regs = some x) (hn : NoHandlers t) :
    stepEnds (low runtime code) t ([] ++ [.evExit ⟨cls, x, .nil⟩]) (.exited ⟨cls, x, .nil⟩) := by
  show resumeStep (FullSsa.step runtime code) t = _
  simp [resumeStep, step_raise_noHandler runtime code t row defined hn]

/-! ## N3: no pending exit -/

/-- **A row step back into compiled code keeps `pendingExit = none`, `RecvPeek` aside** (N3's
per-row form, word for word #1947's `RowSat` exit clause `row.sem ≠ .recvPeek → …`: an exit signal
fetched inside a call ends the process there; `RecvPeek`'s fast path may return with one,
SCOPE-LANDING-PENDING; Front C #1947 / #2007; lead 12-21 00:36, Fable / B on #2060). -/
def RowKeepsNoExit (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (runtime : Runtime World) (tbl : MachEv.AbiTable World) : Prop :=
  ∀ (row : MachEv.AbiRow) (s s' : MachEv.State World) (tr : Trace),
    MachEv.RowSat arch abi prog runtime tbl.signals row s tr s' →
    row.sem ≠ .recvPeek → s.proc.pendingExit = none → s'.proc.pendingExit = none

/-! ## E-raise and E-bif: the target enters the propagation code -/

/-- The propagation code's first op is the op after the call, a `Jmp` (not the `Jcc`). -/
theorem pcs_zero {pcs : List Nat} {k : Nat} (hpos : 0 < pcs.length) (h0 : pcs[0]? = some k) :
    pcs[0] = k := by
  rw [List.getElem?_eq_getElem hpos] at h0
  exact Option.some.inj h0

/-- **E-raise**: the `CallRt Raise` row (`RowSem.raise`, resuming at the next op, not collecting)
with a nonzero class word naming `e.cls` and a reason word representing `e.reason` lands the
target at step 0 of the propagation code after it, with no event. -/
theorem unwW_entry_raise {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow}
    {σs : State World} {σt σt' : MachEv.State World} {tr : Trace} {e : Exception}
    {ops : List mach.MachOp} {pcs : List Nat}
    (hsrc : ∃ pre g, RaiseFrom.RaisesFrom P.runtime P.code σs pre e g)
    (hops : P.prog.funcs[σt.func]? = some ops) (hpc : PropCode P.arch P.prog σt.func ops pcs)
    (h0 : pcs[0]? = some (σt.m.pc + 1)) (hj0 : ∀ l, ops[σt.m.pc + 1]? ≠ some (.Jcc .Eq l))
    (hc0 : ∀ a imm, ops[σt.m.pc + 1]? = some (.CmpRI a imm) → imm.bv.signExtend 64 = MachEv.theNonValue)
    (hpend : σt.proc.pendingExit = none)
    (hfr : ∀ fr ∈ σt.frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
      ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
    (hsem : row.sem = .raise) (hres : row.resumes = .next) (hcol : row.collects = false)
    (hk : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    (hbuf : row.TouchesBuf mabi σt.m → MachEv.XExtraSep mabi P.prog σt)
    (hcls0 : P.arch.arg σt.m 1 ≠ 0) (hcls : mabi.excClassOf (P.arch.arg σt.m 1) = some e.cls)
    (hrea : FullRepr (MachEv.heapView P.arch P.prog σt) (P.arch.arg σt.m 2) e.reason)
    (hrs : MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals row σt tr σt')
    (htr : ∃ st, mabi.traceRepr (MachEv.heapView P.arch P.prog σt')
      (MachEv.ctxWord mabi σt' .excTrace) σt'.proc.excTrace st) :
    tr = [] ∧ unwW P mabi pcs.length 0 σs σt' := by
  have hpend' := hk _ _ _ _ hrs (by rw [hsem]; nofun) hpend
  have hpos : 0 < pcs.length := hpc.1
  obtain ⟨hR, hout, -, -, -, -, -, -, -, -, -, -, -, hC, w₁, hS, -⟩ := hrs
  rw [hres] at hR
  obtain ⟨hpc', hfunc, hfrs, -, -⟩ := hR
  rw [if_neg (by simp [hcol])] at hC
  obtain ⟨-, -, hRK, -⟩ := hC
  rw [hsem] at hS
  unfold MachEv.RowSem.holds at hS
  obtain ⟨htr0, -, hret, hctx⟩ := hS
  rw [if_neg hcls0] at hctx
  obtain ⟨hc1, hc2, -⟩ := hctx
  have hp0 := pcs_zero hpos h0
  obtain ⟨st, hst⟩ := htr
  refine ⟨htr0, e, ops, pcs, hpos, hsrc, rfl, by rw [hfunc]; exact hops, by rw [hfunc]; exact hpc.run,
    by rw [hpc', hp0], hout, ⟨.inl hret, fun r v hc => by
      obtain ⟨rfl, a, imm, h, rfl⟩ := hpc.carries_zero h0 hc
      exact hret.trans (hc0 a imm h).symm⟩,
    fun l hl => ?_, hpend', by rw [hc1]; exact hcls0,
    ⟨⟨e.cls, e.reason, st⟩, ⟨by rw [hc1]; exact hcls, by rw [hc2]; exact (hRK hbuf).1 _ _ hrea,
      hst⟩, rfl, rfl⟩, by rw [hfrs]; exact hfr⟩
  rw [hp0] at hl
  exact absurd hl (hj0 l)

/-- **E-bif**: a BIF row (`RowSem.bifDirect`) whose call (this key's BIF on these argument words: `hraised` is asked
only of the call the row reads, B on #2060) raises `e` with events `tr` (the source, N5, ends its run with `trs` then
the exit) lands the target at step 0 of the propagation code after it, with the non-value in the return register;
`trs` is what the source owes, `tr` up to internal events: the source's step also charges the call, which may yield
(P2, 12-22). -/
theorem unwW_entry_bif {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow}
    {σs : State World} {σt σt' : MachEv.State World} {tr : Trace}
    {ops : List mach.MachOp} {pcs : List Nat}
    (hops : P.prog.funcs[σt.func]? = some ops) (hpc : PropCode P.arch P.prog σt.func ops pcs)
    (h0 : pcs[0]? = some (σt.m.pc + 1)) (hj0 : ∀ l, ops[σt.m.pc + 1]? ≠ some (.Jcc .Eq l))
    (hc0 : ∀ a imm, ops[σt.m.pc + 1]? = some (.CmpRI a imm) → imm.bv.signExtend 64 = MachEv.theNonValue)
    (hpend : σt.proc.pendingExit = none)
    (hfr : ∀ fr ∈ σt.frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
      ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
    (hsem : row.sem = .bifDirect) (hres : row.resumes = .next)
    (hk : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    (hz : mabi.excClassOf 0 = none)
    (hrs : MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals row σt tr σt')
    (hraised : ∀ (modAtom funAtom arity : Nat) (vals : List FullVal) (outcome : BifOutcome)
      (w₁ : World),
      P.prog.bifOfKey (P.arch.arg σt.m 1).toNat = some (modAtom, funAtom, arity) →
      MachEv.ArgsRepr (MachEv.heapView P.arch P.prog σt)
        ((List.range arity).map (fun i => P.arch.arg σt.m (2 + i))) vals →
      P.runtime.bifStep σt.proc.world (P.prog.modAtom σt.func) modAtom funAtom vals =
        (outcome, w₁, tr) →
      ∃ e trs g, outcome = .raised e ∧ BeamcProofs.Opt.FullPassSound.eraseInternalEvents trs = BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr ∧
        RaiseFrom.RaisesFrom P.runtime P.code σs trs e g) :
    ∃ e trs g, BeamcProofs.Opt.FullPassSound.eraseInternalEvents trs = BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr ∧
      RaiseFrom.RaisesFrom P.runtime P.code σs trs e g ∧
      σt'.m.regs P.arch.retReg = MachEv.theNonValue ∧ unwW P mabi pcs.length 0 σs σt' := by
  have hpend' := hk _ _ _ _ hrs (by rw [hsem]; nofun) hpend
  have hpos : 0 < pcs.length := hpc.1
  obtain ⟨hR, hout, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hS, -⟩ := hrs
  rw [hres] at hR
  obtain ⟨hpc', hfunc, hfrs, -, -⟩ := hR
  rw [hsem] at hS
  unfold MachEv.RowSem.holds at hS
  obtain ⟨modAtom, funAtom, arity, vals, outcome, hkey, -, -, hargs, hstep, hout'⟩ := hS
  obtain ⟨e, trs, g, rfl, htr, hsrc⟩ := hraised modAtom funAtom arity vals outcome w₁ hkey hargs hstep
  obtain ⟨hret, hexc⟩ := hout'
  have hp0 := pcs_zero hpos h0
  have hcls : MachEv.ctxWord mabi σt' .excClass ≠ 0 := fun h => by
    have h1 := hexc.1
    rw [h, hz] at h1
    cases h1
  refine ⟨e, trs, g, htr, hsrc, hret, e, ops, pcs, hpos, ⟨trs, g, hsrc⟩, rfl, by rw [hfunc]; exact hops,
    by rw [hfunc]; exact hpc.run, by rw [hpc', hp0], hout,
    ⟨.inl hret, fun r v hc => by
      obtain ⟨rfl, a, imm, h, rfl⟩ := hpc.carries_zero h0 hc
      exact hret.trans (hc0 a imm h).symm⟩, fun l hl => ?_, hpend', hcls,
    ⟨e, hexc, rfl, rfl⟩, by rw [hfrs]; exact hfr⟩
  rw [hp0] at hl
  exact absurd hl (hj0 l)

/-- **Whatever a resolver's row does from `σt`, it raises**: it answers `0` with an exception recorded that the source's
run from `σs` ends with, owing the row's events. -/
def RowRaises (P : WProg World) (mabi : MachEv.Abi) (row : MachEv.AbiRow) (σs : State World)
    (σt : MachEv.State World) : Prop :=
  row.sem ≠ .recvPeek ∧ ∀ (tr : Trace) (σt' : MachEv.State World),
    MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals row σt tr σt' →
    σt'.m.regs P.arch.retReg = 0 ∧ ∃ e trs g,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents trs = BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr ∧
      RaiseFrom.RaisesFrom P.runtime P.code σs trs e g ∧ MachEv.ExcOf P.arch mabi P.prog σt' e

/-- **The packed resolver of an F0 builtin** (`hb`, of the producer's `f0_builtin` check) that raises. -/
theorem rowRaises_packed {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {σs : State World}
    {σt : MachEv.State World} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (hsem : row.sem = .applyMfa (.packed unpack) exportOf)
    (hb : ∀ modAtom funAtom arity, unpack (P.arch.arg σt.m 1) = some (modAtom, funAtom, arity) →
      arity < mabi.xMax ∧ F0Builtin (P.prog.atomName modAtom) (P.prog.atomName funAtom) arity)
    (hraised : ∀ (modAtom funAtom arity : Nat) (vals : List FullVal) (outcome : BifOutcome) (w₁ : World) (tr : Trace),
      unpack (P.arch.arg σt.m 1) = some (modAtom, funAtom, arity) →
      MachEv.ArgsRepr (MachEv.heapView P.arch P.prog σt)
        ((List.range arity).map (fun i => MachEv.xWord mabi σt i)) vals →
      P.runtime.bifStep σt.proc.world (P.prog.modAtom σt.func) modAtom funAtom vals = (outcome, w₁, tr) →
      ∃ e trs g, outcome = .raised e ∧ BeamcProofs.Opt.FullPassSound.eraseInternalEvents trs = BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr ∧
        RaiseFrom.RaisesFrom P.runtime P.code σs trs e g) : RowRaises P mabi row σs σt := by
  refine ⟨by rw [hsem]; nofun, fun tr σt' hrs => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hS, -⟩ := hrs
  rw [hsem] at hS
  simp only [MachEv.RowSem.holds] at hS
  obtain ⟨modAtom, funAtom, arity, hkey, hS⟩ := hS
  obtain ⟨ha, hf0⟩ := hb _ _ _ hkey
  simp only [ha, ↓reduceIte, MachEv.resolveMfa, hf0, true_or] at hS
  obtain ⟨-, -, vals, outcome, hargs, -, hstep, hout'⟩ := hS
  obtain ⟨e, trs, g, rfl, htr, hsrc⟩ := hraised modAtom funAtom arity vals outcome w₁ tr hkey hargs hstep
  exact ⟨hout'.1, e, trs, g, htr, hsrc, hout'.2⟩

/-- **E-bif through a resolver** (RAISE-RESOLVER): an `ApplyMfa` row that raises (`RowRaises`: the packed thunk's
builtin, or a dynamic call's) records the exception and returns `0`, not the non-value;
it lands the target at step 0 of the code after it, whose check compares with `0` (`hc0`) and whose `MovRI` loads the
non-value (`hload`). The same for a call and a tail call: both run the resolver's `CmpRI` and `Jcc` first. The source
as in `unwW_entry_bif`. -/
theorem unwW_entry_applyMfa {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow}
    {σs : State World} {σt σt' : MachEv.State World} {tr : Trace}
    {ops : List mach.MachOp} {pcs : List Nat}
    (hops : P.prog.funcs[σt.func]? = some ops) (hpc : PropCode P.arch P.prog σt.func ops pcs)
    (h0 : pcs[0]? = some (σt.m.pc + 1)) (hj0 : ∀ l, ops[σt.m.pc + 1]? ≠ some (.Jcc .Eq l))
    (hc0 : ∀ a imm, ops[σt.m.pc + 1]? = some (.CmpRI a imm) → imm.bv.signExtend 64 = 0)
    (hload : Loads ops pcs 0)
    (hpend : σt.proc.pendingExit = none)
    (hfr : ∀ fr ∈ σt.frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
      ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
    (hres : row.resumes = .next)
    (hk : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    (hz : mabi.excClassOf 0 = none)
    (hrs : MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals row σt tr σt')
    (hraised : RowRaises P mabi row σs σt) :
    σt'.m.regs P.arch.retReg = 0 ∧ ∃ e trs g,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents trs = BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr ∧
      RaiseFrom.RaisesFrom P.runtime P.code σs trs e g ∧
      unwW P mabi pcs.length 0 σs σt' := by
  have hpend' := hk _ _ _ _ hrs hraised.1 hpend
  have hpos : 0 < pcs.length := hpc.1
  obtain ⟨hret, e, trs, g, htr, hsrc, hexc⟩ := hraised.2 _ _ hrs
  obtain ⟨hR, hout, -⟩ := hrs
  rw [hres] at hR
  obtain ⟨hpc', hfunc, hfrs, -, -⟩ := hR
  have hp0 := pcs_zero hpos h0
  have hcls : MachEv.ctxWord mabi σt' .excClass ≠ 0 := fun h => by
    have h1 := hexc.1
    rw [h, hz] at h1
    cases h1
  refine ⟨hret, e, trs, g, htr, hsrc, e, ops, pcs, hpos, ⟨trs, g, hsrc⟩, rfl, by rw [hfunc]; exact hops,
    by rw [hfunc]; exact hpc.run, by rw [hpc', hp0], hout,
    ⟨.inr hload, fun r v hc => by
      obtain ⟨rfl, a, imm, h, rfl⟩ := hpc.carries_zero h0 hc
      exact hret.trans (hc0 a imm h).symm⟩, fun l hl => ?_, hpend', hcls,
    ⟨e, hexc, rfl, rfl⟩, by rw [hfrs]; exact hfr⟩
  rw [hp0] at hl
  exact absurd hl (hj0 l)

/-- **Whatever a row does from `σt`, it throws**: it answers the non-value with an exception recorded that the source's
step from `σs` raises, owing the row's events. -/
def RowThrows (P : WProg World) (mabi : MachEv.Abi) (row : MachEv.AbiRow) (σs : State World)
    (σt : MachEv.State World) : Prop :=
  row.sem ≠ .recvPeek ∧ ∀ (tr : Trace) (σt' : MachEv.State World),
    MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals row σt tr σt' →
    σt'.m.regs P.arch.retReg = MachEv.theNonValue ∧ ∃ e trs,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents trs = BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr ∧
      (∃ g, RaiseFrom.RaisesFrom P.runtime P.code σs trs e g) ∧ MachEv.ExcOf P.arch mabi P.prog σt' e

/-- **The runtime's addition or subtraction whose operands are no numbers** (`RowSem.arith`): it throws what the source's
operation raises, with no event. -/
theorem rowThrows_arith {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {σs : State World}
    {σt : MachEv.State World} {op : I64Op} (hsem : row.sem = .arith op) {va vb : FullVal} {e : Exception}
    (ha : FullRepr (MachEv.heapView P.arch P.prog σt) (P.arch.arg σt.m 1) va)
    (hb : FullRepr (MachEv.heapView P.arch P.prog σt) (P.arch.arg σt.m 2) vb)
    (hv : arithClass (mixedArithmetic op.floatOp op.eval va vb) = .error e)
    (hsrc : ∃ g, RaiseFrom.RaisesFrom P.runtime P.code σs [] e g) : RowThrows P mabi row σs σt := by
  refine ⟨by rw [hsem]; nofun, fun tr σt' hrs => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hS, -⟩ := hrs
  rw [hsem] at hS
  unfold MachEv.RowSem.holds at hS
  obtain ⟨rfl, -, va', vb', ha', hb', hout⟩ := hS
  obtain rfl := FullRepr.functional ha' ha
  obtain rfl := FullRepr.functional hb' hb
  rw [hv] at hout
  exact ⟨hout.1, e, [], rfl, hsrc, hout.2⟩

/-- **A row that throws, before its window** (ARITH-CALL-RUN): it lands the target at step 0 of the code after it, whose
check reads the return register (`hc0`), over the window's moves and reloads. -/
theorem unwW_entry_throws {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow}
    {σs : State World} {σt σt' : MachEv.State World} {tr : Trace}
    {ops : List mach.MachOp} {pcs : List Nat}
    (hops : P.prog.funcs[σt.func]? = some ops) (hpc : RunCode P.arch P.prog σt.func ops pcs)
    (h0 : pcs[0]? = some (σt.m.pc + 1)) (hj0 : ∀ l, ops[σt.m.pc + 1]? ≠ some (.Jcc .Eq l))
    (hc0 : ∀ r v, Carries ops pcs 0 r v → r = P.arch.retReg ∧ v = MachEv.theNonValue)
    (hpend : σt.proc.pendingExit = none)
    (hfr : ∀ fr ∈ σt.frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
      ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
    (hres : row.resumes = .next)
    (hk : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    (hz : mabi.excClassOf 0 = none)
    (hrs : MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals row σt tr σt')
    (hraised : RowThrows P mabi row σs σt) :
    σt'.m.regs P.arch.retReg = MachEv.theNonValue ∧ ∃ e trs g,
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents trs = BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr ∧
      RaiseFrom.RaisesFrom P.runtime P.code σs trs e g ∧
      unwW P mabi pcs.length 0 σs σt' := by
  have hpend' := hk _ _ _ _ hrs hraised.1 hpend
  have hpos : 0 < pcs.length := hpc.pos
  obtain ⟨hret, e, trs, htr, ⟨g, hsrc⟩, hexc⟩ := hraised.2 _ _ hrs
  obtain ⟨hR, hout, -⟩ := hrs
  rw [hres] at hR
  obtain ⟨hpc', hfunc, hfrs, -, -⟩ := hR
  have hp0 := pcs_zero hpos h0
  have hcls : MachEv.ctxWord mabi σt' .excClass ≠ 0 := fun h => by
    have h1 := hexc.1
    rw [h, hz] at h1
    cases h1
  refine ⟨hret, e, trs, g, htr, hsrc, e, ops, pcs, hpos, ⟨trs, g, hsrc⟩, rfl, by rw [hfunc]; exact hops,
    by rw [hfunc]; exact hpc, by rw [hpc', hp0], hout,
    ⟨.inl hret, fun r v hc => by
      obtain ⟨rfl, rfl⟩ := hc0 r v hc
      exact hret⟩, fun l hl => ?_, hpend', hcls,
    ⟨e, hexc, rfl, rfl⟩, by rw [hfrs]; exact hfr⟩
  rw [hp0] at hl
  exact absurd hl (hj0 l)

/-! ## N2: a call's folded check and propagation block form a `PropCode` -/

/-- The ops of the propagation block, from its label to its `Ret`: labels, the `MovRI retReg, NV`
and the function's nonzero `FrameExit` (T11's `PropBlock`, `SegprodPProp.propBlock_opAt`). -/
def BlockOp (arch : MachEv.Arch) (prog : MachEv.Prog) (g : Nat) (op : mach.MachOp) : Prop :=
  (∃ x, op = .Label x) ∨
    (∃ d imm, op = .MovRI d imm ∧ d.val = arch.retReg ∧ imm.bv = MachEv.theNonValue) ∨
    (∃ fr, op = .FrameExit fr ∧ fr.val = prog.frameSize g ∧ fr.val ≠ 0)

/-- The code after a call: the folded check at `a`, `a + 1`, then the block `[lp, i2]`. -/
def foldPcs (a lp i2 : Nat) : List Nat := a :: (a + 1) :: (List.range (i2 + 1 - lp)).map (lp + ·)

theorem foldPcs_length (a lp i2 : Nat) (h : lp ≤ i2) : (foldPcs a lp i2).length = i2 + 3 - lp := by
  simp [foldPcs]; omega

/-- **N2, the code shape**: the folded check `CmpRI retReg, NV; Jcc Eq l` (or against `0`, a packed resolver's) at `a`, the label `l`
unique at `lp`, block ops up to a `Ret` at `i2`: a `PropCode` from `a`. -/
theorem propCode_fold {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat}
    {ops : List mach.MachOp} {a lp i2 : Nat} {c : Std.U8} {imm : Std.I32} {l : Std.U32}
    (hcmp : ops[a]? = some (.CmpRI c imm)) (hc : c.val = arch.retReg)
    (himm : imm.bv.signExtend 64 = MachEv.theNonValue ∨ imm.bv.signExtend 64 = 0)
    (hjcc : ops[a + 1]? = some (.Jcc .Eq l)) (hl : LabelAt ops l lp)
    (hu : ∀ k', LabelAt ops l k' → k' = lp) (hle : lp ≤ i2)
    (hblk : ∀ j, lp ≤ j → j < i2 → ∃ op, ops[j]? = some op ∧ BlockOp arch prog g op)
    (hret : ops[i2]? = some .Ret) (once : PopsOnce ops lp i2) :
    PropCode arch prog g ops (foldPcs a lp i2) := by
  have hlen := foldPcs_length a lp i2 hle
  have none_cmp : ∀ t, lp + t ≤ i2 → ∀ (a' : Std.U8) (imm' : Std.I32), ops[lp + t]? ≠ some (.CmpRI a' imm') := by
    intro t ht a' imm' h
    rcases Nat.lt_or_ge (lp + t) i2 with h' | h'
    · obtain ⟨op, hop, hb⟩ := hblk (lp + t) (by omega) h'
      rw [hop] at h
      cases h
      rcases hb with ⟨x, hx⟩ | ⟨d, imm', hx, -⟩ | ⟨fr, hx, -⟩ <;> cases hx
    · rw [show lp + t = i2 by omega, hret] at h
      cases h
  refine ⟨by omega, ?_, ⟨i2, ?_, hret⟩, ?_, ?_, ?_⟩
  · intro k hk
    rcases k with _ | _ | t
    · exact .cmp hcmp hc himm
    · simp only [foldPcs, List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_map,
        List.getElem_range, Nat.add_zero]
      exact .jcc hjcc hl hu
    · simp only [foldPcs, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      rw [show lp + (t + 1) = lp + t + 1 by omega]
      obtain ⟨op, hop, hb⟩ := hblk (lp + t) (by omega) (by omega)
      rcases hb with ⟨x, rfl⟩ | ⟨d, imm', rfl, hd, hi⟩ | ⟨fr, rfl, hf, hnz⟩
      · exact .label hop
      · exact .movNV hop hd hi
      · exact .frameExit hop hf hnz
  · rw [List.getLast?_eq_getElem?, hlen, show i2 + 3 - lp - 1 = (i2 - lp) + 2 by omega,
      List.getElem?_eq_getElem (by omega)]
    simp only [foldPcs, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
    congr 1; omega
  · intro k hk l' hj
    rcases k with _ | t
    · exact ⟨c, imm, hcmp⟩
    · simp only [foldPcs, List.getElem_cons_succ, List.getElem_map, List.getElem_range] at hj
      rcases Nat.lt_or_ge (lp + t) i2 with h | h
      · obtain ⟨op, hop, hb⟩ := hblk (lp + t) (by omega) h
        rw [hop] at hj
        cases hj
        rcases hb with ⟨x, hx⟩ | ⟨d, imm', hx, -⟩ | ⟨fr, hx, -⟩ <;> cases hx
      · have : lp + t = i2 := by omega
        rw [this, hret] at hj
        cases hj
  · intro k hk a' imm' h
    rcases k with _ | t
    · simp only [foldPcs, List.getElem_cons_succ, List.getElem_cons_zero] at h
      rw [hjcc] at h
      cases h
    · simp only [foldPcs, List.getElem_cons_succ, List.getElem_map, List.getElem_range] at h
      exact none_cmp t (by omega) a' imm' h
  · intro k m hk hm hkm f f' h h'
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases k with _ | _ | k
    · have h1 : ops[a]? = some (.FrameExit f) := h
      rw [hcmp] at h1
      cases h1
    · have h1 : ops[a + 1]? = some (.FrameExit f) := h
      rw [hjcc] at h1
      cases h1
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [foldPcs, List.getElem_cons_succ, List.getElem_map, List.getElem_range] at h h'
    have h2 : lp + m ≠ i2 := fun e => by rw [e, hret] at h'; cases h'
    exact once _ _ (Nat.le_add_right _ _) (by omega) (by omega) f f' h h'

end BeamcProofs.RouteB.Checker.CutUnwindEntry
