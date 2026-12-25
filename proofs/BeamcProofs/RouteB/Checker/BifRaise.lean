import BeamcProofs.CertCheck.BifVals
import BeamcProofs.RouteB.Checker.CutCompose
import BeamcProofs.RouteB.Checker.CutUnwindEntry

/-!
# A builtin call that raises, on the source's side (SAME-REQUEST, STEP-RAISED; LV)

The machine's builtin call at a paired barrier raised `e`. The source, some signal fetches behind (`Ahead`), makes the
same request at its row (`BifVals.BifRow`), so it gets the same answer (`Runtime.FetchLocal`), and with no handler in
any frame (`CutUnwindEntry.NoHandlers`) its step ends the run with the uncaught exit (`bifRow_raises`):

* `callImport_raised`: the twin of `BifReturn.callImport_ret`;
* `bifRow_raises`: at a `CallBif` row and at a `TailCallBif`;
* `raised_same`: from the machine's request; the consumer is `RtcallClause.BifSite.raised` (`RtOutRun`).

Named premises: `notApply` and `builtin`, as in `BifReturn`; `plain`, no argument is a match context, is given in
`raised_same` by the argument words (`argsRepr_no_ctx`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.BifRaise

open BeamcProofs.CertCheck.BifReturn (step_callBif step_tailBif)
open BeamcProofs.CertCheck.BifVals (BifRow)
open BeamcProofs.CertCheck.CutWalk (CutCtx)
open BeamcProofs.CertCheck.SrcBif (charge_keeps)
open BeamcProofs.CertCheck.WorldAhead (argsRepr_functional Ahead)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers unwind_noHandler)
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch Prog heapView ArgsRepr)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Top

variable {World : Type}

/-- **An import call of a builtin that raises `e`**, in any mode, with no handler anywhere: the run's end. -/
theorem callImport_raised {runtime : Runtime World} {p : Program} {s : State World} {modAtom funAtom : Nat}
    {ops : List Operand} {args : List FullVal} {e : Exception} (mode : CallMode)
    (reads : ops.mapM (Operand.read s.frame.regs) = some args)
    (notApply : runtime.isApply modAtom funAtom args.length = false)
    (builtin : p.exports modAtom funAtom args.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ args)
    (raised : (runtime.bifStep s.process.world s.currentModule modAtom funAtom args).1 = .raised e)
    (hn : NoHandlers s) :
    ∃ trs, eraseInternalEvents trs =
        eraseInternalEvents (runtime.bifStep s.process.world s.currentModule modAtom funAtom args).2.2 ∧
      execTerm runtime p s (.callImport modAtom funAtom ops mode) = .done (trs ++ [.evExit e]) (.exited e) := by
  obtain ⟨c1, -, -, -⟩ := charge_keeps s runtime 1
  rcases hb : runtime.bifStep s.process.world s.currentModule modAtom funAtom args with ⟨o, w, tb⟩
  rw [hb] at raised
  simp only at raised
  subst raised
  have hcb : runtime.callBif (s.charge runtime 1).2.process s.currentModule modAtom funAtom args =
      (.raised e, { (s.charge runtime 1).2.process with world := w }, tb) := by
    unfold Runtime.callBif
    rw [Runtime.bifCall_of_no_ctx plain, c1, hb]
  have quiet : eraseInternalEvents (s.charge runtime 1).1 = [] := by
    simp only [State.charge, Spec.charge]
    split <;> rfl
  refine ⟨(s.charge runtime 1).1 ++ tb, by rw [eraseInternalEvents_append, quiet, List.nil_append], ?_⟩
  simp only [execTerm, reads, callExt, invokeExport, notApply, Bool.false_eq_true, ↓reduceIte, invokeResolved,
    builtin]
  rw [show s.charge runtime 1 = ((s.charge runtime 1).1, (s.charge runtime 1).2) from rfl]
  simp only [show (s.charge runtime 1).2.currentModule = s.currentModule from rfl, hcb]
  show TracedStep.prepend (s.charge runtime 1).1 (TracedStep.prepend tb
    (unwind { (s.charge runtime 1).2.process with world := w } e s.frame s.stack)) = _
  rw [unwind_noHandler _ _ hn.1 hn.2]
  simp only [TracedStep.prepend, List.append_assoc]

/-- **The source's row of a builtin that raises ends the run**, the row having no exception edge. -/
theorem bifRow_raises {X : CutCtx World} {σ : State World} {m fn : U32} {vs : List FullVal}
    (row : BifRow X σ m fn vs false) (md : σ.currentModule = X.m)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ vs) {e : Exception}
    (raised : (X.runtime.bifStep σ.process.world σ.currentModule m.val fn.val vs).1 = .raised e)
    (hn : NoHandlers σ) :
    ∃ trs, eraseInternalEvents trs =
        eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule m.val fn.val vs).2.2 ∧
      FullSsa.step X.runtime X.code σ = .done (trs ++ [.evExit e]) (.exited e) := by
  cases row with
  | row flag edge code hb hk pc reads ty =>
    rename_i fail
    cases fail with
    | some _ => simp at flag
    | none =>
      obtain ⟨trs, h1, h2⟩ := callImport_raised (p := X.code) (.keep _) reads notApply builtin plain raised hn
      exact ⟨trs, h1, (step_callBif code hb md pc hk).trans h2⟩
  | tail _ code hb hbif pc reads =>
    obtain ⟨trs, h1, h2⟩ := callImport_raised (p := X.code) .tail reads notApply builtin plain raised hn
    exact ⟨trs, h1, (step_tailBif code hb md pc hbif).trans h2⟩

/-- **The machine's call raised, so the source's does**: the same request, from a world some fetches behind. `step`,
`repr`: the machine's request, the words `ws` its arguments; `same`: they represent the source's. -/
theorem raised_same {X : CutCtx World} {σ : State World} {σt : MachEv.State World} {m fn : U32} {vs us : List FullVal}
    (row : BifRow X σ m fn vs false) (md : σ.currentModule = X.m)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) (hn : NoHandlers σ)
    {admitted : Nat → Nat → Nat → Prop} (fl : X.runtime.FetchLocal admitted)
    (adm : admitted m.val fn.val vs.length) (ahead : Ahead X.runtime X.arch X.prog σ σt)
    (hmod : X.prog.modAtom σt.func = X.m) {ws : List (BitVec 64)}
    (same : ArgsRepr (heapView X.arch X.prog σt) ws vs) (repr : ArgsRepr (heapView X.arch X.prog σt) ws us)
    {e : Exception} {w₁ : World} {ev : Trace}
    (step : X.runtime.bifStep σt.proc.world (X.prog.modAtom σt.func) m.val fn.val us = (.raised e, w₁, ev)) :
    ∃ trs, eraseInternalEvents trs = eraseInternalEvents ev ∧
      stepEnds (low X.runtime X.code) σ (trs ++ [.evExit e]) (.exited e) := by
  obtain rfl := argsRepr_functional repr same
  obtain ⟨-, msgs, f, -⟩ := ahead
  rw [hmod, ← md] at step
  have o := fl _ _ _ msgs σ.currentModule m.val fn.val _ adm f
  have t := X.runtime.bifStep_trace_of_outcome o
  rw [step] at o t
  obtain ⟨trs, h1, h2⟩ := bifRow_raises row md notApply builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) o.symm hn
  refine ⟨trs, h1.trans (congrArg eraseInternalEvents t.symm), ?_⟩
  show resumeStep (FullSsa.step X.runtime X.code) σ = _
  simp [resumeStep, h2]

end BeamcProofs.RouteB.Checker.BifRaise
