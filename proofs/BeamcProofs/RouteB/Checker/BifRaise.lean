import BeamcProofs.CertCheck.BifVals
import BeamcProofs.RouteB.Checker.CutCompose
import BeamcProofs.RouteB.Checker.CutUnwindEntry
import BeamcProofs.RouteB.Checker.RaiseFrom

/-!
# A builtin call that raises, on the source's side (SAME-REQUEST, STEP-RAISED; LV)

The machine's builtin call at a paired barrier raised `e`. The source, some signal fetches behind (`Ahead`), makes the
same request at its row (`BifVals.BifRow`), so it gets the same answer (`Runtime.FetchApart`) and its step unwinds the
exception from the process after the call (`RaiseFrom.RaisesFrom`):

* `callImport_raised`: the twin of `BifReturn.callImport_ret`;
* `bifRow_raises`: at a `CallBif` row and at a `TailCallBif`;
* `raised_from`: from the machine's request; the consumer is `RtcallClause.BifSite.raised` (`RtOutRun`);
* `ends_noHandlers`: with no handler in any frame (`CutUnwindEntry.NoHandlers`) that step ends the run with the uncaught
  exit.

Named premises: `notApply` and `builtin`, as in `BifReturn`; `plain`, no argument is a match context, is given in
`raised_from` by the argument words (`argsRepr_no_ctx`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.BifRaise

open BeamcProofs.CertCheck.BifReturn (step_callBif step_tailBif)
open BeamcProofs.CertCheck.BifVals (BifRow)
open BeamcProofs.CertCheck.CutWalk (CutCtx)
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.WorldAhead (argsRepr_functional Ahead)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers unwind_noHandler)
open BeamcProofs.RouteB.Checker.RaiseFrom (RaisesFrom low_of_unwind)
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch Prog heapView ArgsRepr)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Spec.FullSsa.Frame (tprepend_prepend)
open BeamcProofs.Top

variable {World : Type}

/-- **An import call of a builtin that raises `e`**, in any mode, unwinds it from the caller's frame, at the process the
call leads to. -/
theorem callImport_raised {runtime : Runtime World} {p : Program} {s : State World} {modAtom funAtom : Nat}
    {ops : List Operand} {args : List FullVal} {e : Exception} (mode : CallMode)
    (reads : ops.mapM (Operand.read s.frame.regs) = some args)
    (notApply : runtime.isApply modAtom funAtom args.length = false)
    (builtin : p.exports modAtom funAtom args.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ args)
    (raised : (runtime.bifStep s.process.world s.currentModule modAtom funAtom args).1 = .raised e) :
    ∃ trs pr, eraseInternalEvents trs =
        eraseInternalEvents (runtime.bifStep s.process.world s.currentModule modAtom funAtom args).2.2 ∧
      Called runtime s { s with process := pr } modAtom funAtom args ∧
      execTerm runtime p s (.callImport modAtom funAtom ops mode) =
        (unwind pr e s.frame s.stack).prepend trs := by
  obtain ⟨c1, c2, c3, -⟩ := charge_keeps s runtime 1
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
  refine ⟨(s.charge runtime 1).1 ++ tb, { (s.charge runtime 1).2.process with world := w },
    by rw [eraseInternalEvents_append, quiet, List.nil_append], ⟨by rw [hb], c2, c3⟩, ?_⟩
  simp only [execTerm, reads, callExt, invokeExport, notApply, Bool.false_eq_true, ↓reduceIte, invokeResolved,
    builtin]
  rw [show s.charge runtime 1 = ((s.charge runtime 1).1, (s.charge runtime 1).2) from rfl]
  simp only [show (s.charge runtime 1).2.currentModule = s.currentModule from rfl, hcb]
  show TracedStep.prepend (s.charge runtime 1).1 (TracedStep.prepend tb
    (unwind { (s.charge runtime 1).2.process with world := w } e s.frame s.stack)) = _
  exact tprepend_prepend _ _ _

/-- **The source's row of a builtin that raises unwinds the exception**, the row having no exception edge. -/
theorem bifRow_raises {X : CutCtx World} {σ : State World} {m fn : U32} {vs : List FullVal}
    (row : BifRow X σ m fn vs false) (md : σ.currentModule = X.m)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin)
    (plain : ∀ address, FullVal.matchCtx address ∉ vs) {e : Exception}
    (raised : (X.runtime.bifStep σ.process.world σ.currentModule m.val fn.val vs).1 = .raised e)
    (clear : σ.frame.handlers = []) :
    ∃ trs pr, eraseInternalEvents trs =
        eraseInternalEvents (X.runtime.bifStep σ.process.world σ.currentModule m.val fn.val vs).2.2 ∧
      Called X.runtime σ { σ with process := pr } m.val fn.val vs ∧
      RaisesFrom X.runtime X.code σ trs e { σ with process := pr } := by
  cases row with
  | row flag edge code hb hk pc reads ty =>
    rename_i fail
    cases fail with
    | some _ => simp at flag
    | none =>
      obtain ⟨trs, pr, h1, h2, h3⟩ := callImport_raised (p := X.code) (.keep _) reads notApply builtin plain raised
      exact ⟨trs, pr, h1, h2, low_of_unwind ((step_callBif code hb md pc hk).trans h3) clear⟩
  | tail _ code hb hbif pc reads =>
    obtain ⟨trs, pr, h1, h2, h3⟩ := callImport_raised (p := X.code) .tail reads notApply builtin plain raised
    exact ⟨trs, pr, h1, h2, low_of_unwind ((step_tailBif code hb md pc hbif).trans h3) clear⟩

/-- **The machine's call raised, so the source's does**: the same request, from a world some messages behind. `step`,
`repr`: the machine's request, the words `ws` its arguments; `same`: they represent the source's. -/
theorem raised_from {X : CutCtx World} {σ : State World} {σt : MachEv.State World} {m fn : U32} {vs us : List FullVal}
    (row : BifRow X σ m fn vs false) (md : σ.currentModule = X.m)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) (clear : σ.frame.handlers = [])
    (fa : X.runtime.FetchApart σt.proc.pid X.prog.f0Adm)
    (adm : X.prog.f0Adm m.val fn.val vs.length) (ahead : Ahead X.runtime X.arch X.prog σ σt)
    (hmod : X.prog.modAtom σt.func = X.m) {ws : List (BitVec 64)}
    (same : ArgsRepr (heapView X.arch X.prog σt) ws vs) (repr : ArgsRepr (heapView X.arch X.prog σt) ws us)
    {e : Exception} {w₁ : World} {ev : Trace}
    (step : X.runtime.bifStep σt.proc.world (X.prog.modAtom σt.func) m.val fn.val us = (.raised e, w₁, ev)) :
    ∃ trs pr, eraseInternalEvents trs = eraseInternalEvents ev ∧
      Called X.runtime σ { σ with process := pr } m.val fn.val vs ∧
      RaisesFrom X.runtime X.code σ trs e { σ with process := pr } := by
  obtain rfl := argsRepr_functional repr same
  obtain ⟨-, msgs, f, -⟩ := ahead
  rw [hmod, ← md] at step
  have o := fa.builtin σ.currentModule m.val fn.val _ adm f
  have t := X.runtime.bifStep_trace_of_outcome o
  rw [step] at o t
  obtain ⟨trs, pr, h1, h2, h3⟩ := bifRow_raises row md notApply builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) o.symm clear
  exact ⟨trs, pr, h1.trans (congrArg eraseInternalEvents t.symm), h2, h3⟩

/-- **`raised_from` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path): when
`σsync.process.world = σt.proc.world`, the builtin raise matches directly without `FetchApart` or `f0Adm`. -/
theorem raised_from_sync {X : CutCtx World} {σsync : State World} {σt : MachEv.State World} {m fn : U32}
    {vs us : List FullVal} (row : BifRow X σsync m fn vs false) (md : σsync.currentModule = X.m)
    (notApply : X.runtime.isApply m.val fn.val vs.length = false)
    (builtin : X.code.exports m.val fn.val vs.length = .builtin) (clear : σsync.frame.handlers = [])
    (sameWorld : σsync.process.world = σt.proc.world) (hmod : X.prog.modAtom σt.func = X.m)
    {ws : List (BitVec 64)} (same : ArgsRepr (heapView X.arch X.prog σt) ws vs)
    (repr : ArgsRepr (heapView X.arch X.prog σt) ws us) {e : Exception} {w₁ : World} {ev : Trace}
    (step : X.runtime.bifStep σt.proc.world (X.prog.modAtom σt.func) m.val fn.val us = (.raised e, w₁, ev)) :
    ∃ trs pr, eraseInternalEvents trs = eraseInternalEvents ev ∧
      Called X.runtime σsync { σsync with process := pr } m.val fn.val vs ∧
      RaisesFrom X.runtime X.code σsync trs e { σsync with process := pr } := by
  have hus : us = vs := argsRepr_functional repr same
  have st : X.runtime.bifStep σsync.process.world σsync.currentModule m.val fn.val vs = (.raised e, w₁, ev) := by
    rw [sameWorld, md, ← hmod, ← hus]; exact step
  have o : (X.runtime.bifStep σsync.process.world σsync.currentModule m.val fn.val vs).1 = .raised e := by
    rw [st]
  obtain ⟨trs, pr, h1, h2, h3⟩ := bifRow_raises row md notApply builtin
    (BeamcProofs.Sim.F0.argsRepr_no_ctx same) o clear
  rw [st] at h1
  exact ⟨trs, pr, h1, h2, h3⟩

/-- **With no handler anywhere what is left of a raise ends the run** (`RaisesFrom.ends` past every frame). -/
theorem ends_noHandlers {runtime : Runtime World} {code : Program} {σ g : State World} {trs : Trace} {e : Exception}
    (h : RaisesFrom runtime code σ trs e g) (hn : NoHandlers g) :
    stepEnds (low runtime code) σ (trs ++ [.evExit e]) (.exited e) := by
  show low runtime code σ = _
  rw [h.step, unwind_noHandler _ _ hn.1 hn.2]
  rfl

end BeamcProofs.RouteB.Checker.BifRaise
