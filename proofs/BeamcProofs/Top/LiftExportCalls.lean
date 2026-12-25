import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftKeptCallRow

/-! # A call of a named function on both sides (G4 and G5 `call`)

The source calls `m:f` of a module's import table (`callExt`). The lifter has three rows for it, by what the import
is: a call of the builtin, an `apply` of the two atoms, or a direct call of the function the program exports.

* `ExportCallSite` covers the first two, for any callee (`export_kept_site`, `export_tail_site`). An `apply` emits
  `evApply`, which the observation erases.
* `LinkedCall` is the third: it always enters the function (`linked_kept_site`, `linked_tail_site`).
-/

namespace BeamcProofs.Top.LiftExportCalls

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftIndirect (Callee Resolution)
open BeamcProofs.Sim.BeamToSsa.LiftSsaExt (ExportCallSite TailExportSite)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftKeptCallRow

set_option maxHeartbeats 2000000

variable {World : Type}

/-! ## Where the call goes -/

section Goes

variable {runtime : Runtime World} {exports : Exports} {funs : FunEntries} {values : List FullVal} {m f : Nat}
  {outcome : LiftIndirect.Outcome}

/-- A call of `m:f` runs what the `apply` of the two atoms runs. -/
theorem invokeExport_goes (goes : Goes runtime exports funs values (.apply (.atom m) (.atom f)) outcome)
    (s : State World) (mode : CallMode) :
    invokeExport runtime exports funs s m f values mode = outcome.exec runtime s mode := by
  cases goes with
  | resolved resolves => exact resolves.invokeExport_apply s mode
  | builtin target exported notApply =>
    cases target
    rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, exported]
    rfl

end Goes

/-- The source's step at a call of `m:f`. -/
theorem call_ext_step (runtime : Runtime World) {source : LiftGuard.SourceProgram} {s : State World} {m f : Nat}
    {args : List FullBeam.Src} {mode : CallMode} {values : List FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.callExt m f args mode)))
    (read : args.mapM (FullBeam.Src.read s.frame.regs) = some values) :
    LiftGuard.sourceStep runtime source s =
      ((invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f values mode).prepend
        []).prepend (s.charge runtime 1).1 := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched]
  simp only [FullBeam.exec, read, callExt]
  cases invokeExport runtime source.tables.exports source.tables.funs (s.charge runtime 1).2 m f values mode <;> rfl

/-- A call of `m:f` that is not stuck reads its arguments. -/
theorem call_ext_reads {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World} {m f : Nat}
    {args : List FullBeam.Src} {mode : CallMode}
    (fetched : source.fetch s.frame.point = some (.reference (.callExt m f args mode)))
    (notStuck : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ∃ values, args.mapM (FullBeam.Src.read s.frame.regs) = some values := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at notStuck
  cases read : args.mapM (FullBeam.Src.read s.frame.regs) with
  | some values => exact ⟨values, rfl⟩
  | none => exact (notStuck (by simp only [FullBeam.exec, read])).elim

/-- **Both halves of a call's simulation**: a continuing step is matched, and a call that ends the run ends the
target's. -/
def Simulated (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (folded : LiftGuard.SourceProgram)
    (lifted : LiftSsaExt.Program) (s t : State World) : Prop :=
  (∀ trace s', LiftGuard.sourceStep runtime folded s = .next trace s' →
    ∃ raw t', ObservedSteps core runtime folded lifted s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime lifted) t raw t' ∧ StatesAgree core lifted s' t') ∧
  ((∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s))

section Sites

variable {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t u : State World} {values : List FullVal}
  {m f dst : Nat} {args : List FullBeam.Src} {call : FullSsa.Term} {events setup : Trace}

/-! ## The builtin and the `apply` -/

/-- **A kept call of `m:f`** that the target makes as a builtin call or as an `apply`, with or without a handler. -/
theorem export_kept_site (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (row : KeptCall core lifted s u dst call) (prelude : LiftBranchTrace.Prefix runtime lifted t u setup)
    (fetched : folded.fetch s.frame.point = some (.reference (.callExt m f args (.keep 0))))
    (read : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (site : ExportCallSite u.frame.regs m f values (.keep dst) call events)
    (silent : eraseInternalEvents events = [])
    (targetClear : t.frame.handlers = []) (sameModule : s.currentModule = u.currentModule)
    (agreement : StatesAgree core lifted s t) (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    Simulated runtime core folded lifted s t := by
  obtain ⟨outcome, goes⟩ := apply_goes runtime folded.tables.exports folded.tables.funs values (.atom m) (.atom f)
  obtain ⟨targetOutcome, paired, targetGoes⟩ := LiftCalleeTables.goes_transfer setting shape bifs goes
  have sourceRun : LiftGuard.sourceStep runtime folded s =
      ((outcome.exec runtime (s.charge runtime 1).2 (.keep 0)).prepend []).prepend (s.charge runtime 1).1 := by
    rw [call_ext_step runtime fetched read, invokeExport_goes goes]
  have sameEvents : eraseInternalEvents ([] : Trace) = eraseInternalEvents events := silent.symm
  cases row with
  | plain sourceClear fetchedT modes =>
    have targetRun : LiftSsaExt.step runtime lifted u = afterMode lifted u
        (outcomeReturns runtime (u.charge runtime 1).2 targetOutcome) (.keep dst)
        (((targetOutcome.exec runtime (u.charge runtime 1).2 (.keep dst)).prepend events).prepend
          (u.charge runtime 1).1) := by
      rw [site.step_keep runtime lifted fetchedT, invokeExport_goes targetGoes]
      rfl
    exact ⟨fun trace s' step => plain_outcome_matched paired sourceRun targetRun sameEvents prelude modes sourceClear
        targetClear sameModule agreement step,
      fun noNext => plain_outcome_stop paired sourceRun targetRun sameEvents prelude modes sourceClear targetClear
        sameModule agreement noNext notStuck⟩
  | caught handler outer target active fetchedT kind saved resume =>
    obtain ⟨trace, s', step, matched⟩ := caught_callee_matched paired sourceRun prelude fetchedT
      (fun v regs => by
        have here : ExportCallSite v.frame.regs m f values (.keep dst) call events := by rw [regs]; exact site
        rw [here.execute runtime lifted.tables, invokeExport_goes targetGoes])
      active targetClear kind sameModule agreement saved resume sameEvents
    refine ⟨fun trace' s'' step' => ?_, fun noNext => (noNext _ _ step).elim⟩
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step step'
    exact matched

/-- **A tail call of `m:f`** that the target makes as a builtin call or as an `apply`, where no handler is open. -/
theorem export_tail_site (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (fetchedT : lifted.fetch u.frame.point = some (.reference (.control call)))
    (prelude : LiftBranchTrace.Prefix runtime lifted t u setup)
    (fetched : folded.fetch s.frame.point = some (.reference (.callExt m f args .tail)))
    (read : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (site : TailExportSite u m f values call events) (silent : eraseInternalEvents events = [])
    (clear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (sameModule : s.currentModule = u.currentModule) (agreement : StatesAgree core lifted s t)
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) : Simulated runtime core folded lifted s t := by
  obtain ⟨outcome, goes⟩ := apply_goes runtime folded.tables.exports folded.tables.funs values (.atom m) (.atom f)
  obtain ⟨targetOutcome, paired, targetGoes⟩ := LiftCalleeTables.goes_transfer setting shape bifs goes
  have sourceRun : LiftGuard.sourceStep runtime folded s =
      ((outcome.exec runtime (s.charge runtime 1).2 .tail).prepend []).prepend (s.charge runtime 1).1 := by
    rw [call_ext_step runtime fetched read, invokeExport_goes goes]
  have sameEvents : eraseInternalEvents ([] : Trace) = eraseInternalEvents events := silent.symm
  have targetRun : LiftSsaExt.step runtime lifted u = afterMode lifted u
      (outcomeReturns runtime (u.charge runtime 1).2 targetOutcome) .tail
      (((targetOutcome.exec runtime (u.charge runtime 1).2 .tail).prepend events).prepend
        (u.charge runtime 1).1) := by
    rw [LiftSsaExt.TailExportSite.step runtime lifted site fetchedT, invokeExport_goes targetGoes,
      builtinReturns_goes targetGoes]
    rfl
  exact ⟨fun trace s' step => plain_outcome_matched paired sourceRun targetRun sameEvents prelude .tail clear
      targetClear sameModule agreement step,
    fun noNext => plain_outcome_stop paired sourceRun targetRun sameEvents prelude .tail clear targetClear sameModule
      agreement noNext notStuck⟩

/-! ## The direct call -/

/-- **A call the linker resolved to the entry `pc` of the exported function `m:f`**: a call of the entry in the
function's own module, an import of the export elsewhere. -/
inductive LinkedCall (runtime : Runtime World) (program : LiftSsaExt.Program) (t : State World) (m f pc : Nat)
    (values : List FullVal) (mode : CallMode) : FullSsa.Term → Prop
  | same {ops : List FullSsa.Operand} : t.currentModule = m →
      ops.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      LinkedCall runtime program t m f pc values mode (.callDirect pc ops mode)
  | other {ops : List FullSsa.Operand} : ops.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      runtime.isApply m f values.length = false → program.tables.exports m f values.length = .function pc →
      LinkedCall runtime program t m f pc values mode (.callImport m f ops mode)

variable {pc spc : Nat} {mode : CallMode}

/-- The call enters the function. -/
theorem LinkedCall.execute (linked : LinkedCall runtime lifted t m f pc values mode call) (v : State World)
    (regs : v.frame.regs = t.frame.regs) (module : v.currentModule = t.currentModule) :
    FullSsa.execTerm runtime lifted.tables v call =
      (enterCall (v.charge runtime 1).2 ⟨m, pc⟩ values mode).prepend (v.charge runtime 1).1 := by
  cases linked with
  | same here reads =>
    obtain rfl := module.trans here
    simp only [FullSsa.execTerm, regs, reads]
    rfl
  | other reads notApply resolved =>
    simp only [FullSsa.execTerm, regs, reads]
    change (invokeExport runtime _ _ (v.charge runtime 1).2 m f values mode).prepend (v.charge runtime 1).1 = _
    rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolved]

theorem LinkedCall.step_kept {dsts : List Nat}
    (linked : LinkedCall runtime lifted t m f pc values (.keepMany dsts) call)
    (fetched : lifted.fetch t.frame.point = some (.reference (.control call))) :
    LiftSsaExt.step runtime lifted t =
      (enterCall (t.charge runtime 1).2 ⟨m, pc⟩ values (.keepMany dsts)).prepend (t.charge runtime 1).1 := by
  have run := linked.execute t rfl rfl
  rw [LiftSsaExt.step_of_fetch runtime lifted t fetched]
  cases linked <;> exact run

theorem LinkedCall.step_tail (linked : LinkedCall runtime lifted t m f pc values .tail call)
    (fetched : lifted.fetch t.frame.point = some (.reference (.control call))) :
    LiftSsaExt.step runtime lifted t =
      (enterCall (t.charge runtime 1).2 ⟨m, pc⟩ values .tail).prepend (t.charge runtime 1).1 := by
  have run := linked.execute t rfl rfl
  rw [LiftSsaExt.step_of_fetch runtime lifted t fetched]
  cases linked with
  | same _ _ => exact run
  | @other ops reads notApply resolved =>
    change lifted.finishTailCall t (lifted.tailBuiltinReturns runtime t (.callImport m f ops .tail))
      (FullSsa.execTerm runtime lifted.tables t (.callImport m f ops .tail)) = _
    have none : lifted.tailBuiltinReturns runtime t (.callImport m f ops .tail) = false := by
      simp [LiftSsaExt.Program.tailBuiltinReturns, reads, LiftSsaExt.builtinReturns, notApply,
        LiftSsaExt.resolvedReturns, resolved]
    rw [none, LiftSsaExt.Program.finishTailCall_false]
    exact run

section Private

open private installCallHandler finishCaughtCall execCaughtCall from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

theorem LinkedCall.step_caught {dsts : List Nat} {edge : LiftSsaExt.ExceptionTarget}
    (linked : LinkedCall runtime lifted t m f pc values (.keepMany dsts) call)
    (fetched : lifted.fetch t.frame.point = some (.caughtCall call edge)) (clear : t.frame.handlers = []) :
    LiftSsaExt.step runtime lifted t = .next ((t.charge runtime 1).1 ++ [])
      ⟨⟨⟨m, pc⟩, fun i => values[i]?, [], none⟩,
        LiftSsaExt.protectedContinuation t edge 0 (some dsts) :: t.stack, (t.charge runtime 1).2.process⟩ := by
  rw [LiftSsaExt.step_of_fetch runtime lifted t fetched]
  simp only [LiftSsaExt.exec, execCaughtCall, clear, List.isEmpty_nil, Bool.not_true]
  rw [linked.execute (installCallHandler t edge) rfl rfl]
  rfl

end Private

section Entered

open private charge_events from BeamcProofs.Sim.BeamToSsa.LiftMixed

/-- The source's step at a call of an exported function. -/
theorem source_enters {folded : LiftGuard.SourceProgram}
    (fetched : folded.fetch s.frame.point = some (.reference (.callExt m f args mode)))
    (read : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (notApply : runtime.isApply m f values.length = false)
    (resolved : folded.tables.exports m f values.length = .function spc) :
    LiftGuard.sourceStep runtime folded s =
      ((enterCall (s.charge runtime 1).2 ⟨m, spc⟩ values mode).prepend []).prepend (s.charge runtime 1).1 := by
  rw [call_ext_step runtime fetched read, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolved]

/-- Both sides stand at the entries of the called function. -/
theorem entered_simulated {left right : Trace} {stackS stackT : List Continuation} {procS procT : Process World}
    (beam : LiftGuard.sourceStep runtime folded s =
      .next ((s.charge runtime 1).1 ++ left) ⟨⟨⟨m, spc⟩, fun i => values[i]?, [], none⟩, stackS, procS⟩)
    (ssa : LiftSsaExt.step runtime lifted t =
      .next ((t.charge runtime 1).1 ++ right) ⟨⟨⟨m, pc⟩, fun i => values[i]?, [], none⟩, stackT, procT⟩)
    (observed : eraseInternalEvents left = eraseInternalEvents right)
    (callee : CalleeEntry core lifted ⟨⟨m, spc⟩, fun i => values[i]?, [], none⟩
      ⟨⟨m, pc⟩, fun i => values[i]?, [], none⟩)
    (stacked : List.Forall₂ (SavedFramesAgree core lifted) stackS stackT)
    (processes : { procS with reds := 0 } = { procT with reds := 0 }) : Simulated runtime core folded lifted s t := by
  refine ⟨fun trace s' step => ?_, fun noNext => (noNext _ _ beam).elim⟩
  obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic beam step
  exact arrived_behind (.refl runtime lifted t) beam ssa
    (by simp only [eraseInternalEvents_append, charge_events, observed]) (.inr ⟨callee, stacked, processes⟩)

/-- **A kept direct call** of an exported function, with or without a handler. -/
theorem linked_kept_site (row : KeptCall core lifted s t dst call)
    (fetched : folded.fetch s.frame.point = some (.reference (.callExt m f args (.keep 0))))
    (read : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (notApply : runtime.isApply m f values.length = false)
    (resolved : folded.tables.exports m f values.length = .function spc)
    (linked : LinkedCall runtime lifted t m f pc values (.keepMany [dst]) call)
    (callee : CalleeEntry core lifted ⟨⟨m, spc⟩, fun i => values[i]?, [], none⟩
      ⟨⟨m, pc⟩, fun i => values[i]?, [], none⟩)
    (targetClear : t.frame.handlers = []) (agreement : StatesAgree core lifted s t) :
    Simulated runtime core folded lifted s t := by
  have beam : LiftGuard.sourceStep runtime folded s = .next ((s.charge runtime 1).1 ++ ([] ++ []))
      ⟨⟨⟨m, spc⟩, fun i => values[i]?, [], none⟩, ⟨s.advance.frame, 0, none, none⟩ :: s.stack,
        (s.charge runtime 1).2.process⟩ := by
    rw [source_enters fetched read notApply resolved]
    rfl
  cases row with
  | plain sourceClear fetchedT modes =>
    cases modes with
    | keep saved resume =>
      have ssa : LiftSsaExt.step runtime lifted t = .next ((t.charge runtime 1).1 ++ [])
          ⟨⟨⟨m, pc⟩, fun i => values[i]?, [], none⟩, ⟨t.advance.frame, 0, some [dst], none⟩ :: t.stack,
            (t.charge runtime 1).2.process⟩ := by
        rw [linked.step_kept fetchedT]
        rfl
      refine entered_simulated beam ssa rfl callee (.cons ⟨dst, rfl, rfl, rfl, fun value => ?_,
        .clear sourceClear, .unprotected sourceClear targetClear rfl rfl⟩ agreement.saved) agreement.process
      rw [LiftSsaExt.Program.returnCaller_clear lifted _ targetClear]
      exact resume value
  | caught handler outer target active fetchedT kind saved resume =>
    refine entered_simulated beam (linked.step_caught fetchedT targetClear) rfl callee (.cons ⟨dst, rfl, rfl, rfl,
      fun value => ?_, kind.saved active rfl, .guarded handler target.handler outer active rfl kind.1 rfl rfl⟩
      agreement.saved) agreement.process
    rw [LiftSsaExt.returnCaller_protected lifted t _ _ fetchedT targetClear]
    exact resume value

/-- **A direct tail call** of an exported function, with or without a handler: it only enters the function. -/
theorem linked_tail_site (fetchedT : lifted.fetch t.frame.point = some (.reference (.control call)))
    (fetched : folded.fetch s.frame.point = some (.reference (.callExt m f args .tail)))
    (read : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (notApply : runtime.isApply m f values.length = false)
    (resolved : folded.tables.exports m f values.length = .function spc)
    (linked : LinkedCall runtime lifted t m f pc values .tail call)
    (callee : CalleeEntry core lifted ⟨⟨m, spc⟩, fun i => values[i]?, [], none⟩
      ⟨⟨m, pc⟩, fun i => values[i]?, [], none⟩)
    (agreement : StatesAgree core lifted s t) : Simulated runtime core folded lifted s t := by
  have beam : LiftGuard.sourceStep runtime folded s = .next ((s.charge runtime 1).1 ++ ([] ++ []))
      ⟨⟨⟨m, spc⟩, fun i => values[i]?, [], none⟩, s.stack, (s.charge runtime 1).2.process⟩ := by
    rw [source_enters fetched read notApply resolved]
    rfl
  have ssa : LiftSsaExt.step runtime lifted t = .next ((t.charge runtime 1).1 ++ [])
      ⟨⟨⟨m, pc⟩, fun i => values[i]?, [], none⟩, t.stack, (t.charge runtime 1).2.process⟩ := by
    rw [linked.step_tail fetchedT]
    rfl
  exact entered_simulated beam ssa rfl callee agreement.saved agreement.process

end Entered

end Sites

end BeamcProofs.Top.LiftExportCalls
