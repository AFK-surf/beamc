import BeamcProofs.Opt.Extracted.OptimizerTerminal
import BeamcProofs.Sim.BeamToSsa.LiftCaughtCall
import BeamcProofs.Sim.EndToEnd.LiftOptimizerCore

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Spec FullMachine
open Spec.Mach (LTS)
open BeamToSsa
open BeamcProofs.Opt.FullPassSound

private theorem source_step_terminal (runtime : Runtime World) (p : LiftGuard.SourceProgram)
    (s : State World) : MarksFinal (LiftGuard.sourceStep runtime p s) := by
  cases p with
  | reference p => exact beam_step_terminal _ _ _
  | extended tables code =>
    simp only [LiftGuard.sourceStep]
    generalize (code s.currentModule)[s.frame.point.pc]? = fetched
    cases fetched with
    | none => trivial
    | some instr =>
      cases instr with
      | reference op => exact beam_exec_terminal _ _ _ _
      | tailClosure fn args => exact beam_exec_terminal _ _ _ _
      | missingClosure => trivial
      | guard guard =>
        simp only [LiftGuard.SourceGuard.step]
        split
        · trivial
        · split
          · split
            · rfl
            · exact jump_terminal _ _ _
          · trivial
      | data data =>
        simp only [LiftGuard.SourceData.step]
        split
        · rfl
        · trivial
      | select select =>
        simp only [LiftGuard.SourceSelect.step]
        split
        · exact jump_terminal _ _ _
        · trivial
      | raise raise =>
        simp only [LiftGuard.SourceRaise.step]
        split
        · exact raise_terminal _ _
        · trivial
      | trim trim =>
        simp only [LiftGuard.SourceTrim.step]
        rfl

private theorem SelectedTermination.toTrace {S : Type} {group : S → Trace → S → Prop}
    {stops : S → Trace → Final → Prop} {start : S} {trace : Trace} {final : Final}
    (run : SelectedTermination group stops start trace final) : SelectedTrace group stops start trace := by
  induction run with
  | finish ran => exact .final ran
  | step group _ ih => exact .step group ih

/-- Native observations refine the same canonical BEAM program in their
finite prefixes and their exact return or exit. -/
structure SelectedCanonicalRefinement {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs machStep}
    (selected : TraceSelection isa abi runtime reds costs machStep)
    (native : EventState isa.St World) (source : LiftGuard.SourceProgram) (start : State World) : Prop where
  finite : ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
    (fun trace => ∃ fuel, (TracedStep.run (LiftGuard.sourceStep runtime source) fuel start).1 = trace)
  terminal : ∀ {trace final}, SelectedTermination selected.group selected.stops native trace final →
    ∃ fuel events, TracedStep.run (LiftGuard.sourceStep runtime source) fuel start =
      (events, some (.inl final)) ∧ eraseInternalEvents events = eraseInternalEvents trace

/-- Recover the canonical final result directly from the linked lift trace,
including executions through caught calls, primitives, and landings. -/
theorem SelectedLiftRefinement.canonicalExtended {World : Type} {isa : LTS}
    {abi : EventABI isa.St World} {runtime : Runtime World} {reds : RedsBackend isa.St} {costs machStep}
    {selected : TraceSelection isa abi runtime reds costs machStep} {native : EventState isa.St World}
    {p : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf p] {external : Exports}
    {lifted : LiftSsaExt.Program} {start sourceStart : State World}
    (verified : SelectedLiftRefinement selected native p external lifted start)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree p lifted sourceStart start)
    (coverage : LiftReverse.Coverage p runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      lifted sourceStart (some start)) :
    SelectedCanonicalRefinement selected native (LiftSourceNames.canonicalModules names raw) sourceStart := by
  have finite := verified.source_trace projected agreement coverage
  refine ⟨finite, ?_⟩
  intro trace final completed
  obtain ⟨events, ⟨fuel, before⟩, agrees⟩ :=
    finite (eraseInternalEvents trace) ⟨trace, completed.toTrace, rfl⟩
  obtain ⟨liftFuel, liftTrace, liftRun, liftAgrees⟩ := verified.terminal completed
  exact ⟨fuel, events,
    match_terminal (source_step_terminal runtime _) (LiftSsaExt.step_terminal runtime _)
      before liftRun (agrees.trans liftAgrees.symm), agrees⟩

theorem SelectedLiftRefinement.canonical {World : Type} {isa : LTS}
    {abi : EventABI isa.St World} {runtime : Runtime World} {reds : RedsBackend isa.St} {costs machStep}
    {selected : TraceSelection isa abi runtime reds costs machStep} {native : EventState isa.St World}
    {p : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf p] {external : Exports}
    {lifted : LiftSsaExt.Program} {start sourceStart : State World}
    (verified : SelectedLiftRefinement selected native p external lifted start)
    (_representable : LiftVertical.Representable lifted)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree p lifted sourceStart start)
    (coverage : LiftReverse.Coverage p runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      lifted sourceStart (some start)) :
    SelectedCanonicalRefinement selected native (LiftSourceNames.canonicalModules names raw) sourceStart :=
  verified.canonicalExtended projected agreement coverage

private theorem terminal_run_unique {S : Type} (step : S → TracedStep S)
    (leftFuel rightFuel : Nat) (start : S) {leftTrace rightTrace : Trace} {left right : Final}
    (first : TracedStep.run step leftFuel start = (leftTrace, some (.inl left)))
    (second : TracedStep.run step rightFuel start = (rightTrace, some (.inl right))) :
    leftTrace = rightTrace ∧ left = right := by
  induction leftFuel generalizing rightFuel start leftTrace rightTrace left right with
  | zero => simp [TracedStep.run] at first
  | succ leftFuel ih =>
    cases rightFuel with
    | zero => simp [TracedStep.run] at second
    | succ rightFuel =>
      cases transition : step start with
      | stuck => simp [TracedStep.run, transition] at first
      | blocked => simp [TracedStep.run, transition] at first
      | done events final =>
        simp only [TracedStep.run, transition] at first second
        cases first
        cases second
        exact ⟨rfl, rfl⟩
      | next events next =>
        cases firstTail : TracedStep.run step leftFuel next with
        | mk leftRest leftOutcome =>
          cases secondTail : TracedStep.run step rightFuel next with
          | mk rightRest rightOutcome =>
            simp only [TracedStep.run, transition, firstTail, secondTail] at first second
            cases first
            cases second
            obtain ⟨rest, final⟩ := ih rightFuel next firstTail secondTail
            exact ⟨congrArg (events ++ ·) rest, final⟩

/-- A terminating run of the linked program, such as a protected call
followed by its landing, fixes the result of every selected native
termination and supplies a matching run of the canonical source. -/
theorem SelectedLiftRefinement.canonicalExtended_terminal {World : Type} {isa : LTS}
    {abi : EventABI isa.St World} {runtime : Runtime World} {reds : RedsBackend isa.St}
    {costs machStep} {selected : TraceSelection isa abi runtime reds costs machStep}
    {native : EventState isa.St World} {p : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf p] {external : Exports}
    {lifted : LiftSsaExt.Program} {start sourceStart : State World}
    (verified : SelectedLiftRefinement selected native p external lifted start)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree p lifted sourceStart start)
    (coverage : LiftReverse.Coverage p runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      lifted sourceStart (some start))
    {liftFuel : Nat} {liftEvents nativeEvents : Trace} {expected actual : Final}
    (ran : TracedStep.run (LiftSsaExt.step runtime lifted) liftFuel start =
      (liftEvents, some (.inl expected)))
    (completed : SelectedTermination selected.group selected.stops native nativeEvents actual) :
    actual = expected ∧
      ∃ fuel events, TracedStep.run (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
        fuel sourceStart = (events, some (.inl expected)) ∧
        eraseInternalEvents events = eraseInternalEvents liftEvents := by
  obtain ⟨otherFuel, otherTrace, otherRun, visible⟩ := verified.terminal completed
  obtain ⟨rfl, rfl⟩ := terminal_run_unique _ _ _ _ otherRun ran
  refine ⟨rfl, ?_⟩
  obtain ⟨fuel, events, sourceRun, agrees⟩ := (verified.canonicalExtended projected agreement coverage).terminal completed
  exact ⟨fuel, events, sourceRun, agrees.trans visible.symm⟩

end BeamcProofs.Sim.EndToEnd
