import BeamcProofs.Sim.BeamToSsa.LiftReverse
import BeamcProofs.Sim.EndToEnd.Optimizer

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Opt

/-- The program bridge preserves the complete bounded execution, including a
suspended state and its mailbox as well as an ordinary return. -/
theorem run_project {World : Type} {lifted : LiftSsaExt.Program}
    (coverage : Representable lifted) (runtime : Runtime World)
    (fuel : Nat) (start : State World) :
    TracedStep.run (LiftSsaExt.step runtime lifted) fuel start =
      TracedStep.run (FullSsa.step runtime (project lifted)) fuel start := by
  rw [funext (step_project coverage runtime)]

/-- Successful standard projection fixes the identity of the extended link
and its projection, including the export table and instruction addresses. -/
theorem linked_project_eq {p : ssa.SsaProgram} {external : Exports}
    {lifted : LiftSsaExt.Program} {standard : FullSsa.Program}
    (linked : LiftSsaExt.program p external = some lifted)
    (accepted : CoreToFullSsa.program p external = some standard) :
    Representable lifted ∧ project lifted = standard := by
  have same := Option.some.inj (linked.symm.trans (LiftSsaExt.program_reference accepted))
  subst lifted
  exact ⟨reference_representable standard, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftVertical

namespace BeamcProofs.Sim.EndToEnd

open Spec FullMachine
open Spec.Mach (LTS)
open BeamToSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.Pipeline (DriverProjection ProductionDriverInputs refines_refl)
open BeamcProofs.Opt.FullPassSound (ObservableTraceRefines eraseRuntimeEvents)

/-- Both observations originate at the same successfully linked lift result. -/
structure SelectedLiftRefinement {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs machStep}
    (selected : TraceSelection isa abi runtime reds costs machStep)
    (native : EventState isa.St World) (p : ssa.SsaProgram) (external : Exports)
    (lifted : LiftSsaExt.Program) (start : State World) : Prop where
  linked : LiftSsaExt.program p external = some lifted
  finite : ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
    (LiftVertical.executionTraces runtime lifted start)
  terminal : ∀ {trace final}, SelectedTermination selected.group selected.stops native trace final →
    ∃ fuel events,
      TracedStep.run (LiftSsaExt.step runtime lifted) fuel start = (events, some (.inl final)) ∧
      eraseRuntimeEvents events = eraseRuntimeEvents trace

/-- Compose the linked lifter, a checked SSA rewrite, and the selected native
execution. Representable extended rows use the same bridge as reference rows. -/
theorem selected_lift_refines {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    {p : ssa.SsaProgram} {external : Exports} {lifted : LiftSsaExt.Program}
    {target : FullSsa.Program} {start optimizedStart : State World}
    (linked : LiftSsaExt.program p external = some lifted)
    (coverage : LiftVertical.Representable lifted)
    (optimized : ForwardRewrite.Refines runtime (LiftVertical.project lifted) target start optimizedStart)
    (selected : TraceSelection isa abi runtime reds costs
      (SsaToMach.FullTrace.step runtime target layout))
    {native} (initial : selected.represents optimizedStart native) :
    SelectedLiftRefinement selected native p external lifted start := by
  refine ⟨linked, ?_, ?_⟩
  · rw [LiftVertical.traces_project coverage runtime start]
    exact (ObservableTraceRefines.of_externalTraceRefines
      (selected_backend_trace selected initial)).trans optimized.1
  · intro trace final completed
    obtain ⟨fuel, events, ran, visible⟩ := selected.terminates completed initial
    rw [show SsaToMach.FullTrace.step runtime target layout = FullSsa.step runtime target
      from funext (SsaToMach.FullTrace.step_correct runtime target layout)] at ran
    obtain ⟨beforeFuel, beforeEvents, beforeRun, same⟩ := optimized.2 fuel events final ran
    exact ⟨beforeFuel, beforeEvents,
      (LiftVertical.run_project coverage runtime beforeFuel start).trans beforeRun,
      same.trans visible⟩

/-- Instantiate the bridge with either successful production optimizer entry
point. Successful linking at the optimizer's actual input supplies the
frontend projection and discharges representability. -/
theorem selected_production_optimizer_refines_lift
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    {ctx : DriverProjection World} (inputs : ProductionDriverInputs ctx runtime)
    {p plan q} (ran : OptimizerResult p plan q) {input target : FullSsa.Program}
    {lifted : LiftSsaExt.Program}
    (linked : LiftSsaExt.program p (ctx.external p) = some lifted)
    (before : CoreToFullSsa.program p (ctx.external p) = some input)
    (after : CoreToFullSsa.program q (ctx.external q) = some target)
    (selected : TraceSelection isa abi runtime reds costs
      (SsaToMach.FullTrace.step runtime target layout))
    {native} (initial : selected.represents (ctx.entry target) native) :
    SelectedLiftRefinement selected native p (ctx.external p) lifted (ctx.entry input) := by
  obtain ⟨coverage, aligned⟩ := LiftVertical.linked_project_eq linked before
  have checked : VerifiedOptimizerRun runtime p plan q input target (ctx.entry input) (ctx.entry target) :=
    .of_driver inputs ran before after (refines_refl runtime input (ctx.entry input))
  exact selected_lift_refines linked coverage (aligned.symm ▸ checked.refines) selected initial

/-- Reuse the production lifter's source-side coverage after optimization.
The source trace is taken from the canonical modules in the prepared plan. -/
theorem SelectedLiftRefinement.source_trace {World : Type}
    {isa : LTS} {abi : EventABI isa.St World} {runtime : Runtime World}
    {reds : RedsBackend isa.St} {costs machStep}
    {selected : TraceSelection isa abi runtime reds costs machStep}
    {native : EventState isa.St World} {p : ssa.SsaProgram} {external : Exports}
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
    ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
      (fun trace => ∃ fuel, (TracedStep.run
        (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw)) fuel sourceStart).1 = trace) := by
  obtain ⟨source, sourceEq, tail⟩ := LiftTrace.production_source_tail_refines
    (runtime := runtime) (initial := sourceStart) (selected := foldSites) projected
  have folded : source = LiftIndirect.foldClosureTails foldSites
      (LiftSourceNames.canonicalModules names raw) := by
    simpa [LiftTrace.productionSource, projected] using sourceEq.symm
  subst source
  exact verified.finite.trans ((LiftReverse.folded_refines_reachable agreement coverage).trans tail)

end BeamcProofs.Sim.EndToEnd
