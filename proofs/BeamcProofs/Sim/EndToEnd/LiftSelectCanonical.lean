import BeamcProofs.Sim.BeamToSsa.LiftLinkedSelect
import BeamcProofs.Sim.EndToEnd.CompilerSource

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Spec FullMachine
open Spec.Mach (LTS)
open BeamToSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

/-- Either a hit or the default edge of the linked production switch can
supply the final result for the canonical source and selected native run. -/
theorem SelectedLiftRefinement.canonicalExtended_select {World : Type} {isa : LTS}
    {abi : EventABI isa.St World} {runtime : Runtime World} {reds : RedsBackend isa.St}
    {costs machStep} {selected : TraceSelection isa abi runtime reds costs machStep}
    {native : EventState isa.St World} {p : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf p] {external : Exports}
    {lifted : LiftSsaExt.Program} {start next sourceStart : State World}
    (verified : SelectedLiftRefinement selected native p external lifted start)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree p lifted sourceStart start)
    (coverage : LiftReverse.Coverage p runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      lifted sourceStart (some start))
    {kind : BeamcCore.Opt.ssa.SwitchKind} {selector : FullSsa.Operand}
    {arms : List (FullVal × FullSsa.Edge)} {fallback : FullSsa.Edge} {value : FullVal}
    {branchEvents liftEvents nativeEvents : Trace} {liftFuel : Nat} {expected actual : Final}
    (fetched : lifted.fetch start.frame.point = some (.select kind selector arms fallback))
    (read : selector.read start.frame.regs = some value)
    (taken : FullSsa.execEdge runtime start (LiftSsaExt.selectDestination kind value arms fallback) =
      .next branchEvents next)
    (ran : TracedStep.run (LiftSsaExt.step runtime lifted) liftFuel next =
      (liftEvents, some (.inl expected)))
    (completed : SelectedTermination selected.group selected.stops native nativeEvents actual) :
    actual = expected ∧
      ∃ fuel events, TracedStep.run (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
        fuel sourceStart = (events, some (.inl expected)) ∧
        eraseInternalEvents events = eraseInternalEvents (branchEvents ++ liftEvents) :=
  verified.canonicalExtended_terminal projected agreement coverage
    (LiftSsaExt.select_terminal_run runtime lifted fetched read taken ran) completed

end BeamcProofs.Sim.EndToEnd
