import BeamcProofs.Sim.BeamToSsa.LiftCaughtIndirect
import BeamcProofs.Sim.EndToEnd.CompilerSource

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Spec FullMachine
open Spec.Mach (LTS)
open BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

/-- A protected call's exception path through CATCH fixes the selected
native final result and produces the corresponding canonical source run. -/
theorem SelectedLiftRefinement.canonicalExtended_catch_jump {World : Type} {isa : LTS}
    {abi : EventABI isa.St World} {runtime : Runtime World} {reds : RedsBackend isa.St}
    {costs machStep} {selected : TraceSelection isa abi runtime reds costs machStep}
    {native : EventState isa.St World} {p : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf p] {external : Exports}
    {lifted : LiftSsaExt.Program} {start sourceStart pending next : State World}
    (verified : SelectedLiftRefinement selected native p external lifted start)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree p lifted sourceStart start)
    (coverage : LiftReverse.Coverage p runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      lifted sourceStart (some start))
    {prefixTrace jumpTrace liftEvents nativeEvents : Trace} {writes : List Nat} {regs : RegFile}
    {handler : Handler} {exc : Exception} {edge : FullSsa.Edge} {liftFuel : Nat} {expected actual : Final}
    (reached : Steps (LiftSsaExt.step runtime lifted) start prefixTrace pending)
    (atLanding : lifted.fetch pending.frame.point = some (.landing .catchHandler writes))
    (saved : pending.frame.caught = some (handler, exc)) (kind : handler.kind = .catchHandler)
    (written : FullSsa.bindResults pending.frame.regs writes (LiftSsaExt.landingValues runtime .catchHandler exc) =
      some regs)
    (atJump : lifted.fetch pending.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (jumped : FullSsa.execEdge runtime
      { pending.advance with frame := { pending.advance.frame with regs, caught := none } } edge =
      .next jumpTrace next)
    (ran : TracedStep.run (LiftSsaExt.step runtime lifted) liftFuel next = (liftEvents, some (.inl expected)))
    (completed : SelectedTermination selected.group selected.stops native nativeEvents actual) :
    actual = expected ∧
      ∃ fuel events, TracedStep.run (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
        fuel sourceStart = (events, some (.inl expected)) ∧
        eraseInternalEvents events = eraseInternalEvents (prefixTrace ++ jumpTrace ++ liftEvents) := by
  obtain ⟨_, run⟩ := LiftSsaExt.caught_catch_jump_terminal runtime lifted reached atLanding saved kind written
    atJump jumped ran
  exact verified.canonicalExtended_terminal projected agreement coverage run completed

end BeamcProofs.Sim.EndToEnd
