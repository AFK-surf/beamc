import BeamcProofs.Sim.BeamToSsa.LiftProtectedCallFaults
import BeamcProofs.Sim.EndToEnd.LiftCaughtIndirectCanonical

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Spec FullMachine
open Spec.Mach (LTS)
open BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

/-- A call-site fault or an unwind through saved frames has the same CATCH
consumer once it has restored the protected caller's frame and stack. -/
theorem SelectedLiftRefinement.canonicalExtended_protected_fault {World : Type} {isa : LTS}
    {abi : EventABI isa.St World} {runtime : Runtime World} {reds : RedsBackend isa.St}
    {costs machStep} {selected : TraceSelection isa abi runtime reds costs machStep}
    {native : EventState isa.St World} {p : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf p] {external : Exports}
    {lifted : LiftSsaExt.Program} {start sourceStart next : State World}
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
    {edge : LiftSsaExt.ExceptionTarget} {exc : Exception} {process : Process World}
    {resume : FullSsa.Edge} {liftFuel : Nat} {expected actual : Final}
    (kind : edge.kind = .catchHandler)
    (completed : SelectedTermination selected.group selected.stops native nativeEvents actual) :
    let pending : State World := ⟨LiftSsaExt.handlerLanding start.frame edge.handler [] exc, start.stack, process⟩
    Steps (LiftSsaExt.step runtime lifted) start prefixTrace pending →
    lifted.fetch pending.frame.point = some (.landing .catchHandler writes) →
    FullSsa.bindResults pending.frame.regs writes (LiftSsaExt.landingValues runtime .catchHandler exc) = some regs →
    lifted.fetch pending.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) resume resume))) →
    FullSsa.execEdge runtime { pending.advance with frame := { pending.advance.frame with regs, caught := none } }
      resume = .next jumpTrace next →
    TracedStep.run (LiftSsaExt.step runtime lifted) liftFuel next = (liftEvents, some (.inl expected)) →
    actual = expected ∧
      ∃ fuel events, TracedStep.run (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
        fuel sourceStart = (events, some (.inl expected)) ∧
        eraseInternalEvents events = eraseInternalEvents (prefixTrace ++ jumpTrace ++ liftEvents) := by
  intro pending reached atLanding written atJump jumped ran
  exact verified.canonicalExtended_catch_jump projected agreement coverage reached atLanding rfl kind written
    atJump jumped ran completed

end BeamcProofs.Sim.EndToEnd
