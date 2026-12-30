import BeamcProofs.Sim.BeamToSsa.LiftTryUnwind
import BeamcProofs.Sim.EndToEnd.CompilerSource

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Spec FullMachine
open Spec.Mach (LTS)
open BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

/-- A protected unwind followed by the linked TRY trampoline and handler
return fixes the selected native result and the canonical source trace. -/
theorem SelectedLiftRefinement.canonicalExtended_try_jump {World : Type} {isa : LTS}
    {abi : EventABI isa.St World} {runtime : Runtime World} {reds : RedsBackend isa.St}
    {costs machStep} {selected : TraceSelection isa abi runtime reds costs machStep}
    {native : EventState isa.St World} {p : BeamcCore.Opt.ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf p] {external : Exports}
    {lifted : LiftSsaExt.Program} {start sourceStart landed : State World}
    (verified : SelectedLiftRefinement selected native p external lifted start)
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree p lifted sourceStart start)
    (coverage : LiftReverse.Coverage p runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      lifted sourceStart (some start))
    {prefixTrace jumpTrace nativeEvents : Trace} {writes : List Nat} {regs : RegFile}
    {edge : LiftSsaExt.ExceptionTarget} {exc : Exception} {process : Process World}
    {resume : FullSsa.Edge} {bindings : List (Nat × FullVal)} {result : FullSsa.Operand} {value : FullVal}
    {actual : Final} (kind : edge.kind = .tryHandler) (top : start.stack = [])
    (completed : SelectedTermination selected.group selected.stops native nativeEvents actual) :
    let pending : State World := ⟨LiftSsaExt.handlerLanding start.frame edge.handler [] exc, start.stack, process⟩
    Steps (LiftSsaExt.step runtime lifted) start prefixTrace pending →
    lifted.fetch pending.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) resume resume))) →
    resume.arguments.mapM (fun (slot, operand) => (operand.read pending.frame.regs).map (slot, ·)) = some bindings →
    FullSsa.execEdge runtime pending resume = .next jumpTrace landed →
    lifted.fetch landed.frame.point = some (.landing .tryHandler writes) →
    FullSsa.bindResults landed.frame.regs writes (LiftSsaExt.landingValues runtime .tryHandler exc) = some regs →
    lifted.fetch landed.advance.frame.point = some (.reference (.control (.retMany [result]))) →
    result.read regs = some value →
    actual = .returned value ∧
      ∃ fuel events, TracedStep.run (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
        fuel sourceStart = (events, some (.inl (.returned value))) ∧
        eraseInternalEvents events = eraseInternalEvents (prefixTrace ++ jumpTrace ++ [.evReturn value]) := by
  intro pending reached atJump readEdge jumped atLanding written atReturn read
  obtain ⟨_, run⟩ := LiftSsaExt.caught_try_jump_terminal runtime lifted reached rfl kind atJump readEdge
    jumped atLanding written atReturn read top
  exact verified.canonicalExtended_terminal projected agreement coverage run completed

end BeamcProofs.Sim.EndToEnd
