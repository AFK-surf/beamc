import BeamcProofs.Sim.EndToEnd.CompilerSource
import BeamcProofs.Sim.EndToEnd.OptimizerStatic
import BeamcProofs.Sim.MachToIsa.A64Reds
import BeamcProofs.Sim.MachToIsa.X86Reds

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Lift.ssa.program (LiftPlan lift_prepare lift_program lift_program_functions)
open Spec FullMachine
open Spec.Mach (LTS)
open BeamToSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (ExportedCall ProgramPassContract)

/-- The plan used by the extracted lifter determines the canonical BEAM
source. Its linked output feeds the plain optimizer, whose exact result
supplies the selected Mach execution and its native ISA refinement. -/
theorem compiler_static_refines {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    {contract : ProgramPassContract} (valid : contract runtime)
    {beam : BeamcCore.Lift.beam.BeamProgram} {liftPlan : LiftPlan}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (prepared : lift_prepare beam = ok (.Ok liftPlan))
    (compiled : lift_program beam = ok (.Ok p))
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    (projected : LiftSourceNames.projectModules link liftPlan literals = some (raw, names))
    {lifted : LiftSsaExt.Program} {external : Exports} {input target : FullSsa.Program}
    (liftedCode : LiftSsaExt.program p external = some lifted)
    (ran : opt.optimize_program p plan = ok (.Ok q))
    (before : CoreToFullSsa.program p external = some input)
    (after : CoreToFullSsa.program q external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : ∀ {stats : opt.OptStats},
      opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
      ∀ execution : OptimizerPrefix.Execution p plan q stats,
        Nonempty (OptimizerPrefix.StaticInput execution external))
    (linked : input.RuntimeLinked runtime)
    {call : ExportedCall} {sourcePoint targetPoint : Point} {process : Process World} {sourceStart : State World}
    (callValid : call.ValidFor input) (sourceEntry : call.entry input = some sourcePoint)
    (targetEntry : call.entry target = some targetPoint)
    (agreement : LiftMixed.StatesAgree p lifted sourceStart (State.initial sourcePoint process call.args))
    (coverage : LiftReverse.Coverage p runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      lifted sourceStart (some (State.initial sourcePoint process call.args)))
    (selected : TraceSelection isa abi runtime reds costs (SsaToMach.FullTrace.step runtime target layout))
    {native : EventState isa.St World} (initial : selected.represents (State.initial targetPoint process call.args) native) :
    lift_program_functions beam liftPlan.ctx liftPlan.literals = ok (.Ok p.functions, p.literals) ∧
    SelectedCanonicalRefinement selected native (LiftSourceNames.canonicalModules names raw) sourceStart := by
  obtain ⟨actual, actualPrepared, _, rows, _⟩ := LiftProgram.lift_program_tables compiled
  have samePlan := core.result.Result.Ok.inj (ok_injective (prepared.symm.trans actualPrepared))
  subst actual
  obtain ⟨representable, projection⟩ := LiftVertical.linked_project_eq liftedCode before
  have verified : VerifiedOptimizerRun runtime p plan q input target
      (State.initial sourcePoint process call.args) (State.initial targetPoint process call.args) :=
    .of_optimize_program_plain_static valid ran before after outside checked
      (Pipeline.refines_refl runtime input _) linked callValid sourceEntry targetEntry
  have selectedLift := selected_lift_refines liftedCode representable
    (projection.symm ▸ verified.refines) selected initial
  exact ⟨rows, selectedLift.canonical representable projected agreement coverage⟩

/-- Specialize the compiler theorem to selected x86-64 machine code. -/
abbrev compiler_static_x86_refines {World : Type} {code : List U8}
    {abi : EventABI X86St World} {runtime : Runtime World} :=
  @compiler_static_refines World (x86LTS code) abi runtime (x86RedsBackend code)

/-- Specialize the compiler theorem to selected AArch64 machine code. -/
abbrev compiler_static_a64_refines {World : Type} {code : List U8}
    {abi : EventABI A64St World} {runtime : Runtime World} :=
  @compiler_static_refines World (a64LTS code) abi runtime (a64RedsBackend code)

end BeamcProofs.Sim.EndToEnd
