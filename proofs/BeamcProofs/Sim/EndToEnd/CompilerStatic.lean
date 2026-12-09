import BeamcProofs.Sim.EndToEnd.CompilerSource
import BeamcProofs.Opt.Extracted.OptimizerRejection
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

/-- Check the optimizer result at the exact linked lift. For reference input,
`VerifiedOptimizerRun.of_optimize_program_plain_static` supplies the verified run.
Rejection covers either representable arm of the production linker. -/
inductive CheckedCompilerOptimization {World : Type} (runtime : Runtime World)
    (p : ssa.SsaProgram) (plan : witness.ProgramWitness) (q : ssa.SsaProgram)
    (external : Exports) (lifted : LiftSsaExt.Program) (target : FullSsa.Program)
    (start finish : State World) : Prop where
  | verified {input : FullSsa.Program}
      (before : CoreToFullSsa.program p external = some input)
      (run : VerifiedOptimizerRun runtime p plan q input target start finish)
  | rejected {stats : opt.OptStats} {optimized : LiftSsaExt.Program}
      (run : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
      (checked : ∀ execution : OptimizerPrefix.Execution p plan q stats, OptimizerPrefix.Rejected execution)
      (representable : LiftVertical.Representable lifted)
      (after : LiftSsaExt.program q external = some optimized)
      (projected : LiftVertical.project optimized = target)
      (entry : start = finish)

/-- Recover the plain production invocation and its refinement without
importing the proofs that constructed the verified optimizer certificate. -/
theorem CheckedCompilerOptimization.refines {World : Type} {runtime : Runtime World}
    {p : ssa.SsaProgram} {plan : witness.ProgramWitness} {q : ssa.SsaProgram}
    {external : Exports} {lifted : LiftSsaExt.Program} {target : FullSsa.Program}
    {start finish : State World} (linked : LiftSsaExt.program p external = some lifted)
    (optimization : CheckedCompilerOptimization runtime p plan q external lifted target start finish) :
    opt.optimize_program p plan = ok (.Ok q) ∧ LiftVertical.Representable lifted ∧
      ForwardRewrite.Refines runtime (LiftVertical.project lifted) target start finish := by
  cases optimization with
  | verified before run =>
    obtain ⟨representable, projection⟩ := LiftVertical.linked_project_eq linked before
    refine ⟨?_, representable, projection.symm ▸ run.refines⟩
    cases run.run with
    | plain ran => exact ran
    | withStats ran =>
      rw [opt.optimize_program, ran, bind_ok]
      rfl
  | rejected run checked representable after projected entry =>
    have plain : opt.optimize_program p plan = ok (.Ok q) := by
      rw [opt.optimize_program, run, bind_ok]
      rfl
    have same := OptimizerPrefix.output_of_rejection run checked
    subst q
    have sameLink := Option.some.inj (linked.symm.trans after)
    cases sameLink
    subst target
    subst finish
    exact ⟨plain, representable, Pipeline.refines_refl runtime _ _⟩

/-- The plan used by the extracted lifter determines the canonical BEAM
source. Its linked output feeds the plain optimizer, whose exact result
supplies the selected Mach execution and its native ISA refinement. -/
theorem compiler_static_refines {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    {beam : BeamcCore.Lift.beam.BeamProgram} {liftPlan : LiftPlan}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (prepared : lift_prepare beam = ok (.Ok liftPlan))
    (compiled : lift_program beam = ok (.Ok p))
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    (projected : LiftSourceNames.projectModules link liftPlan literals = some (raw, names))
    {lifted : LiftSsaExt.Program} {external : Exports} {target : FullSsa.Program}
    (liftedCode : LiftSsaExt.program p external = some lifted)
    {sourceStart start finish : State World}
    (optimization : CheckedCompilerOptimization runtime p plan q external lifted target start finish)
    (agreement : LiftMixed.StatesAgree p lifted sourceStart start)
    (coverage : LiftReverse.Coverage p runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      lifted sourceStart (some start))
    (selected : TraceSelection isa abi runtime reds costs (SsaToMach.FullTrace.step runtime target layout))
    {native : EventState isa.St World} (initial : selected.represents finish native) :
    lift_program_functions beam liftPlan.ctx liftPlan.literals = ok (.Ok p.functions, p.literals) ∧
    opt.optimize_program p plan = ok (.Ok q) ∧
    SelectedCanonicalRefinement selected native (LiftSourceNames.canonicalModules names raw) sourceStart := by
  obtain ⟨actual, actualPrepared, _, rows, _⟩ := LiftProgram.lift_program_tables compiled
  have samePlan := core.result.Result.Ok.inj (ok_injective (prepared.symm.trans actualPrepared))
  subst actual
  obtain ⟨ran, representable, refined⟩ := optimization.refines liftedCode
  have selectedLift := selected_lift_refines liftedCode representable refined selected initial
  exact ⟨rows, ran, selectedLift.canonical representable projected agreement coverage⟩

/-- Specialize the compiler theorem to selected x86-64 machine code. -/
abbrev compiler_static_x86_refines {World : Type} {code : List U8}
    {abi : EventABI X86St World} {runtime : Runtime World} :=
  @compiler_static_refines World (x86LTS code) abi runtime (x86RedsBackend code)

/-- Specialize the compiler theorem to selected AArch64 machine code. -/
abbrev compiler_static_a64_refines {World : Type} {code : List U8}
    {abi : EventABI A64St World} {runtime : Runtime World} :=
  @compiler_static_refines World (a64LTS code) abi runtime (a64RedsBackend code)

end BeamcProofs.Sim.EndToEnd
