import BeamcProofs.Sim.EndToEnd.CompilerSource
import BeamcProofs.Opt.Extracted.OptimizerRejection
import BeamcProofs.Opt.Extracted.OptimizerAdoption
import BeamcProofs.Opt.Extracted.ClosedRegionRewrite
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

/-- The chosen optimizer output is itself linked and representable at the
program supplied to native instruction selection. -/
def LinkedCompilerOutput (q : ssa.SsaProgram) (target : FullSsa.Program) : Prop :=
  ∃ (external : Exports) (optimized : LiftSsaExt.Program),
    LiftSsaExt.program (funIndex := none) q external = some optimized ∧
      LiftVertical.Representable optimized ∧ LiftVertical.project optimized = target

/-- Every finish state from this optimizer execution yields an adopted,
representable program with the checked projection. -/
def AdoptsLinkedOutput (p : ssa.SsaProgram) (plan : witness.ProgramWitness)
    (q : ssa.SsaProgram) (stats : opt.OptStats) (external : Exports) (target : FullSsa.Program) : Prop :=
  ∀ execution : OptimizerPrefix.Execution p plan q stats, ∀ {input},
    ScalarRounds.ReachedFinish execution.prepared input →
    ∃ adoption : OptimizerPrefix.FinishAdoption input plan,
      ∃ optimized, LiftSsaExt.program (funIndex := none) adoption.candidate.p external = some optimized ∧
        LiftVertical.Representable optimized ∧ LiftVertical.project optimized = target

/-- Check the optimizer result at the exact linked lift. For reference input,
`VerifiedOptimizerRun.of_optimize_program_plain_static` supplies the verified run.
Rejection covers either representable arm of the production linker. The
adoption cases check the linked rows used by the selected invocation,
with checked row rewrites and state relocation where the output requires them. -/
inductive CheckedCompilerOptimization {World : Type} (runtime : Runtime World)
    (p : ssa.SsaProgram) (plan : witness.ProgramWitness) (q : ssa.SsaProgram)
    (external : Exports) (lifted : LiftSsaExt.Program) (target : FullSsa.Program)
    (start finish : State World) : Prop where
  | verified {input : FullSsa.Program}
      (before : CoreToFullSsa.program (funIndex := none) p external = some input)
      (run : VerifiedOptimizerRun runtime p plan q input target start finish)
  | rejected {stats : opt.OptStats} {optimized : LiftSsaExt.Program}
      (run : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
      (checked : ∀ execution : OptimizerPrefix.Execution p plan q stats, OptimizerPrefix.Rejected execution)
      (representable : LiftVertical.Representable lifted)
      (after : LiftSsaExt.program (funIndex := none) q external = some optimized)
      (projected : LiftVertical.project optimized = target)
      (entry : start = finish)
  | adopted {stats : opt.OptStats}
      (run : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
      (checked : AdoptsLinkedOutput p plan q stats external target)
      (representable : LiftVertical.Representable lifted)
      (region : ClosedCodeRegion (LiftVertical.project lifted) target)
      (atoms : runtime.atomNames = (LiftVertical.project lifted).atomTable)
      (initial : region.Starts start)
      (entry : start = finish)
  | adoptedRelocated {stats : opt.OptStats}
      (run : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
      (checked : AdoptsLinkedOutput p plan q stats external target)
      (representable : LiftVertical.Representable lifted)
      (region : RelocatedCodeRegion (LiftVertical.project lifted) target)
      (atoms : runtime.atomNames = (LiftVertical.project lifted).atomTable)
      (initial : region.Starts start)
      (entry : region.layout.state start = finish)
  | adoptedRewritten {stats : opt.OptStats} {rewritten : FullSsa.Program}
      (run : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
      (checked : AdoptsLinkedOutput p plan q stats external target)
      (representable : LiftVertical.Representable lifted)
      (region : RelocatedCodeRegion rewritten target)
      (rewrite : ClosedRegionRewrite region.closed.inside (LiftVertical.project lifted) rewritten)
      (atoms : runtime.atomNames = rewritten.atomTable)
      (initial : region.Starts start)
      (entry : region.layout.state start = finish)

/-- Consume a verified optimizer run stated on the reference lowering. The
actual input link identifies that lowering with the compiler's lift projection. -/
theorem CheckedCompilerOptimization.of_verified_projection {World : Type} {runtime : Runtime World}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {external : Exports}
    {lifted : LiftSsaExt.Program} {source target : FullSsa.Program} {start finish : State World}
    (linked : LiftSsaExt.program (funIndex := none) p external = some lifted)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (run : VerifiedOptimizerRun runtime p plan q source target start finish) :
    CheckedCompilerOptimization runtime p plan q external lifted target start finish := by
  obtain ⟨_, projection⟩ := LiftVertical.linked_project_eq linked before
  exact .verified before (projection.symm ▸ run)

/-- Build the optimizer premise of `compiler_static_refines` at the initial
state selected by the same export in the adopted linked program. -/
theorem CheckedCompilerOptimization.adopted_relocated_export {World : Type} {runtime : Runtime World}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    {external : Exports} {lifted : LiftSsaExt.Program} {source target : FullSsa.Program}
    (run : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
    (checked : AdoptsLinkedOutput p plan q stats external target)
    (representable : LiftVertical.Representable lifted)
    (projection : LiftVertical.project lifted = source)
    (region : RelocatedCodeRegion source target)
    (reference : region.reference = source)
    (atoms : runtime.atomNames = source.atomTable)
    (call : Opt.FullPassSound.ExportedCall) (process : Process World) {entry : Point}
    (opened : call.entry source = some entry)
    (initial : region.Starts (State.initial entry process call.args)) :
    call.entry target = some (region.layout.point entry) ∧
      CheckedCompilerOptimization runtime p plan q external lifted target
        (State.initial entry process call.args)
        (State.initial (region.layout.point entry) process call.args) := by
  subst source
  have lookup := region.layout.exportedCall_entry call region.exports
  rw [reference, opened] at lookup
  exact ⟨lookup, .adoptedRelocated run checked representable region atoms initial
    (region.layout.initial entry process call.args)⟩

private theorem linked_output_of_adoption {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} {external : Exports} {target : FullSsa.Program}
    (run : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
    (checked : AdoptsLinkedOutput p plan q stats external target) :
    opt.optimize_program p plan = ok (.Ok q) ∧ LinkedCompilerOutput q target := by
  have plain : opt.optimize_program p plan = ok (.Ok q) := by
    rw [opt.optimize_program, run, bind_ok]
    rfl
  obtain ⟨optimized, after, afterCoverage, projection⟩ := OptimizerPrefix.output_of_adoption
    (P := fun chosen => ∃ optimized, LiftSsaExt.program (funIndex := none) chosen external = some optimized ∧
      LiftVertical.Representable optimized ∧ LiftVertical.project optimized = target) run checked
  exact ⟨plain, external, optimized, after, afterCoverage, projection⟩

/-- Recover the linked output of the plain production invocation without
importing the proofs that constructed the verified optimizer certificate. -/
theorem CheckedCompilerOptimization.linked_refines {World : Type} {runtime : Runtime World}
    {p : ssa.SsaProgram} {plan : witness.ProgramWitness} {q : ssa.SsaProgram}
    {external : Exports} {lifted : LiftSsaExt.Program} {target : FullSsa.Program}
    {start finish : State World} (linked : LiftSsaExt.program (funIndex := none) p external = some lifted)
    (optimization : CheckedCompilerOptimization runtime p plan q external lifted target start finish) :
    opt.optimize_program p plan = ok (.Ok q) ∧ LinkedCompilerOutput q target ∧
      LiftVertical.Representable lifted ∧
      ForwardRewrite.Refines runtime (LiftVertical.project lifted) target start finish := by
  cases optimization with
  | verified before run =>
    obtain ⟨representable, projection⟩ := LiftVertical.linked_project_eq linked before
    have plain : opt.optimize_program p plan = ok (.Ok q) := by
      cases run.run with
      | plain ran => exact ran
      | withStats ran =>
        rw [opt.optimize_program, ran, bind_ok]
        rfl
    obtain ⟨_, afterExternal, _, _, _, lowered, _, _⟩ := run.linked
    exact ⟨plain, ⟨afterExternal, .reference target, LiftSsaExt.program_reference lowered,
      LiftVertical.reference_representable target, rfl⟩, representable, projection.symm ▸ run.refines⟩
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
    exact ⟨plain, ⟨external, lifted, linked, representable, rfl⟩, representable,
      Pipeline.refines_refl runtime _ _⟩
  | adopted run checked representable region atoms initial entry =>
    obtain ⟨plain, output⟩ := linked_output_of_adoption run checked
    exact ⟨plain, output, representable, entry ▸ region.refines atoms initial⟩
  | adoptedRelocated run checked representable region atoms initial entry =>
    obtain ⟨plain, output⟩ := linked_output_of_adoption run checked
    exact ⟨plain, output, representable, entry ▸ region.refines atoms initial⟩
  | adoptedRewritten run checked representable region rewrite atoms initial entry =>
    obtain ⟨plain, output⟩ := linked_output_of_adoption run checked
    exact ⟨plain, output, representable, entry ▸ rewrite.refines region atoms initial⟩

theorem CheckedCompilerOptimization.refines {World : Type} {runtime : Runtime World}
    {p : ssa.SsaProgram} {plan : witness.ProgramWitness} {q : ssa.SsaProgram}
    {external : Exports} {lifted : LiftSsaExt.Program} {target : FullSsa.Program}
    {start finish : State World} (linked : LiftSsaExt.program (funIndex := none) p external = some lifted)
    (optimization : CheckedCompilerOptimization runtime p plan q external lifted target start finish) :
    opt.optimize_program p plan = ok (.Ok q) ∧ LiftVertical.Representable lifted ∧
      ForwardRewrite.Refines runtime (LiftVertical.project lifted) target start finish := by
  obtain ⟨ran, _, representable, refined⟩ := optimization.linked_refines linked
  exact ⟨ran, representable, refined⟩

/-- The plan used by the extracted lifter determines the canonical BEAM
source. Its linked output feeds the plain optimizer, whose exact result
supplies the selected Mach execution and its native ISA refinement. -/
theorem compiler_static_refines {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    {beam : BeamcCore.Lift.beam.BeamProgram} {liftPlan : LiftPlan}
    {p q : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf p] {plan : witness.ProgramWitness}
    (prepared : lift_prepare beam = ok (.Ok liftPlan))
    (compiled : lift_program beam = ok (.Ok p))
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    (projected : LiftSourceNames.projectModules link liftPlan literals = some (raw, names))
    {lifted : LiftSsaExt.Program} {external : Exports} {target : FullSsa.Program}
    (liftedCode : LiftSsaExt.program (funIndex := none) p external = some lifted)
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
    LinkedCompilerOutput q target ∧
    SelectedCanonicalRefinement selected native (LiftSourceNames.canonicalModules names raw) sourceStart := by
  obtain ⟨actual, actualPrepared, _, rows, _⟩ := LiftProgram.lift_program_tables compiled
  have samePlan := core.result.Result.Ok.inj (ok_injective (prepared.symm.trans actualPrepared))
  subst actual
  obtain ⟨ran, output, representable, refined⟩ := optimization.linked_refines liftedCode
  have selectedLift := selected_lift_refines liftedCode representable refined selected initial
  exact ⟨rows, ran, output, selectedLift.canonical representable projected agreement coverage⟩

/-- Specialize the compiler theorem to selected x86-64 machine code. -/
abbrev compiler_static_x86_refines {World : Type} {code : List U8}
    {abi : EventABI X86St World} {runtime : Runtime World} :=
  @compiler_static_refines World (x86LTS code) abi runtime (x86RedsBackend code)

/-- Specialize the compiler theorem to selected AArch64 machine code. -/
abbrev compiler_static_a64_refines {World : Type} {code : List U8}
    {abi : EventABI A64St World} {runtime : Runtime World} :=
  @compiler_static_refines World (a64LTS code) abi runtime (a64RedsBackend code)

end BeamcProofs.Sim.EndToEnd
