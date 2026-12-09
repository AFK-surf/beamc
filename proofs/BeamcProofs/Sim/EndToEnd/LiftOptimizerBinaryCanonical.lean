import BeamcProofs.Sim.EndToEnd.CompilerSource
import BeamcProofs.Sim.EndToEnd.LiftOptimizerRows

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open Spec.Mach (LTS)
open BeamToSsa
open BeamcProofs.Opt.Extracted
open Pipeline (DriverProjection DriverStageRefinements)

/-- A linked binary construction with accepted descriptors, including inline
strings, supplies the input coverage for native execution. Given production
optimizer and source coverage, it preserves canonical finite observations
and the exact final return or exit. -/
theorem selected_production_optimizer_binary_create_canonical
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    (ctx : DriverProjection World) {template : ssa.SsaProgram} {f : ssa.SsaFunction}
    {b : ssa.SsaBlock} {unit : U32} {segments : alloc.vec.Vec ssa.BsSegment}
    {args : alloc.vec.Vec ssa.ValId} {result onMiss : ssa.ValId} {translated : List BinSegment}
    (recognized : LiftSsaExt.prim template.atom_table.val (.BsCreateBin unit segments) =
      some (.reference (.bsCreateBin translated)))
    {q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (stages : DriverStageRefinements runtime (linkedOptimizerProgram ctx.external ctx.fallback)
      (fun code => ctx.entry (linkedOptimizerProgram ctx.external ctx.fallback code)))
    {after : LiftSsaExt.Program} (linkedAfter : LiftSsaExt.program q (ctx.external q) = some after)
    (afterRows : LiftVertical.LinkedFunctionRows q)
    (selected : TraceSelection isa abi runtime reds costs
      (SsaToMach.FullTrace.step runtime (LiftVertical.project after) layout))
    {native} (initial : selected.represents (ctx.entry (LiftVertical.project after)) native)
    {liftPlan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool} {sourceStart : State World}
    (projected : LiftSourceNames.projectModules link liftPlan literals = some (raw, names)) :
    let p := LiftVertical.binaryCreateProgram template f b unit segments args result onMiss
    let source := LiftSourceNames.canonicalModules names raw
    (ran : OptimizerResult p plan q) →
    (∀ lifted, LiftSsaExt.program p (ctx.external p) = some lifted →
      let start := ctx.entry (LiftVertical.project lifted)
      LiftMixed.StatesAgree p lifted sourceStart start ∧
        LiftReverse.Coverage p runtime (LiftIndirect.foldClosureTails foldSites source)
          lifted sourceStart (some start)) →
    SelectedCanonicalRefinement selected native source sourceStart := by
  intro p source ran sourceCoverage
  obtain ⟨tables, rows, linked, covered, _⟩ := LiftVertical.binary_create_link
    template f b (ctx.external p) unit segments args result onMiss recognized
  have verified := selected_production_optimizer_refines_linked_rows ctx ran stages linked linkedAfter
    covered afterRows selected initial
  obtain ⟨agreement, coverage⟩ := sourceCoverage (.extended tables rows) linked
  exact verified.canonical (LiftVertical.representable_of_linked_function_rows linked covered)
    projected agreement coverage

end BeamcProofs.Sim.EndToEnd
