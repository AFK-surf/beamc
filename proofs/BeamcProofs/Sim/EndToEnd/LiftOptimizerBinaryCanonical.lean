import BeamcProofs.Sim.EndToEnd.CompilerSource
import BeamcProofs.Sim.EndToEnd.LiftOptimizerRows
import BeamcProofs.Sim.BeamToSsa.LiftBinaryMatchRows
import BeamcProofs.Sim.BeamToSsa.LiftBinaryPositionRows
import BeamcProofs.Sim.BeamToSsa.LiftBinaryUnitRows

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open Spec.Mach (LTS)
open BeamToSsa
open BeamcProofs.Opt.Extracted
open Pipeline (DriverProjection DriverStageRefinements)

/-- Both endpoints of a production optimizer run can use linked function
rows, including projections that normalize a primitive's operands. The
source conclusion includes finite observations and exact termination. -/
theorem selected_production_optimizer_linked_rows_canonical
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    (ctx : DriverProjection World) {p plan q} (ran : OptimizerResult p plan q)
    (stages : DriverStageRefinements runtime (linkedOptimizerProgram ctx.external ctx.fallback)
      (fun code => ctx.entry (linkedOptimizerProgram ctx.external ctx.fallback code)))
    {before after : LiftSsaExt.Program}
    (linkedBefore : LiftSsaExt.program p (ctx.external p) = some before)
    (linkedAfter : LiftSsaExt.program q (ctx.external q) = some after)
    (beforeRows : LiftVertical.LinkedFunctionRows p) (afterRows : LiftVertical.LinkedFunctionRows q)
    (selected : TraceSelection isa abi runtime reds costs
      (SsaToMach.FullTrace.step runtime (LiftVertical.project after) layout))
    {native} (initial : selected.represents (ctx.entry (LiftVertical.project after)) native)
    {liftPlan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool} {sourceStart : State World}
    (projected : LiftSourceNames.projectModules link liftPlan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree p before sourceStart (ctx.entry (LiftVertical.project before)))
    (coverage : LiftReverse.Coverage p runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      before sourceStart (some (ctx.entry (LiftVertical.project before)))) :
    SelectedCanonicalRefinement selected native (LiftSourceNames.canonicalModules names raw) sourceStart :=
  (selected_production_optimizer_refines_linked_rows ctx ran stages linkedBefore linkedAfter
    beforeRows afterRows selected initial).canonical
      (LiftVertical.representable_of_linked_function_rows linkedBefore beforeRows) projected agreement coverage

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
  obtain ⟨agreement, coverage⟩ := sourceCoverage (.extended tables rows) linked
  exact selected_production_optimizer_linked_rows_canonical ctx ran stages linked linkedAfter
    covered afterRows selected initial projected agreement coverage

/-- The linked start/read sequence supplies the input lift and row coverage
for the production optimizer's canonical observation and termination bridge. -/
theorem selected_production_optimizer_binary_match_canonical
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    (ctx : DriverProjection World) {template : ssa.SsaProgram} {f : ssa.SsaFunction}
    {b : ssa.SsaBlock} {unit : U32} {endian : Endian} {signed : Bool}
    {input context size result onMiss : ssa.ValId}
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
    let p := LiftVertical.binaryMatchProgram template f b unit endian signed input context size result onMiss
    let source := LiftSourceNames.canonicalModules names raw
    (ran : OptimizerResult p plan q) →
    (∀ lifted, LiftSsaExt.program p (ctx.external p) = some lifted →
      let start := ctx.entry (LiftVertical.project lifted)
      LiftMixed.StatesAgree p lifted sourceStart start ∧
        LiftReverse.Coverage p runtime (LiftIndirect.foldClosureTails foldSites source)
          lifted sourceStart (some start)) →
    SelectedCanonicalRefinement selected native source sourceStart := by
  intro p source ran sourceCoverage
  obtain ⟨tables, rows, linked, covered, _⟩ := LiftVertical.binary_match_link
    template f b (ctx.external p) unit endian signed input context size result onMiss
  obtain ⟨agreement, coverage⟩ := sourceCoverage (.extended tables rows) linked
  exact selected_production_optimizer_linked_rows_canonical ctx ran stages linked linkedAfter
    covered afterRows selected initial projected agreement coverage

/-- A linked integer read followed by a tail read supplies the input lift
and row coverage for canonical observations and exact termination. -/
theorem selected_production_optimizer_binary_match_tail_canonical
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    (ctx : DriverProjection World) {template : ssa.SsaProgram} {f : ssa.SsaFunction}
    {b : ssa.SsaBlock} {unit : U32} {endian : Endian} {signed : Bool}
    {input context size result tail onMiss : ssa.ValId}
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
    let p := LiftVertical.binaryMatchTailProgram template f b unit endian signed input context size result tail onMiss
    let source := LiftSourceNames.canonicalModules names raw
    (ran : OptimizerResult p plan q) →
    (∀ lifted, LiftSsaExt.program p (ctx.external p) = some lifted →
      let start := ctx.entry (LiftVertical.project lifted)
      LiftMixed.StatesAgree p lifted sourceStart start ∧
        LiftReverse.Coverage p runtime (LiftIndirect.foldClosureTails foldSites source)
          lifted sourceStart (some start)) →
    SelectedCanonicalRefinement selected native source sourceStart := by
  intro p source ran sourceCoverage
  obtain ⟨tables, rows, linked, covered, _⟩ := LiftVertical.binary_match_tail_link
    template f b (ctx.external p) unit endian signed input context size result tail onMiss
  obtain ⟨agreement, coverage⟩ := sourceCoverage (.extended tables rows) linked
  exact selected_production_optimizer_linked_rows_canonical ctx ran stages linked linkedAfter
    covered afterRows selected initial projected agreement coverage

/-- The linked start, unit check, and branch supply the input link and rows
for canonical observations and exact termination. -/
theorem selected_production_optimizer_binary_unit_canonical
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    (ctx : DriverProjection World) {template : ssa.SsaProgram} {f : ssa.SsaFunction}
    {b : ssa.SsaBlock} {unit : U32}
    {input context flag aligned unaligned : ssa.ValId}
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
    let p := LiftVertical.binaryUnitProgram template f b unit input context flag aligned unaligned
    let source := LiftSourceNames.canonicalModules names raw
    (ran : OptimizerResult p plan q) →
    (∀ lifted, LiftSsaExt.program p (ctx.external p) = some lifted →
      let start := ctx.entry (LiftVertical.project lifted)
      LiftMixed.StatesAgree p lifted sourceStart start ∧
        LiftReverse.Coverage p runtime (LiftIndirect.foldClosureTails foldSites source)
          lifted sourceStart (some start)) →
    SelectedCanonicalRefinement selected native source sourceStart := by
  intro p source ran sourceCoverage
  obtain ⟨tables, rows, linked, covered, _⟩ := LiftVertical.binary_unit_link
    template f b (ctx.external p) unit input context flag aligned unaligned
  obtain ⟨agreement, coverage⟩ := sourceCoverage (.extended tables rows) linked
  exact selected_production_optimizer_linked_rows_canonical ctx ran stages linked linkedAfter
    covered afterRows selected initial projected agreement coverage

/-- The linked exact tail test supplies the input link and row coverage
for canonical observations and exact termination. -/
theorem selected_production_optimizer_binary_test_tail_canonical
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    (ctx : DriverProjection World) {template : ssa.SsaProgram} {f : ssa.SsaFunction}
    {b : ssa.SsaBlock} {width : U64}
    {input context flag matchesTail onMiss : ssa.ValId}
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
    let p := LiftVertical.binaryTestTailProgram template f b width input context flag matchesTail onMiss
    let source := LiftSourceNames.canonicalModules names raw
    (ran : OptimizerResult p plan q) →
    (∀ lifted, LiftSsaExt.program p (ctx.external p) = some lifted →
      let start := ctx.entry (LiftVertical.project lifted)
      LiftMixed.StatesAgree p lifted sourceStart start ∧
        LiftReverse.Coverage p runtime (LiftIndirect.foldClosureTails foldSites source)
          lifted sourceStart (some start)) →
    SelectedCanonicalRefinement selected native source sourceStart := by
  intro p source ran sourceCoverage
  obtain ⟨tables, rows, linked, covered, _⟩ := LiftVertical.binary_test_tail_link
    template f b (ctx.external p) width input context flag matchesTail onMiss
  obtain ⟨agreement, coverage⟩ := sourceCoverage (.extended tables rows) linked
  exact selected_production_optimizer_linked_rows_canonical ctx ran stages linked linkedAfter
    covered afterRows selected initial projected agreement coverage

/-- The linked binary extraction supplies the input lift and row coverage
for canonical observations and exact termination. -/
theorem selected_production_optimizer_binary_payload_canonical
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    (ctx : DriverProjection World) {template : ssa.SsaProgram} {f : ssa.SsaFunction}
    {b : ssa.SsaBlock} {unit : U32}
    {input context size result onMiss : ssa.ValId}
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
    let p := LiftVertical.binaryPayloadProgram template f b unit input context size result onMiss
    let source := LiftSourceNames.canonicalModules names raw
    (ran : OptimizerResult p plan q) →
    (∀ lifted, LiftSsaExt.program p (ctx.external p) = some lifted →
      let start := ctx.entry (LiftVertical.project lifted)
      LiftMixed.StatesAgree p lifted sourceStart start ∧
        LiftReverse.Coverage p runtime (LiftIndirect.foldClosureTails foldSites source)
          lifted sourceStart (some start)) →
    SelectedCanonicalRefinement selected native source sourceStart := by
  intro p source ran sourceCoverage
  obtain ⟨tables, rows, linked, covered, _⟩ := LiftVertical.binary_payload_link
    template f b (ctx.external p) unit input context size result onMiss
  obtain ⟨agreement, coverage⟩ := sourceCoverage (.extended tables rows) linked
  exact selected_production_optimizer_linked_rows_canonical ctx ran stages linked linkedAfter
    covered afterRows selected initial projected agreement coverage

/-- The linked position save and replay supply the input lift and row
coverage for canonical observations and exact termination. -/
theorem selected_production_optimizer_binary_replay_canonical
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    (ctx : DriverProjection World) {template : ssa.SsaProgram} {f : ssa.SsaFunction}
    {b : ssa.SsaBlock} {unit : U32}
    {input context size saved first replayed onMiss : ssa.ValId}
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
    let p := LiftVertical.binaryReplayProgram template f b unit input context size saved first replayed onMiss
    let source := LiftSourceNames.canonicalModules names raw
    (ran : OptimizerResult p plan q) →
    (∀ lifted, LiftSsaExt.program p (ctx.external p) = some lifted →
      let start := ctx.entry (LiftVertical.project lifted)
      LiftMixed.StatesAgree p lifted sourceStart start ∧
        LiftReverse.Coverage p runtime (LiftIndirect.foldClosureTails foldSites source)
          lifted sourceStart (some start)) →
    SelectedCanonicalRefinement selected native source sourceStart := by
  intro p source ran sourceCoverage
  obtain ⟨tables, rows, linked, covered, _⟩ := LiftVertical.binary_replay_link
    template f b (ctx.external p) unit input context size saved first replayed onMiss
  obtain ⟨agreement, coverage⟩ := sourceCoverage (.extended tables rows) linked
  exact selected_production_optimizer_linked_rows_canonical ctx ran stages linked linkedAfter
    covered afterRows selected initial projected agreement coverage

/-- The linked BS_MATCH exact-width guard supplies its input link and row
coverage for canonical observations and exact termination. -/
theorem selected_production_optimizer_binary_ensure_exactly_canonical
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    (ctx : DriverProjection World) {template : ssa.SsaProgram} {f : ssa.SsaFunction}
    {b : ssa.SsaBlock} {width : U64}
    {input context flag matchesTail onMiss : ssa.ValId}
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
    let p := LiftVertical.binaryEnsureExactlyProgram template f b width input context flag matchesTail onMiss
    let source := LiftSourceNames.canonicalModules names raw
    (ran : OptimizerResult p plan q) →
    (∀ lifted, LiftSsaExt.program p (ctx.external p) = some lifted →
      let start := ctx.entry (LiftVertical.project lifted)
      LiftMixed.StatesAgree p lifted sourceStart start ∧
        LiftReverse.Coverage p runtime (LiftIndirect.foldClosureTails foldSites source)
          lifted sourceStart (some start)) →
    SelectedCanonicalRefinement selected native source sourceStart := by
  intro p source ran sourceCoverage
  obtain ⟨tables, rows, linked, covered, _⟩ := LiftVertical.binary_ensure_exactly_link
    template f b (ctx.external p) width input context flag matchesTail onMiss
  obtain ⟨agreement, coverage⟩ := sourceCoverage (.extended tables rows) linked
  exact selected_production_optimizer_linked_rows_canonical ctx ran stages linked linkedAfter
    covered afterRows selected initial projected agreement coverage

/-- The linked minimum-width guard and checked binary read supply row
coverage for canonical observations and exact termination. -/
theorem selected_production_optimizer_binary_ensure_at_least_canonical
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    (ctx : DriverProjection World) {template : ssa.SsaProgram} {f : ssa.SsaFunction}
    {b : ssa.SsaBlock} {width : U64} {guardUnit readUnit : U32}
    {input context flag size result onMiss : ssa.ValId}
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
    let p := LiftVertical.binaryEnsureAtLeastProgram template f b width guardUnit readUnit
      input context flag size result onMiss
    let source := LiftSourceNames.canonicalModules names raw
    (ran : OptimizerResult p plan q) →
    (∀ lifted, LiftSsaExt.program p (ctx.external p) = some lifted →
      let start := ctx.entry (LiftVertical.project lifted)
      LiftMixed.StatesAgree p lifted sourceStart start ∧
        LiftReverse.Coverage p runtime (LiftIndirect.foldClosureTails foldSites source)
          lifted sourceStart (some start)) →
    SelectedCanonicalRefinement selected native source sourceStart := by
  intro p source ran sourceCoverage
  obtain ⟨tables, rows, linked, covered, _⟩ := LiftVertical.binary_ensure_at_least_link
    template f b (ctx.external p) width guardUnit readUnit input context flag size result onMiss
  obtain ⟨agreement, coverage⟩ := sourceCoverage (.extended tables rows) linked
  exact selected_production_optimizer_linked_rows_canonical ctx ran stages linked linkedAfter
    covered afterRows selected initial projected agreement coverage

end BeamcProofs.Sim.EndToEnd
