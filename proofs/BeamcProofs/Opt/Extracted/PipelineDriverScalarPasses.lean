import BeamcProofs.Opt.Extracted.PipelineDriverFinish
import BeamcProofs.Opt.Extracted.PipelineDriverChecks
import BeamcProofs.Opt.Extracted.WellFormed
import BeamcProofs.Opt.Extracted.FactReadScope
import BeamcProofs.Opt.Extracted.SinkSimulation
import BeamcProofs.Opt.FullPassSound.Gvn.ProgramPass
import BeamcProofs.Opt.FullPassSound.Licm.ProgramPass
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProgramPass

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open FullPassSound.Gvn (GvnExecution GvnInputDomain LinkedGvn ReferenceExternalEntries)
open FullPassSound.Licm (HoistRound HoistRounds HoistRoundDomain HoistRoundSilence LinkedHoistRound)
open FullPassSound.Fold (PeepholeExecution PeepholeCoordinates LinkedPeephole PeepholeReplay
  PeepholeAliasFunctionWf PeepholeFloatAliasSlots IntegerLiteralWf FloatLiteralResultsAreRaw PeepholeSourceFacts)

/-- The driver's selected states are the entry states of the same exported
call in the two reference programs. -/
structure DriverCall {World : Type} (ctx : DriverProjection World)
    (p q : ssa.SsaProgram) where
  call : ExportedCall
  process : Process World
  sourcePoint : Point
  targetPoint : Point
  valid : call.ValidFor (ctx.program p)
  sourceAt : call.entry (ctx.program p) = some sourcePoint
  targetAt : call.entry (ctx.program q) = some targetPoint
  sourceState : ctx.initial p = State.initial sourcePoint process call.args
  targetState : ctx.initial q = State.initial targetPoint process call.args

private theorem DriverCall.refines {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} {p q : ssa.SsaProgram} (entry : DriverCall ctx p q)
    (pass : ProgramPass) (same : pass.apply (ctx.program p) = ctx.program q)
    (linked : (ctx.program p).RuntimeLinked runtime) :
    Between runtime ctx.program ctx.initial p q := by
  have targetAt : entry.call.entry (pass.apply (ctx.program p)) = some entry.targetPoint :=
    same.symm ▸ entry.targetAt
  have refined := refines_of_simulation (pass.simulation runtime (ctx.program p) linked)
    (pass.initial runtime (ctx.program p) linked entry.call entry.process entry.valid targetAt entry.sourceAt)
  rw [same] at refined
  simpa only [Between, entry.sourceState, entry.targetState] using refined

structure GvnDriverSite {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) {p q : ssa.SsaProgram} {i : Usize} {count : U32}
    (run : GvnExecution p q i count) where
  lowered : LinkedGvn run (ctx.program p) (ctx.program q)
  domain : GvnInputDomain run
  runtimeLink : (ctx.program p).RuntimeLinked runtime
  entry : DriverCall ctx p q

theorem gvn_driver_refines {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} {p q : ssa.SsaProgram} {i : Usize} {count : U32}
    (ran : opt.gvn.gvn p i = ok (count, q))
    (sites : ∀ run : GvnExecution p q i count, Nonempty (GvnDriverSite ctx runtime run)) :
    Between runtime ctx.program ctx.initial p q := by
  obtain ⟨run⟩ := Gvn.production_gvn_execution ran
  obtain ⟨site⟩ := sites run
  exact site.entry.refines (site.lowered.programPass site.domain)
    (site.lowered.programPass_apply site.domain) site.runtimeLink

structure LicmDriverSite {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    (round : HoistRound i p q facts next) where
  lowered : LinkedHoistRound round (ctx.program p) (ctx.program q) (ctx.external p)
  domain : HoistRoundDomain round
  external : ReferenceExternalEntries p (ctx.external p)
  quiet : HoistRoundSilence round
  runtimeLink : (ctx.program p).RuntimeLinked runtime
  entry : DriverCall ctx p q

private theorem LicmDriverSite.refines {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    {round : HoistRound i p q facts next} (site : LicmDriverSite ctx runtime round) :
    Between runtime ctx.program ctx.initial p q := by
  obtain ⟨rows⟩ := site.lowered.retained site.domain.instructionsFit site.domain.rowsFit
  obtain ⟨inserted⟩ := site.lowered.insertion site.domain.checked
    site.domain.instructionsFit site.domain.rowsFit
  exact site.entry.refines (site.lowered.programPass inserted rows site.domain site.external site.quiet)
    (site.lowered.programPass_apply inserted rows site.domain site.external site.quiet) site.runtimeLink

theorem licm_driver_refines {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} {p q : ssa.SsaProgram} {i : Usize} {count : U32}
    {facts next : opt.facts.Facts} (ran : opt.licm.licm p i facts = ok (count, q, next))
    (sites : ∀ {before after known updated} (round : HoistRound i before after known updated),
      Nonempty (LicmDriverSite ctx runtime round)) :
    Between runtime ctx.program ctx.initial p q := by
  have rounds := Licm.production_licm_rounds ran
  clear ran
  induction rounds with
  | start => exact refines_refl runtime _ _
  | hoist _ round prior =>
    obtain ⟨site⟩ := sites round
    exact prior.trans site.refines

noncomputable def peepholeCoordinates {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    (run : PeepholeExecution p q i facts next) : PeepholeCoordinates run :=
  Classical.choice run.coordinates

structure PeepholeDriverSite {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    (run : PeepholeExecution p q i facts next) where
  lowered : LinkedPeephole run (peepholeCoordinates run) (ctx.program p) (ctx.program q) (ctx.external p)
  replay : PeepholeReplay lowered runtime
  entry : replay.simulation.related (ctx.initial q) (ctx.initial p)

structure PeepholeReplayConditions {World : Type} {runtime : Runtime World}
    {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    {run : PeepholeExecution p q i facts next} {source target : Program} {external : Exports}
    (lowered : LinkedPeephole run (peepholeCoordinates run) source target external) where
  edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32
  targetEdgesFit : ∀ g, ssa.verify.build_segments run.updated = ok g → g.slist.val.length < 2 ^ 32
  tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32
  sourceAliasWf : PeepholeAliasFunctionWf run.original
  targetAliasWf : PeepholeAliasFunctionWf run.updated
  floatAliasSlots : PeepholeFloatAliasSlots lowered
  integerLiteral : IntegerLiteralWf run.original
  floatLiteralTypes : FloatLiteralResultsAreRaw (peepholeCoordinates run)
  sourceFacts : PeepholeSourceFacts lowered runtime

/-- Source and target verification are recovered from the exact scan
results. The caller supplies the machine representation conditions. -/
theorem PeepholeDriverSite.of_checked {World : Type} {runtime : Runtime World} {ctx : DriverProjection World}
    {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    (run : PeepholeExecution p q i facts next)
    (before : CoreToFullSsa.program p (ctx.external p) = some (ctx.program p))
    (after : CoreToFullSsa.program q ((peepholeCoordinates run).layout.exports (ctx.external p)) =
      some (ctx.program q))
    (exports : ReferenceExternalEntries p (ctx.external p))
    (closures : Dce.checkClosureDeclarations p q = true)
    (wellFormed : opt.wf.check_program p = ok (.Ok ()))
    (verifiedBefore : opt.verify_all p = ok true)
    (verifiedAfter : opt.verify_all q = ok true)
    (sourceBounds : FactReadScope.IndexBounds p) (targetBounds : FactReadScope.IndexBounds q)
    (replay : ∀ lowered : LinkedPeephole run (peepholeCoordinates run) (ctx.program p) (ctx.program q) (ctx.external p),
      Nonempty (PeepholeReplayConditions (runtime := runtime) lowered))
    (entry : ∀ {lowered : LinkedPeephole run (peepholeCoordinates run) (ctx.program p) (ctx.program q)
      (ctx.external p)} (proof : PeepholeReplay lowered runtime),
      proof.simulation.related (ctx.initial q) (ctx.initial p)) :
    Nonempty (PeepholeDriverSite ctx runtime run) := by
  have updated : q.functions.val[i.val]? = some run.updated := by
    rw [congrArg ssa.SsaProgram.functions run.outputIs, alloc.vec.Vec.set_val_eq,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp run.originalAt).1]
  obtain ⟨_, _, _, _, _, _, _, graph, _⟩ := (WellFormed.program_function_checks wellFormed run.originalAt).definitions
  obtain ⟨lowered⟩ := Fold.linked_peephole (peepholeCoordinates run) before after exports closures
  obtain ⟨supplied⟩ := replay lowered
  let proof : PeepholeReplay lowered runtime := {
    verified := verify_all_function verifiedBefore run.originalAt
    targetVerified := verify_all_function verifiedAfter updated
    codeFit := sourceBounds.instructions _ (List.mem_of_getElem? run.originalAt)
    targetCodeFit := targetBounds.instructions _ (List.mem_of_getElem? updated)
    rowsFit := FullPassSound.Gvn.production_block_count_fits graph
    edgesFit := supplied.edgesFit
    targetEdgesFit := supplied.targetEdgesFit
    tableFit := supplied.tableFit
    sourceAliasWf := supplied.sourceAliasWf
    targetAliasWf := supplied.targetAliasWf
    floatAliasSlots := supplied.floatAliasSlots
    integerLiteral := supplied.integerLiteral
    floatLiteralTypes := supplied.floatLiteralTypes
    sourceFacts := supplied.sourceFacts
  }
  exact ⟨⟨lowered, proof, entry proof⟩⟩

theorem peephole_driver_refines {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    (ran : opt.fold.peephole p i facts = ok (q, next))
    (sites : ∀ run : PeepholeExecution p q i facts next, p ≠ q →
      Nonempty (PeepholeDriverSite ctx runtime run)) :
    Between runtime ctx.program ctx.initial p q := by
  by_cases unchanged : p = q
  · subst q
    exact refines_refl runtime _ _
  obtain ⟨run⟩ := Fold.peephole_execution ran
  obtain ⟨site⟩ := sites run unchanged
  exact refines_of_simulation site.replay.simulation site.entry

end BeamcProofs.Opt.Extracted.Pipeline
