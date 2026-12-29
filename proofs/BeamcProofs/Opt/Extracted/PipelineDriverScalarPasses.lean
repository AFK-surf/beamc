import BeamcProofs.Opt.Extracted.PipelineDriverFinish
import BeamcProofs.Opt.Extracted.PipelineDriverChecks
import BeamcProofs.Opt.Extracted.WellFormed
import BeamcProofs.Opt.Extracted.FactReadScope
import BeamcProofs.Opt.Extracted.SinkSimulation
import BeamcProofs.Opt.Extracted.GvnStage
import BeamcProofs.Opt.Extracted.LicmStage
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProgramPass

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open FullPassSound.Gvn (GvnExecution GvnInputDomain LinkedGvn ReferenceExternalEntries)
open FullPassSound.Licm (HoistRound HoistRounds HoistRoundDomain HoistRoundSilence LinkedHoistRound)
open FullPassSound.Fold (PeepholeExecution PeepholeCoordinates LinkedPeephole PeepholeReplay
  PeepholeAliasFunctionWf PeepholeFloatAliasSlots IntegerLiteralWf FloatLiteralResultsAreRaw PeepholeSourceFacts
  ReferenceSlotValues)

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

/-- Recover verification and width conditions at the function GVN actually
read. The remaining bounds concern the two distinct extracted edge tables. -/
theorem GvnDriverSite.of_checked {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} {p q : ssa.SsaProgram} {i : Usize} {count : U32}
    (run : GvnExecution p q i count)
    (before : CoreToFullSsa.program (funIndex := none) p (ctx.external p) = some (ctx.program p))
    (after : CoreToFullSsa.program (funIndex := none) q (run.pcLayout.exports (ctx.external p)) = some (ctx.program q))
    (exports : ReferenceExternalEntries p (ctx.external p))
    (verified : opt.verify_all p = ok true) (bounds : FactReadScope.IndexBounds p)
    (gvnEdgesFit : FullPassSound.Gvn.SegmentEdgesFit run.original run.segments)
    (verifierEdgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph →
      graph.slist.val.length < 2 ^ 32)
    (runtimeLink : (ctx.program p).RuntimeLinked runtime) (entry : DriverCall ctx p q) :
    Nonempty (GvnDriverSite ctx runtime run) := by
  obtain ⟨linked⟩ := run.linked_after before after exports
  exact ⟨⟨linked,
    ⟨BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify (verify_all_function verified run.sourceAt), bounds.instructions _ (List.mem_of_getElem? run.sourceAt),
      gvnEdgesFit, verifierEdgesFit⟩, runtimeLink, entry⟩⟩

theorem gvn_driver_refines {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} {p q : ssa.SsaProgram} {i : Usize} {count : U32}
    (ran : opt.gvn.gvn p i = ok (count, q))
    (sites : ∀ run : GvnExecution p q i count, p ≠ q → Nonempty (GvnDriverSite ctx runtime run)) :
    Between runtime ctx.program ctx.initial p q := by
  by_cases same : p = q
  · subst q
    exact refines_refl runtime _ _
  obtain ⟨run⟩ := Gvn.production_gvn_execution ran
  obtain ⟨site⟩ := sites run same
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

private theorem successor_rows {f : ssa.SsaFunction} {rows : alloc.vec.Vec (alloc.vec.Vec U32)}
    (built : opt.cfg.all_succs f = ok rows) :
    rows.val.length = f.blocks.val.length := by
  unfold opt.cfg.all_succs at built
  obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built
  unfold opt.cfg.all_succs_loop at built
  let aligned (s : alloc.vec.Vec (alloc.vec.Vec U32) × opt.cfg.Dedup × Usize) : Prop :=
    s.1.val.length = s.2.2.val ∧ s.2.2.val ≤ f.blocks.val.length
  refine loop_partial _ aligned (fun out => out.val.length = f.blocks.val.length) ?_ _
    ⟨rfl, Nat.zero_le _⟩ _ built
  rintro ⟨soFar, dedup, cursor⟩ alignedAt
  change soFar.val.length = cursor.val ∧ cursor.val ≤ f.blocks.val.length at alignedAt
  constructor
  · intro result stopped
    simp only [opt.cfg.all_succs_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outOfRange
      have reached : f.blocks.val.length ≤ cursor.val := by simpa using outOfRange
      cases ok_injective stopped
      exact alignedAt.1.trans (Nat.le_antisymm alignedAt.2 reached)
  · rintro ⟨nextRows, _, next⟩ advanced
    simp only [opt.cfg.all_succs_loop.body] at advanced
    split at advanced
    · rename_i inRange
      have inside : cursor.val < f.blocks.val.length := by simpa using inRange
      obtain ⟨⟨row, _⟩, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, pushed, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, increased, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases ok_injective advanced
      change nextRows.val.length = next.val ∧ next.val ≤ f.blocks.val.length
      rw [push_ok _ _ _ pushed, List.length_append, List.length_singleton, add1_ok _ _ increased,
        alignedAt.1]
      exact ⟨rfl, Nat.succ_le_of_lt inside⟩
    · cases ok_injective advanced

/-- The current program's structural checker and verifier give the LICM
source domain. The only residual widths here concern the verifier's
edge table and the newly extended result type table. -/
theorem LicmDriverSite.of_checked {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    (round : HoistRound i p q facts next)
    (lowered : LinkedHoistRound round (ctx.program p) (ctx.program q) (ctx.external p))
    (wellFormed : opt.wf.check_program p = ok (.Ok ()))
    (verified : opt.verify_all p = ok true) (bounds : FactReadScope.IndexBounds p)
    (segmentsFit : ∀ graph, ssa.verify.build_segments round.source = ok graph →
      graph.slist.val.length < 2 ^ 32)
    (typesFit : round.result.val_types.val.length ≤ 2 ^ 32)
    (external : ReferenceExternalEntries p (ctx.external p))
    (quiet : HoistRoundSilence round)
    (runtimeLink : (ctx.program p).RuntimeLinked runtime) (entry : DriverCall ctx p q) :
    Nonempty (LicmDriverSite ctx runtime round) := by
  obtain ⟨inside, found⟩ := vidx_ok _ _ _ round.sourceRead
  have stored : p.functions.val[i.val]? = some round.source :=
    (List.getElem?_eq_getElem inside).trans (congrArg some found.symm)
  have function := WellFormed.program_function_checks wellFormed stored
  obtain ⟨row, atEntry, _⟩ := function.entry
  obtain ⟨_, graph, _, _, _, _, _, built, _⟩ := function.definitions
  have rowsFit := Gvn.production_block_count_fits built
  obtain ⟨successors, ordered, _⟩ := Gvn.production_cfg_arrays round.built
  have rows := successor_rows successors
  have nonempty : 0 < round.graph.succs.val.length :=
    rows ▸ (List.getElem?_eq_some_iff.mp atEntry).1
  have graphFits : round.graph.succs.val.length ≤ opt.cfg.NONE.val := by
    rw [rows]
    have sentinel : opt.cfg.NONE.val = 2 ^ 32 - 1 := by
      unfold opt.cfg.NONE core.num.U32.MAX
      rfl
    rw [sentinel]
    omega
  have orderFits : round.graph.rpo.val.length < 2 ^ 32 :=
    (Gvn.production_block_rpo_length ordered successors).trans_lt (rows ▸ rowsFit)
  exact ⟨⟨lowered, ⟨verify_all_function verified stored, bounds.instructions _ (List.mem_of_getElem? stored),
    rowsFit, orderFits, segmentsFit, nonempty, graphFits, typesFit⟩, external, quiet, runtimeLink, entry⟩⟩

/-- The scalar driver can use the checked candidate shapes at an actual
LICM round without supplying a runtime silence proof. -/
theorem LicmDriverSite.of_static {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    {round : HoistRound i p q facts next}
    (lowered : LinkedHoistRound round (ctx.program p) (ctx.program q) (ctx.external p))
    (domain : HoistRoundDomain round) (constants : Licm.ConstantCandidates round)
    (external : ReferenceExternalEntries p (ctx.external p))
    (runtimeLink : (ctx.program p).RuntimeLinked runtime) (entry : DriverCall ctx p q) :
    Nonempty (LicmDriverSite ctx runtime round) :=
  ⟨⟨lowered, domain, external, constants.silence, runtimeLink, entry⟩⟩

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
      Nonempty (LicmDriverSite ctx runtime round))
    (trivSites : ∀ {before : ssa.SsaProgram} {known : opt.facts.Facts} {f out : ssa.SsaFunction}
      (_ : before.functions.val[i.val]? = some f)
      (_ : Extracted.TrivialPhis.Step f known i out),
      Between runtime ctx.program ctx.initial before
        { before with functions := before.functions.set i out }) :
    Between runtime ctx.program ctx.initial p q := by
  have rounds := Licm.production_licm_rounds ran
  clear ran
  induction rounds with
  | start => exact refines_refl runtime _ _
  | trivialPhis _ sourceAt step prior =>
    exact prior.trans (trivSites sourceAt step)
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
  floatFailElideBoxed : ∀ {W : Type} {runtime : Runtime W} {id : ssa.ValId}
    {row : alloc.vec.Vec witness.ValFact} {fact : witness.ValFact} {value : FullVal},
    facts.vals.val[i.val]? = some row →
    row.val[id.val]? = some fact →
    fact ≠ .Any →
    run.original.val_types.val[id.val]? = some .Term →
    ReferenceSlotValues lowered.original runtime i i.val id.val value →
    (∀ b, value ≠ .f64 b) ∧ (∀ n, value ≠ .i64 n)
  sourceFacts : PeepholeSourceFacts lowered runtime

/-- Source and target verification are recovered from the exact scan
results. The caller supplies the machine representation conditions. -/
theorem PeepholeDriverSite.of_checked {World : Type} {runtime : Runtime World} {ctx : DriverProjection World}
    {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts}
    (run : PeepholeExecution p q i facts next)
    (before : CoreToFullSsa.program (funIndex := none) p (ctx.external p) = some (ctx.program p))
    (after : CoreToFullSsa.program (funIndex := none) q ((peepholeCoordinates run).layout.exports (ctx.external p)) =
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
    floatFailElideBoxed := supplied.floatFailElideBoxed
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
