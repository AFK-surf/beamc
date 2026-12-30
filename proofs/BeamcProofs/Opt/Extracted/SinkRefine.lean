import BeamcProofs.Opt.Extracted.SinkCover
/-
  A sink sweep refines.

  The cover of every related pair gives the matched-prefix simulation of
  `ProgramSimulation`, from the related entries of an exported call
  (`sweep_refines`). Along the actual history of `sink_boxes` on a verified
  function, every program lowers and keeps its external entries at function
  starts, so every sweep refines given `BoxReadable` on its input
  (`sink_boxes_sweep_refines`).
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

section Refinement

variable {core : ssa.SsaProgram} {fi : Usize} {g g' : ssa.SsaFunction} {moves : U32}
  (sourceAt : core.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
  {external : Exports} {source target : Program}
  (lowered : CoreToFullSsa.program (funIndex := none) core external = some source)
  (after : CoreToFullSsa.program (funIndex := none) (sweptProgram core fi g') external = some target)
  (entries : ReferenceExternalEntries core external)
  (codeS : ReferenceFunctionCode source g (sweepReplacement sourceAt sweep).referenceBase)
  (codeT : ReferenceFunctionCode target g' (sweepReplacement sourceAt sweep).referenceBase)
  (resolveS : codeS.resolve = fun _ => none) (resolveT : codeT.resolve = fun _ => none)
  (linkS : codeS.link = CoreToFullSsa.programLink (funIndex := none) core)
  (linkT : codeT.link = CoreToFullSsa.programLink (funIndex := none) (sweptProgram core fi g'))
  (bound : g.blocks.val.length < 2 ^ 32) (unique : UniqueDefs g) (inScope : Scoped g)

include lowered after entries resolveS resolveT linkS linkT bound unique inScope in
/-- **A sweep refines.** For every exported call, the finite observations of
the program with the sweep output are observations of the program with its
input, given `BoxReadable` on the input. -/
theorem sweep_refines (runtime : Runtime World)
    (readable : BoxReadable runtime source g (sweepReplacement sourceAt sweep).referenceBase codeS.entry.params.val
      codeS.link)
    (call : ExportedCall) (process : Process World) {point point' : Point} (valid : call.ValidFor source)
    (sourceEntry : call.entry source = some point) (targetEntry : call.entry target = some point') :
    ObservableTraceRefines (executionTraces runtime target (State.initial point' process call.args))
      (executionTraces runtime source (State.initial point process call.args)) := by
  have zero : ∃ blk, g.blocks.val[0]? = some blk := by
    have head := codeS.entryRead
    rw [List.head?_eq_getElem?] at head
    exact ⟨_, head⟩
  have tables := sweep_tables sourceAt sweep zero entries lowered after
  have samePoint : point' = point := by
    unfold ExportedCall.entry at sourceEntry targetEntry
    rw [tables.exports] at targetEntry
    exact Option.some.inj (targetEntry.symm.trans sourceEntry)
  subst samePoint
  have entryRel : SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase point' point' := by
    unfold ExportedCall.entry at sourceEntry
    split at sourceEntry
    · split at sourceEntry
      · rename_i pc found
        cases Option.some.inj sourceEntry
        exact tables.exportsFixed _ _ _ _ found
      · cases sourceEntry
    · cases sourceEntry
  refine ProgramSimulation.observable_trace_refines_paired runtime source target
    (SinkLock.Paired (SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase)
      (SweepLive sweep (sweepReplacement sourceAt sweep).referenceBase codeS.entry.params.val)
      (ProgramReachable runtime source)) _ _
    ⟨⟨⟨entryRel, rfl, fun _ _ => rfl, rfl, rfl⟩, .nil, rfl, rfl, fun c member => by simp [State.initial] at member⟩,
      .entry call process point' valid sourceEntry⟩
    fun s t _ paired => ?_
  exact (sweep_cover sourceAt sweep lowered after entries codeS codeT resolveS resolveT linkS linkT bound unique
    inScope runtime readable paired.1 paired.2).match (fun reached step => .next reached step)
    (fun reached step => .blocked reached step) paired.2

end Refinement

/-- The parameters of a function's entry row. -/
def entryParams (g : ssa.SsaFunction) : List ssa.ValId := ((g.blocks.val.head?).map fun b => b.params.val).getD []

theorem code_entry_params {program : Program} {g : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program g base) : code.entry.params.val = entryParams g := by
  simp [entryParams, code.entryRead]

section History

variable {input : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}

/-- The external entries stay function starts across a sweep. -/
theorem sweep_entries {core : ssa.SsaProgram} {g g' : ssa.SsaFunction} {moves : U32}
    (sourceAt : core.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves) {external : Exports}
    (entries : ReferenceExternalEntries core external) :
    ReferenceExternalEntries (sweptProgram core fi g') external := by
  intro m n a pc found
  obtain ⟨h, located⟩ := entries m n a pc found
  obtain ⟨⟨h', pc'⟩, inTarget, paired⟩ := forall₂_member ((sweepReplacement sourceAt sweep).located_functions m) located
  rcases sweep_placement sourceAt sweep paired with ⟨same, same'⟩ | ⟨same, _⟩
  · have := (Prod.mk.inj same).2
    have := (Prod.mk.inj same').2
    exact ⟨h', by simp_all⟩
  · cases same
    exact ⟨h, inTarget⟩

/-- Every program along the sweep history lowers, with its external entries
at function starts. -/
theorem Sweeps.lowered (sourceAt : input.functions.val[fi.val]? = some f) {external : Exports} {source : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) input external = some source) (entries : ReferenceExternalEntries input external)
    {g : ssa.SsaFunction} {count : U32} (history : Sweeps f g count) :
    (∃ program, CoreToFullSsa.program (funIndex := none) (sweptProgram input fi g) external = some program) ∧
      ReferenceExternalEntries (sweptProgram input fi g) external := by
  induction history with
  | initial =>
    rw [swept_self sourceAt]
    exact ⟨⟨source, lowered⟩, entries⟩
  | @next before after _ _ _ _ sweep _ ih =>
    obtain ⟨⟨program, loweredBefore⟩, entriesBefore⟩ := ih
    have at_ := swept_at sourceAt before
    obtain ⟨program', loweredAfter⟩ := sweep_program_lowering at_ sweep loweredBefore
    rw [swept_twice] at loweredAfter
    have entriesAfter := sweep_entries at_ sweep entriesBefore
    rw [swept_twice] at entriesAfter
    exact ⟨⟨program', loweredAfter⟩, entriesAfter⟩

/-- **Production sweeps refine.** For a verified function of a lowered
program, every sweep along the actual history of `sink_boxes` refines the
finite observations of every exported call, given `BoxReadable` on the
sweep's input. -/
theorem sink_boxes_sweep_refines (sourceAt : input.functions.val[fi.val]? = some f) {external : Exports}
    {source : Program} (lowered : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {g g' : ssa.SsaFunction} {count moves : U32} (history : Sweeps f g count) (sweep : Sweep g g' moves) :
    ∃ sourceN targetN, CoreToFullSsa.program (funIndex := none) (sweptProgram input fi g) external = some sourceN ∧
      CoreToFullSsa.program (funIndex := none) (sweptProgram input fi g') external = some targetN ∧
      ∀ {World : Type} (runtime : Runtime World),
        BoxReadable runtime sourceN g (sweepReplacement (swept_at sourceAt g) sweep).referenceBase (entryParams g)
          (CoreToFullSsa.programLink (funIndex := none) (sweptProgram input fi g)) →
        ∀ (call : ExportedCall) (process : Process World) {point point' : Point}, call.ValidFor sourceN →
          call.entry sourceN = some point → call.entry targetN = some point' →
          ObservableTraceRefines (executionTraces runtime targetN (State.initial point' process call.args))
            (executionTraces runtime sourceN (State.initial point process call.args)) := by
  obtain ⟨⟨sourceN, loweredN⟩, entriesN⟩ := history.lowered sourceAt lowered entries
  have at_ := swept_at sourceAt g
  obtain ⟨targetN, afterN⟩ := sweep_program_lowering at_ sweep loweredN
  rw [swept_twice] at afterN
  let run := sweepReplacement at_ sweep
  obtain ⟨codeS, resolveS, linkS⟩ := linked_reference_function_at loweredN (List.mem_of_getElem? at_)
    run.selected_locations.1
  have afterN' : CoreToFullSsa.program (funIndex := none) (sweptProgram (sweptProgram input fi g) fi g') external = some targetN := by
    rw [swept_twice]; exact afterN
  have outAt : (sweptProgram (sweptProgram input fi g) fi g').functions.val[fi.val]? = some g' := swept_at at_ g'
  obtain ⟨codeT, resolveT, linkT⟩ := linked_reference_function_at afterN' (List.mem_of_getElem? outAt)
    run.selected_locations.2
  obtain ⟨base, code, _, _⟩ := linked_reference_function lowered (List.mem_of_getElem? sourceAt)
  have startBound := accepted.blocks
  obtain ⟨bound, inScope⟩ := history.scoped startBound (verified_scoped code accepted fits edgesFit)
  have unique := history.uniqueDefs (verified_unique_destinations accepted fits)
  refine ⟨sourceN, targetN, loweredN, afterN, ?_⟩
  intro World runtime readable call process point point' valid sourceEntry targetEntry
  rw [← code_entry_params codeS, ← linkS] at readable
  exact sweep_refines at_ sweep loweredN afterN' entriesN codeS codeT resolveS resolveT linkS linkT bound unique
    inScope runtime readable call process valid sourceEntry targetEntry

end History

end BeamcProofs.Opt.Extracted.SinkLayout
