import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Extracted.MergeBlocksMotionSite
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary
import BeamcProofs.Opt.FullPassSound.Gvn.EntryLowering
import BeamcProofs.Opt.FullPassSound.All12.MatchStepHop
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage
/-
  The verified production stage of `merge_blocks`.

  A run that splices is the in-place stage `f → f_A` followed by the code
  motion `f_A → output`, both on the same chains of the plan and the same
  substituted source. A run that splices nothing returns its input.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn (ReferenceExternalEntries instructionCount FunctionIds ExportArity
  lowered_entry_readable)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

section Motion

variable {World : Type} {source target : Program} {fA out : ssa.SsaFunction} {chains : Nat → List Nat}
  {base : Nat}

theorem MotionProgram.entry (program : MotionProgram source target fA out chains base) (call : ExportedCall) :
    call.entry target = call.entry source := by
  simp only [ExportedCall.entry, program.sameExports]

/-- An exported entry of the `f_A` program does not move. -/
theorem MotionProgram.initial (program : MotionProgram source target fA out chains base) {call : ExportedCall}
    {point : Point} (entry : call.entry source = some point) (process : Process World) :
    Moved (motionPoint fA.mod_atom.val (motionPc fA out chains base))
      (State.initial point process call.args) (State.initial point process call.args) := by
  have fixed : motionPoint fA.mod_atom.val (motionPc fA out chains base) point.modAtom point.pc = point.pc := by
    unfold ExportedCall.entry at entry
    split at entry
    · split at entry
      · rename_i pc found
        cases Option.some.inj entry
        exact program.exports _ _ _ _ found
      · cases entry
    · cases entry
  refine ⟨?_, rfl, rfl, rfl, fun _ member => by cases member⟩
  simp [State.initial, moveFrame, fixed]

/-- **`f_A → output` is a stage.** Programs related by `MotionProgram` refine
each other on every exported entry: finite and infinite traces through
`motion_site`, preemption from the reference lowering of the output. -/
theorem motion_pipeline_sound (runtime : Runtime World) {core : ssa.SsaProgram} {external : Exports}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some target)
    (program : MotionProgram source target fA out chains base) :
    ProgramPipelineSound runtime source target where
  exports := fun call => by rw [program.entry call]
  signatures := by rw [program.sameFuns]
  atoms := program.sameAtoms
  finite := by
    intro _ call process t s _ targetEntry sourceEntry
    rw [program.entry call, sourceEntry] at targetEntry
    cases Option.some.inj targetEntry
    exact ProgramSimulation.observable_trace_refines_paired runtime source target _ _ _
      (program.initial sourceEntry process)
      (fun _ _ _ moved => (motion_site (runtime := runtime) program moved).match)
  infinite := by
    intro _ call process t s _ targetEntry sourceEntry
    rw [program.entry call, sourceEntry] at targetEntry
    cases Option.some.inj targetEntry
    refine infinite_refines_of_paired_stutter (rank := fun _ _ => 0) (program.initial sourceEntry process) ?_
    intro _ _ _ moved _ _ targetStep
    obtain ⟨n, trace, s', path, moved', observed, nonzero⟩ :=
      (motion_site (runtime := runtime) program moved).progress targetStep
    exact ⟨n, trace, s', path, moved', observed, fun zero => (nonzero zero).elim⟩
  preemption := fun _ _ => ⟨preemption_of_core_lowering lowered runtime⟩

/-- The code motion's relation `Moved`, kept: a resumable hop between the entry states of an
exported call (which do not move). `Moved` carries no reachability, so it holds across a
`.blocked` step; a stuck target is matched by a source stuck after its hidden steps. -/
noncomputable def motion_hop (runtime : Runtime World) (program : MotionProgram source target fA out chains base)
    {call : ExportedCall} {point : Point} (entry : call.entry source = some point) (process : Process World) :
    Top.ResumableHop (step runtime target) (step runtime source)
      (State.initial point process call.args) (State.initial point process call.args) :=
  ResumableHop.ofMatchStep (Moved (motionPoint fA.mod_atom.val (motionPc fA out chains base))) (fun _ _ => 0)
    (fun moved => (motion_site (runtime := runtime) program moved).match)
    (fun moved _ _ targetStep => by
      obtain ⟨n, trace, s', path, moved', observed, nonzero⟩ :=
        (motion_site (runtime := runtime) program moved).progress targetStep
      exact ⟨n, trace, s', path, moved', observed, fun zero => (nonzero zero).elim⟩)
    (fun moved targetStuck => (motion_site (runtime := runtime) program moved).stuck targetStuck)
    (program.initial entry process)

end Motion

/-- **A splicing merge refines its source.** The in-place stage `f → f_A`
and the code motion `f_A → output`, on the same chains and substituted
source, compose. -/
theorem merge_blocks_sound {World : Type} (runtime : Runtime World) {input : ssa.SsaProgram} {fi : Usize}
    {f output : ssa.SsaFunction} {count : U32} {external : Exports} {source target : Program}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (merged : 0#u32 < count)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (mergedProgram input fi output) external = some target)
    (entries : ReferenceExternalEntries input external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (ids : FunctionIds input) (exported : ExportArity input source f) :
    ProgramPipelineSound runtime source target := by
  have entered : EntryReadable input source f := lowered_entry_readable before accepted fits ids exported
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  obtain ⟨chains, held, bindings⟩ := MergeBlocks.Output.spliced_bindings plan accepted fits
  obtain ⟨fs, resolved, applied, own, rewritten, spliced⟩ := merge_substituted_source_of plan merged held
  obtain ⟨absorbedTarget, absorbedLowered, absorbedSound⟩ := merge_absorbed_sound runtime run plan held bindings
    applied own rewritten sourceAt before entries accepted fits edgesFit entered
  obtain ⟨middle, motionTarget, base, middleLowered, motionLowered, program⟩ := merge_motion_program run plan
    held applied own rewritten spliced sourceAt before entries accepted fits edgesFit runtime
  cases Option.some.inj (middleLowered.symm.trans absorbedLowered)
  cases Option.some.inj (motionLowered.symm.trans after)
  exact absorbedSound.trans (motion_pipeline_sound runtime after program)

/-- **A splicing merge is a resumable hop**: the in-place half's linked replay followed by the
code motion's `Moved` relation, composed with `SafeHop.trans`. -/
theorem merge_blocks_hop {World : Type} (runtime : Runtime World) {input : ssa.SsaProgram} {fi : Usize}
    {f output : ssa.SsaFunction} {count : U32} {external : Exports} {source target : Program}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (merged : 0#u32 < count)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (mergedProgram input fi output) external = some target)
    (entries : ReferenceExternalEntries input external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (ids : FunctionIds input) (exported : ExportArity input source f)
    (call : ExportedCall) (process : Process World) {t s : Point} (valid : call.ValidFor source)
    (ht : call.entry target = some t) (hs : call.entry source = some s) :
    Top.SafeHop (step runtime target) (step runtime source)
      (State.initial t process call.args) (State.initial s process call.args) := by
  have entered : EntryReadable input source f := lowered_entry_readable before accepted fits ids exported
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  obtain ⟨chains, held, bindings⟩ := MergeBlocks.Output.spliced_bindings plan accepted fits
  obtain ⟨fs, resolved, applied, own, rewritten, spliced⟩ := merge_substituted_source_of plan merged held
  obtain ⟨absorbedTarget, absorbedLowered, certified⟩ := merge_absorbed_certified runtime run plan held bindings
    applied own rewritten sourceAt before entries accepted fits edgesFit entered
  obtain ⟨middle, motionTarget, base, middleLowered, motionLowered, program⟩ := merge_motion_program run plan
    held applied own rewritten spliced sourceAt before entries accepted fits edgesFit runtime
  cases Option.some.inj (middleLowered.symm.trans absorbedLowered)
  cases Option.some.inj (motionLowered.symm.trans after)
  have hm := (program.entry call).symm.trans ht
  exact Top.SafeHop.trans (certified.hop call process valid hm hs) (fun _ => ⟨motion_hop runtime program hm process⟩)

/-- `merge_blocks` keeps the function header. -/
theorem merge_blocks_header {f output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks f = ok (count, output))
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32) :
    output = { f with blocks := output.blocks } := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  by_cases merged : 0#u32 < count
  · obtain ⟨chains, held, _⟩ := MergeBlocks.Output.spliced_bindings plan accepted fits
    obtain ⟨_, _, applied, _⟩ := merge_substituted_source_of plan merged held
    exact (RewriteSubst.apply_subst_rows applied).2.1
  · rw [MergeBlocks.Output.unchanged plan merged]

theorem merge_blocks_keeps_id {f output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks f = ok (count, output))
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32) :
    output.id = f.id := by
  rw [merge_blocks_header run accepted fits]

end BeamcProofs.Opt.Extracted.MergeBlocksEntry

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.MergeBlocksEntry (merge_blocks_sound)
open BeamcProofs.Opt.FullPassSound.Gvn (ReferenceExternalEntries instructionCount FunctionIds ExportArity)

/-- **The verified `merge_blocks` stage.** Replacing a verified function of a
lowered program by its `merge_blocks` output is a production stage, given a
function table that keeps each function at its own id and exports that enter
the function with at least its arity (`lowered_entry_readable`). -/
theorem ProductionOptStageR.ofMergeBlocksVerified {contract : ProgramPassContract} {p q : ssa.SsaProgram}
    {fi : Usize} {f output : ssa.SsaFunction} {count : U32} {external : Exports} {source target : Program}
    (run : opt.rewrite.merge_blocks f = ok (count, output))
    (sourceAt : p.functions.val[fi.val]? = some f)
    (replace : q = { p with functions := p.functions.set fi output })
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (entries : ReferenceExternalEntries p external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (ids : FunctionIds p) (exported : ExportArity p source f) :
    ProductionOptStageR contract source target := by
  subst replace
  by_cases merged : 0#u32 < count
  · exact ⟨⟨fun runtime _ =>
      merge_blocks_sound runtime run merged sourceAt before after entries accepted fits edgesFit ids exported⟩,
      fun {_} runtime _ _ call process {_ _} valid ht hs =>
        MergeBlocksEntry.merge_blocks_hop runtime run merged sourceAt before after entries accepted fits edgesFit
          ids exported call process valid ht hs⟩
  · obtain ⟨plan⟩ := MergeBlocks.production_output run
    have same := MergeBlocksEntry.MergeBlocks.Output.unchanged plan merged
    subst same
    have kept : p.functions.set fi output = p.functions := by
      apply alloc.vec.Vec.ext
      rw [alloc.vec.Vec.set_val_eq]
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_set]
      split
      · rename_i at_
        subst at_
        rw [if_pos (List.getElem?_eq_some_iff.mp sourceAt).1, sourceAt]
      · rfl
    rw [kept] at after
    exact .ofIdentity contract (Option.some.inj (before.symm.trans after))

theorem ProductionOptStage.ofMergeBlocksVerified {contract : ProgramPassContract} {p q : ssa.SsaProgram}
    {fi : Usize} {f output : ssa.SsaFunction} {count : U32} {external : Exports} {source target : Program}
    (run : opt.rewrite.merge_blocks f = ok (count, output))
    (sourceAt : p.functions.val[fi.val]? = some f)
    (replace : q = { p with functions := p.functions.set fi output })
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (entries : ReferenceExternalEntries p external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (ids : FunctionIds p) (exported : ExportArity p source f) :
    ProductionOptStage contract source target :=
  (ProductionOptStageR.ofMergeBlocksVerified run sourceAt replace before after entries accepted fits edgesFit ids
    exported).toProductionOptStage

end BeamcProofs.Opt.FullPassSound
