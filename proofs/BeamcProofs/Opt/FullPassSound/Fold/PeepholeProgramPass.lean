import BeamcProofs.Opt.FullPassSound.Fold.PeepholeCanonical
import BeamcProofs.Opt.FullPassSound.Gvn.ProgramPassUnder
import BeamcProofs.Opt.FullPassSound.Licm.PrefixSimulation
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceUnblocked

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open Licm (BeforePairedStep simulateWithTargetPrefixes)
open CoreToFullSsa (blockPc)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program} {external : Exports}
  {coordinates : PeepholeCoordinates run}

/-- The source is in an unchanged activation, or has reached a column
whose production chunk has a target step. -/
def PeepholeSourceAtChunk (_linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) (s : State World) (prefixLength : Nat) : Prop :=
  (∃ active : ReplacementActivation run.replacement source target runtime s,
    active.start ≠ ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ ∧ prefixLength = 0) ∨
  ∃ (row : U32) (block : ssa.SsaBlock) (column : Nat),
    s.currentModule = run.original.mod_atom.val ∧ run.original.blocks.val[row.val]? = some block ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column ∧
    column ≤ block.instrs.val.length ∧
    ((column = block.instrs.val.length ∧ prefixLength = 0) ∨
      ∃ first rest, (coordinates.chunks row.val)[column]? = some (first :: rest) ∧ prefixLength = rest.length)

/-- The aligned step starts after the actual target prefix has run, with
the source fixed at the chunk's original instruction. -/
def PeepholeAlignedStep (linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) (t s : State World) : Prop :=
  ∃ prefixLength chunkStart, PairedPeephole linked runtime s chunkStart ∧
    PeepholeSourceAtChunk linked runtime s prefixLength ∧ Segment (step runtime target) chunkStart prefixLength [] t

private theorem PeepholeSourceAtChunk.prefix_bound {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {state : State World} {count : Nat}
    (boundary : PeepholeSourceAtChunk linked runtime state count) : count ≤ instructionCount run.updated.blocks.val := by
  rcases boundary with ⟨_, _, rfl⟩ | ⟨row, block, column, _, atRow, _, _, finished | emitted⟩
  · exact Nat.zero_le _
  · rw [finished.2]
    exact Nat.zero_le _
  · obtain ⟨first, rest, found, rfl⟩ := emitted
    obtain ⟨staged, updated, _, updatedAt, contents, rewrites⟩ := (coordinates.row atRow).code
    obtain ⟨earlier, later, layout⟩ := List.append_of_mem (List.mem_of_getElem? found)
    rw [layout, List.flatten_append, List.flatten_cons] at contents
    have width := congrArg List.length contents
    simp only [List.length_append, List.length_cons] at width
    have updatedWidth := rewrites.code.1
    have total := block_instruction_width (List.mem_of_getElem? updatedAt)
    omega

private def ReductionAt (run : PeepholeExecution input output fi initial final) (s : State World) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock) (column : Nat) (cost : U32),
    s.currentModule = run.original.mod_atom.val ∧ run.original.blocks.val[row.val]? = some block ∧
    block.instrs.val[column]? = some (.RedsCheck cost) ∧
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column

private theorem PeepholeAlignedStep.replay_reduction {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} {t s : State World} (aligned : PeepholeAlignedStep linked runtime t s)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32) (atReduction : ReductionAt run s) :
    ∃ trace after next, step runtime source s = .next trace after ∧
      step runtime target t = .next trace next ∧ PairedPeephole linked runtime after next := by
  obtain ⟨row, block, column, cost, moduleAt, rowAt, instructionAt, pc⟩ := atReduction
  obtain ⟨count, chunkStart, paired, boundary, ranPrefix⟩ := aligned
  have noPrefix : count = 0 := by
    rcases boundary with ⟨_, _, equal⟩ | ⟨otherRow, otherBlock, otherColumn, _, otherAt, otherPc, inside, stepAt⟩
    · exact equal
    · let current : Licm.SourcePoint run.original :=
        ⟨row, block, rowAt, column, (List.getElem?_eq_some_iff.mp instructionAt).1.le⟩
      let other : Licm.SourcePoint run.original := ⟨otherRow, otherBlock, otherAt, otherColumn, inside⟩
      have equal : current = other := Licm.SourcePoint.pc_injective (pc.symm.trans otherPc)
      have sameRow : row = otherRow := congrArg Licm.SourcePoint.row equal
      have sameColumn : column = otherColumn := congrArg Licm.SourcePoint.column equal
      have sameBlock : block = otherBlock := congrArg Licm.SourcePoint.block equal
      subst_vars
      rcases stepAt with ⟨_, equal⟩ | ⟨first, rest, chunk, countAt⟩
      · exact equal
      · have singleton := (linked.retained_reductions_code rowAt instructionAt).1
        have same := Option.some.inj (chunk.symm.trans singleton)
        exact countAt.trans (by cases same; rfl)
  subst count
  cases ranPrefix
  exact paired.replay_reductions rowsFit moduleAt rowAt instructionAt pc

/-- At the last operation of a target chunk, the source may skip erased
instructions before matching that operation. The target can then run the
silent prefix of its next chunk. -/
structure PeepholeReplay (linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) where
  verified : ssa.verify.verify_code run.original = ok 0#u8
  codeFit : instructionCount run.original.blocks.val < 2 ^ 32
  tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32
  tableWithin : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length
  rowsFit : run.original.blocks.val.length < 2 ^ 32
  erase : ∀ {t s : State World} {row : U32} {block : ssa.SsaBlock} {index : Nat} {opcode : ssa.SsaInstr},
    PairedPeephole linked runtime s t → s.currentModule = run.original.mod_atom.val →
    run.original.blocks.val[row.val]? = some block →
    s.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + index →
    (coordinates.chunks row.val)[index]? = some [] →
    block.instrs.val[index]? = some opcode → PeepholeErasedOpcode opcode →
    ∃ after, step runtime source s = .next [] after ∧
      after.currentModule = s.currentModule ∧ after.frame.point.pc = s.frame.point.pc + 1 ∧
      PairedPeephole linked runtime after t
  targetPrefix : ∀ {t s count}, PairedPeephole linked runtime s t → PeepholeSourceAtChunk linked runtime s count →
    0 < count → ∃ next, Segment (step runtime target) t count [] next
  continuing : ∀ {t s t' trace}, PeepholeAlignedStep linked runtime t s → ProgramReachable runtime target t →
    ¬ ReductionAt run s → step runtime target t = .next trace t' →
    ∃ n earlier s', 0 < n ∧ Segment (step runtime source) s n earlier s' ∧
      PairedPeephole linked runtime s' t' ∧ eraseRuntimeEvents earlier = eraseRuntimeEvents trace
  finished : ∀ {t s trace final}, PeepholeAlignedStep linked runtime t s → ProgramReachable runtime target t →
    ¬ ReductionAt run s → step runtime target t = .done trace final →
    ∃ n earlier last s', Segment (step runtime source) s n earlier s' ∧
      step runtime source s' = .done last final ∧ eraseRuntimeEvents (earlier ++ last) = eraseRuntimeEvents trace

private def PeepholeReachableAligned
    (linked : LinkedPeephole run coordinates source target external) (runtime : Runtime World) (t s : State World) : Prop :=
  ProgramReachable runtime target t ∧
    ∃ count atChunk, Segment (step runtime source) s count [] atChunk ∧ PeepholeAlignedStep linked runtime t atChunk

private theorem PeepholeReplay.source_prefix {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (paired : PairedPeephole linked runtime s t) :
    ∃ count atChunk prefixLength, Segment (step runtime source) s count [] atChunk ∧
      PairedPeephole linked runtime atChunk t ∧ PeepholeSourceAtChunk linked runtime atChunk prefixLength := by
  have activePair := paired
  obtain ⟨active, _, _, _, _, _⟩ := activePair
  by_cases selected : active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩
  · obtain ⟨process, args, _, history, _, _⟩ := linked.selected_activation active selected
    obtain ⟨_, walked, _⟩ := history.functionRun.reaching
    obtain ⟨point, location, _⟩ := Licm.ReferenceFunctionCode.projects_walk
      linked.original run.built replay.rowsFit walked
    have current : s.currentModule = run.original.mod_atom.val := history.functionRun.inModule
    obtain ⟨count, atChunk, path, pair, moduleAt, following, bounded, ready⟩ :=
      paired.skip_erased_prefix point.atRow point.inRow current location.symm
        (by
          intro state index atErased moduleAt pc empty
          obtain ⟨_, atInstruction, candidate⟩ := coordinates.erased_source_opcode point.atRow empty
          exact replay.erase atErased moduleAt point.atRow pc empty atInstruction candidate)
    rcases ready with terminator | ⟨first, rest, found⟩
    · exact ⟨count, atChunk, 0, path, pair, .inr ⟨_, _, _, moduleAt, point.atRow, following, bounded,
        .inl ⟨terminator, rfl⟩⟩⟩
    · exact ⟨count, atChunk, rest.length, path, pair, .inr ⟨_, _, _, moduleAt, point.atRow, following, bounded,
        .inr ⟨first, rest, found, rfl⟩⟩⟩
  · exact ⟨0, s, 0, .nil _, paired, .inl ⟨active, selected, rfl⟩⟩

private theorem PeepholeReplay.reachable_prefix {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (reached : ProgramReachable runtime target t) (pair : PairedPeephole linked runtime s t) :
    BeforePairedStep (step runtime target) (PeepholeReachableAligned linked runtime)
      (instructionCount run.updated.blocks.val) t s := by
  obtain ⟨beforeCount, atChunk, count, sourcePath, paired, boundary⟩ := replay.source_prefix pair
  cases count with
  | zero => exact ⟨0, t, Nat.zero_le _, .nil _, reached, beforeCount, atChunk, sourcePath,
      0, t, paired, boundary, .nil _⟩
  | succ count =>
    obtain ⟨next, path⟩ := replay.targetPrefix paired boundary (Nat.zero_lt_succ _)
    exact ⟨count + 1, next, boundary.prefix_bound, path, reached.segment path, beforeCount, atChunk, sourcePath,
      count + 1, t, paired, boundary, path⟩

noncomputable def PeepholeReplay.simulation {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) :
    StutteringSimulation (step runtime target) (step runtime source) := by
  refine simulateWithTargetPrefixes (PeepholeReachableAligned linked runtime)
    (instructionCount run.updated.blocks.val) ?_ ?_ ?_
  · intro t s t' trace ready after
    obtain ⟨reached, skipped, atChunk, prefixPath, ready⟩ := ready
    have continuation : ∃ n earlier s', 0 < n ∧ Segment (step runtime source) atChunk n earlier s' ∧
        PairedPeephole linked runtime s' t' ∧ eraseRuntimeEvents earlier = eraseRuntimeEvents trace := by
      classical
      by_cases isReduction : ReductionAt run atChunk
      · obtain ⟨events, s', t'', sourceStep, targetStep, paired⟩ := ready.replay_reduction replay.rowsFit isReduction
        obtain ⟨traceEqual, nextEqual⟩ := TracedStep.next.inj (targetStep.symm.trans after)
        subst events t''
        have path : Segment (step runtime source) atChunk 1 trace s' := by
          simpa only [List.append_nil] using Segment.cons sourceStep (Segment.nil _)
        exact ⟨1, trace, s', by decide, path, paired, rfl⟩
      · exact replay.continuing ready reached isReduction after
    obtain ⟨count, earlier, s', positive, segment, pair, same⟩ := continuation
    exact ⟨skipped + count, earlier, s', by omega, prefixPath.append segment,
      replay.reachable_prefix (.next reached after) pair, same⟩
  · intro t s trace final ready done
    obtain ⟨reached, skipped, atChunk, prefixPath, ready⟩ := ready
    have notReduction : ¬ ReductionAt run atChunk := by
      intro isReduction
      obtain ⟨_, _, _, _, targetStep, _⟩ := ready.replay_reduction replay.rowsFit isReduction
      cases targetStep.symm.trans done
    obtain ⟨count, earlier, last, s', steps, finish, same⟩ := replay.finished ready reached notReduction done
    exact ⟨skipped + count, earlier, last, s', prefixPath.append steps, finish, same⟩
  · intro t s t' trace ready after
    exact (Licm.reference_step_unblocked linked.targetTranslation ready.1 after).elim

/-- Package the replay for the exact linked production result. -/
theorem LinkedPeephole.soundUnder
    (linked : LinkedPeephole run coordinates source target external) {runtime : Runtime World}
    (replay : PeepholeReplay linked runtime) : ProgramPipelineSound runtime source target := by
  refine linkedProgramSoundUnder coordinates.layout linked.targetTranslation linked.reference_tables replay.simulation ?_
  intro call process t s valid after before
  have signatures : funSignatures target.funs = funSignatures source.funs := by
    rw [linked.reference_tables.2.1]
    exact coordinates.layout.closure_signatures _
  have validTarget : call.ValidFor target := by
    simpa only [ExportedCall.ValidFor, signatures] using valid
  change BeforePairedStep (step runtime target) (PeepholeReachableAligned linked runtime)
    (instructionCount run.updated.blocks.val)
    (State.initial t process call.args) (State.initial s process call.args)
  exact replay.reachable_prefix (.entry call process t validTarget after)
    (linked.exported_initial_pair replay.verified replay.codeFit replay.tableFit replay.tableWithin
      call process valid before after)

theorem production_peephole_program_pass
    {contract : ProgramPassContract}
    (executed : opt.fold.peephole input fi initial = ok (output, final))
    (before : CoreToFullSsa.program input external = some source)
    (entries : ReferenceExternalEntries input external)
    (declarations : Dce.checkClosureDeclarations input output = true)
    (lowered : ∀ (run : PeepholeExecution input output fi initial final) (coordinates : PeepholeCoordinates run),
      ∃ target, CoreToFullSsa.program output (coordinates.layout.exports external) = some target)
    (replay : ∀ (run : PeepholeExecution input output fi initial final)
      (coordinates : PeepholeCoordinates run) (target : Program)
      (linked : LinkedPeephole run coordinates source target external) {W : Type} (runtime : Runtime W),
      contract runtime → PeepholeReplay linked runtime) :
    ∃ (exports : Exports) (target : Program) (pass : ProgramPassUnder contract),
      ReferenceExternalEntries output exports ∧ CoreToFullSsa.program output exports = some target ∧
      pass.apply source = target := by
  obtain ⟨run⟩ := peephole_execution executed
  obtain ⟨coordinates⟩ := run.coordinates
  obtain ⟨target, after⟩ := lowered run coordinates
  obtain ⟨linked⟩ := linked_peephole coordinates before after entries declarations
  have sound {W : Type} (runtime : Runtime W) (valid : contract runtime) :
      ProgramPipelineSound runtime source target :=
    linked.soundUnder (replay run coordinates target linked runtime valid)
  exact ⟨coordinates.layout.exports external, target, ProgramPassUnder.forProgram sound,
    linked.external_relocation, after, ProgramPassUnder.forProgram_apply sound⟩

end BeamcProofs.Opt.FullPassSound.Fold
