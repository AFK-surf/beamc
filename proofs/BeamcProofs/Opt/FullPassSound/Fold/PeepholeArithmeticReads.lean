import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerErasure
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeLiteralOrigin
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOperandOrigins

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

private theorem integer_prefix_keeps (entry : List ssa.ValId)
    (constants : List (ssa.ValId × I64)) {id : ssa.ValId}
    (separate : id ∉ constants.map Prod.fst) (regs : RegFile) :
    (constants.foldl (fun file (dst, number) =>
      file.write (slot entry dst) (.i64 (Int64.ofInt number.val))) regs) (slot entry id) =
      regs (slot entry id) := by
  induction constants generalizing regs with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at separate
    have other : slot entry head.1 ≠ slot entry id := by
      intro same
      exact separate.1 (CoreToFullSsa.slot_injective entry same).symm
    rw [List.foldl_cons, ih separate.2]
    simp [RegFile.write, other]

private theorem integer_prefix_sets (entry : List ssa.ValId)
    (constants : List (ssa.ValId × I64)) {id : ssa.ValId} {number : I64}
    (distinct : (constants.map Prod.fst).Nodup) (assigned : (id, number) ∈ constants) (regs : RegFile) :
    (constants.foldl (fun file (dst, value) =>
      file.write (slot entry dst) (.i64 (Int64.ofInt value.val))) regs) (slot entry id) =
      some (.i64 (Int64.ofInt number.val)) := by
  induction constants generalizing regs with
  | nil => simp at assigned
  | cons head tail ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.foldl_cons]
    rcases List.mem_cons.mp assigned with own | later
    · subst head
      rw [integer_prefix_keeps entry tail distinct.1]
      simp [RegFile.write]
    · exact ih distinct.2 later _

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}
  {runtime : Runtime World}

/-- The same integer is read by the source and the arithmetic's raw
operand after the emitted literal prefix. Both reads follow production origins. -/
theorem PairedPeephole.arithmetic_operand_reads
    {linked : LinkedPeephole run coordinates source target external}
    {sourceState targetState : State World} (paired : PairedPeephole linked runtime sourceState targetState)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {start current : PeepholeRowState} {src raw : ssa.ValId} {constants : List (ssa.ValId × I64)}
    (moduleAt : sourceState.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : sourceState.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (inputRead : src ∈ verifierInstructionUses instruction)
    (origin : PeepholeOperandOrigin current.origins.origins
      (replacementId current.origins.subst.deref src) raw constants)
    (fresh : ∀ item ∈ constants, current.fn.val_types.val.length ≤ item.1.val)
    (distinct : (constants.map Prod.fst).Nodup)
    {regs : RegFile}
    (writes : regs = constants.foldl (fun file (dst, value) =>
      file.write (slot linked.original.entry.params.val dst) (.i64 (Int64.ofInt value.val))) targetState.frame.regs)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (targetVerified : ssa.verify.verify_code run.updated = ok 0#u8)
    (targetCodeFit : instructionCount run.updated.blocks.val < 2 ^ 32)
    (targetEdgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (targetReached : ProgramReachable runtime target targetState) :
    ∃ value : Int64,
      (operand linked.original.entry.params.val src).read sourceState.frame.regs = some (.int value.toInt) ∧
      (operand linked.original.entry.params.val (replacementId run.resolved raw)).read regs = some (.i64 value) := by
  have inside := (List.getElem?_eq_some_iff.mp instructionAt).1
  let params := linked.original.entry.params.val
  cases origin with
  | boxed read =>
    obtain ⟨staged, stagedAt, prefixCode⟩ := entry.output_prefix rowAt visited inside.le
    have recorded := linked.origin_instruction_of_prefix entry visited stagedAt prefixCode read (by intro eq; cases eq)
    obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
    have typesFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
      rw [congrArg ssa.SsaFunction.val_types fields]
      exact tableFit
    have reads : OriginReadsRegister (.Boxed raw) raw := rfl
    obtain ⟨sameRead, sourceScope, targetScope, _, _, targetHistory⟩ :=
      paired.register_origin_use moduleAt rowAt instructionAt pc entry visited inputRead rfl recorded reads
        verified codeFit rowsFit edgesFit typesFit tableFit targetReached
    have separate := recorded.distinct_payload reads targetVerified targetCodeFit targetEdgesFit targetHistory targetScope
    obtain ⟨value, boxedRead, rawRead, _⟩ :=
      recorded.box_values targetVerified targetCodeFit targetEdgesFit targetHistory targetScope separate
    have rankWitness := entry
    obtain ⟨rank, _, _, _, _, _, atRank, _⟩ := rankWitness
    let use : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, inside.le⟩
    have scope : ReferenceValueInScope linked.original
        (replacementId current.origins.subst.deref src) (use.pc run.replacement.referenceBase) := by
      change ReferenceValueInScope linked.original (replacementId current.origins.subst.deref src)
        (blockPc run.original run.replacement.referenceBase row.val + column)
      rwa [← pc]
    have bound := recorded.payload_within_cursor (use := use) reads entry visited atRank scope
      verified codeFit rowsFit edgesFit typesFit
    have fixed := (recorded.payload_at_use (use := use) reads (List.mem_of_getElem? atRank)
      scope verified codeFit rowsFit edgesFit typesFit tableFit).2.1
    have untouched : raw ∉ constants.map Prod.fst := by
      intro changed
      obtain ⟨item, present, same⟩ := List.mem_map.mp changed
      exact Nat.not_lt_of_ge (same ▸ fresh item present) bound
    refine ⟨value, sameRead.trans boxedRead, ?_⟩
    change regs (slot params (replacementId run.resolved raw)) = _
    rw [writes, fixed, integer_prefix_keeps params constants untouched]
    rw [fixed] at rawRead
    exact rawRead
  | @literal number read emitted =>
    obtain ⟨_, _, _, _, _, sourceRead⟩ :=
      paired.small_literal_operand moduleAt rowAt instructionAt pc entry visited inputRead rfl read
        verified codeFit rowsFit edgesFit tableFit
    have sourceTypes := (entry.type_prefixes rowAt visited inside.le).1.length_le
    have fixed : replacementId run.resolved raw = raw :=
      run.fresh_alias_fixed verified codeFit tableFit (sourceTypes.trans (fresh _ emitted))
    have value := Int64.toInt_ofInt_of_le (n := number.val) (by scalar_tac) (by scalar_tac)
    refine ⟨Int64.ofInt number.val, by simpa only [value] using sourceRead, ?_⟩
    change regs (slot params (replacementId run.resolved raw)) = _
    rw [writes, fixed]
    exact integer_prefix_sets params constants distinct emitted _

end BeamcProofs.Opt.FullPassSound.Fold
