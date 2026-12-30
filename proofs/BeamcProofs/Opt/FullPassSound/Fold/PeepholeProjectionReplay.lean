import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOriginScope
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProjections
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOriginReads

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program}
  {external : Exports} {coordinates : PeepholeCoordinates run} {runtime : Runtime World}

/-- In the reference lowering domain, a selected constructor has an
actual target write that produces the tuple and preserves the chosen field. -/
theorem LinkedPeephole.OriginInstruction.projection_values
    {linked : LinkedPeephole run coordinates source target external}
    {row : U32} {prefixLength : Nat} {dst field : ssa.ValId} {state : State World}
    {process : Process World} {args : List FullVal} {kind : Projection} {origin : opt.fold.Origin}
    (recorded : linked.OriginInstruction row prefixLength dst origin)
    (selected : kind.selected origin = some field)
    (verified : ssa.verify.verify_code run.updated = ok 0#u8)
    (fits : instructionCount run.updated.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32)
    (history : ReferenceRun linked.updated.cfg runtime target process args state.stack state)
    (available : ReferenceValueInScope linked.updated dst state.frame.point.pc)
    (distinct : dst ≠ replacementId run.resolved field) :
    ∃ constructor value, kind.fieldValue constructor = some value ∧
      (operand linked.original.entry.params.val dst).read state.frame.regs = some constructor ∧
      (operand linked.original.entry.params.val (replacementId run.resolved field)).read state.frame.regs = some value := by
  obtain ⟨originRow, block, column, opcode, rewritten, compiled, description, substituted,
    atRow, atInstruction, _, lowers, _, _⟩ := recorded
  cases description <;> cases kind <;> simp only [Projection.selected, reduceCtorEq] at selected
  case tuple.tuple elements stackAlloc _ index =>
    simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at substituted
    change Std.bind (opt.ir.r_all elements.slice run.resolved) _ = _ at substituted
    rw [bind_eq_ok] at substituted
    obtain ⟨newMembers, walked, remapped⟩ := substituted
    cases Result.ok_injective remapped
    have atField : newMembers.val[index.val]? = some (replacementId run.resolved field) := by
      rw [production_operand_list_replacement walked, List.getElem?_map]
      change Option.map (replacementId run.resolved) elements.val[index.val]? = _
      rw [selected]
      rfl
    have member := List.mem_of_getElem? atField
    have fieldScope := ReferenceFunctionCode.verifier_use_in_scope linked.updated verified fits edgesFit atRow atInstruction
      (by exact member)
    obtain ⟨values, value, selects, tupleRead, fieldRead⟩ := reference_tuple_field_origin
      verified fits atRow atInstruction atField distinct history available fieldScope
    exact ⟨.tuple values, value, selects, by simpa only [linked.entryParams] using tupleRead,
      by simpa only [linked.entryParams] using fieldRead⟩
  all_goals
    simp only [opt.ir.instr_subst_uses, bind_eq_ok] at substituted
    obtain ⟨_, _, _, _, remapped⟩ := substituted
    cases Result.ok_injective remapped
    cases lowers

/-- Replay the source projection erased by the actual constructor-origin
rule. The concrete field value is read through its final target slot. -/
theorem PairedPeephole.replay_erased_projection {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports} {runtime : Runtime World}
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {process : Process World} {args : List FullVal}
    (history : ReferenceRun linked.original.cfg runtime source process args before.stack before)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {kind : Projection} {dst src : ssa.ValId}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (targetVerified : ssa.verify.verify_code run.updated = ok 0#u8)
    (targetCodeFit : instructionCount run.updated.blocks.val < 2 ^ 32)
    (targetEdgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some (kind.instruction dst src))
    (piece : (coordinates.chunks row.val)[column]? = some [])
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (targetReached : ProgramReachable runtime target compared) :
    ∃ after, step runtime source before = .next [] after ∧
      after.currentModule = before.currentModule ∧ after.frame.point.pc = before.frame.point.pc + 1 ∧
      PairedPeephole linked runtime after compared := by
  obtain ⟨_, entry, scanned⟩ := linked.visited_chunk history fits rowAt
    (List.getElem?_eq_some_iff.mp instructionAt).1.le piece pc
  obtain ⟨old, cursor, updated, readAt, visited, rewrite, prefixAt, suffixAt⟩ := scanned.origin
  cases Option.some.inj (readAt.symm.trans instructionAt)
  rw [List.append_nil, ← prefixAt] at suffixAt
  obtain ⟨used, origin, field, representative, remap, read, selected, resolved, assigned⟩ :=
    peephole_erased_projection rewrite suffixAt
  have live : origin ≠ .Unknown := by
    intro unknown
    subst origin
    cases kind <;> cases selected
  have provenance := linked.origin_instruction rowAt entry visited prefixAt read live
  have sourceUse : src ∈ verifierInstructionUses (kind.instruction dst src) := by
    cases kind <;> exact List.mem_cons_self
  have defines : dst ∈ verifierDestinations (kind.instruction dst src) := by
    cases kind <;> exact List.mem_cons_self
  have payload : OriginReadsRegister origin field := by
    cases kind <;> cases origin <;>
      simp_all only [Projection.selected, reduceCtorEq, Option.some.injEq, OriginReadsRegister, or_true, true_or]
    exact List.mem_of_getElem? selected
  obtain ⟨equalRead, fixedField, different, atCursor, distinct, available, _, _, targetHistory⟩ :=
    paired.erased_registers history rowAt instructionAt pc entry visited sourceUse defines
      (production_operand_replacement remap).symm provenance payload verified codeFit fits edgesFit
      targetVerified targetCodeFit targetEdgesFit tableFit targetReached
  have representativeAt : representative = field := fixed_alias_path (peephole_substitution_path resolved) atCursor
  subst representative
  obtain ⟨constructor, value, selects, constructorRead, fieldRead⟩ :=
    provenance.projection_values selected targetVerified targetCodeFit targetEdgesFit targetHistory available distinct
  have operandRead := equalRead.trans constructorRead
  have result := entry.resolved_assignment rowAt instructionAt visited rewrite defines assigned different
    verified codeFit tableFit within fixed
  have removed : replacementId run.resolved dst ≠ dst := by rw [result]; exact Ne.symm different
  have saved : compared.frame.regs (slot linked.original.entry.params.val (replacementId run.resolved dst)) = some value := by
    rw [fixedField] at fieldRead
    rw [result]
    exact fieldRead
  obtain ⟨actual, atCode, lowered⟩ := linked.original.instruction_at rowAt instructionAt
  let body : PrimBlock := ⟨kind.primitive, [operand linked.original.entry.params.val src],
    [slot linked.original.entry.params.val dst], none⟩
  have exactCode : actual = .prim body := by
    cases kind <;> exact (Option.some.inj lowered).symm
  have moduleAt : before.currentModule = run.original.mod_atom.val := history.functionRun.inModule
  have loaded : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body) := by
    rw [moduleAt, pc, atCode, exactCode]
  have destination : verifierDestinations (kind.instruction dst src) = [dst] := by
    cases kind <;> rfl
  exact paired.erase_primitive fits moduleAt rowAt instructionAt destination piece pc loaded
    (args := [constructor]) (by simp [body, operandRead])
    (kind.evaluates selects runtime before.currentModule before.process) rfl removed saved

end BeamcProofs.Opt.FullPassSound.Fold
