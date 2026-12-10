import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOriginScope
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFloat

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program}
  {external : Exports} {coordinates : PeepholeCoordinates run} {runtime : Runtime World}

theorem remap_primitive_args {written arguments : alloc.vec.Vec ssa.ValId}
    {opcode : ssa.PrimOp} {failure : Option ssa.BlockId} {aliases : Slice ssa.ValId} {rewritten : ssa.SsaInstr}
    (substituted : opt.ir.instr_subst_uses (.Prim written opcode arguments failure) aliases = ok rewritten) :
    ∃ newArgs, rewritten = .Prim written opcode newArgs failure ∧
      newArgs.val = arguments.val.map (replacementId aliases) := by
  have walked := substituted
  simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at walked
  change Std.bind (opt.ir.r_all arguments.slice aliases) _ = _ at walked
  rw [bind_eq_ok] at walked
  obtain ⟨newArgs, run, finished⟩ := walked
  cases Result.ok_injective finished
  exact ⟨_, rfl, production_operand_list_replacement run⟩

/-- Both sides of a recorded conversion retain their exact bit pattern
through its target instruction's dominated uses. -/
theorem LinkedPeephole.OriginInstruction.float_values
    {linked : LinkedPeephole run coordinates source target external}
    {row : U32} {prefixLength : Nat} {dst payload : ssa.ValId} {state : State World}
    {process : Process World} {args : List FullVal} (unbox : Bool)
    (recorded : linked.OriginInstruction row prefixLength dst
      (if unbox then .FloatUnboxed payload else .FloatBoxed payload))
    (verified : ssa.verify.verify_code run.updated = ok 0#u8)
    (fits : instructionCount run.updated.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.updated = ok graph → graph.slist.val.length < 2 ^ 32)
    (history : ReferenceRun linked.updated.cfg runtime target process args state.stack state)
    (available : ReferenceValueInScope linked.updated dst state.frame.point.pc)
    (distinct : dst ≠ replacementId run.resolved payload) :
    ∃ bits : UInt64,
      (operand linked.original.entry.params.val dst).read state.frame.regs =
        some (if unbox then .f64 bits else .floatBits bits) ∧
      (operand linked.original.entry.params.val (replacementId run.resolved payload)).read state.frame.regs =
        some (if unbox then .floatBits bits else .f64 bits) := by
  obtain ⟨originRow, block, column, opcode, rewritten, compiled, description, substitute,
    atRow, atInstruction, atCode, lowers, _, _⟩ := recorded
  have shape : ∃ destinations arguments failure,
      opcode = .Prim destinations (if unbox then .FloatUnbox else .FloatBox) arguments failure ∧
      destinations.val = [dst] ∧ arguments.val = [payload] := by
    cases unbox <;> cases description <;> exact ⟨_, _, _, rfl, ‹_›, ‹_›⟩
  obtain ⟨destinations, arguments, failure, rfl, oneDst, oneArg⟩ := shape
  obtain ⟨newArgs, rfl, argsMap⟩ := remap_primitive_args substitute
  rw [oneArg, List.map_singleton] at argsMap
  rw [← linked.entryParams, ← linked.updatedLink] at lowers
  have decoded : ∃ exit, compiled = .prim
      ⟨if unbox then .floatUnbox else .floatBox,
        [operand linked.updated.entry.params.val (replacementId run.resolved payload)],
        [slot linked.updated.entry.params.val dst], exit⟩ := by
    cases unbox <;> simp only [CoreToFullSsa.instr, CoreToFullSsa.prim] at lowers
    all_goals
      obtain ⟨operation, atOperation, lowered⟩ := Option.bind_eq_some_iff.mp lowers
      cases Option.some.inj atOperation
      obtain ⟨exit, _, body⟩ := Option.bind_eq_some_iff.mp lowered
      rw [argsMap, oneDst, List.map_singleton, List.map_singleton] at body
      exact ⟨exit, (Option.some.inj body).symm⟩
  obtain ⟨exit, rfl⟩ := decoded
  have scope := linked.updated.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits edgesFit atRow atInstruction lowers
    List.mem_cons_self
  have values := reference_float_conversion_origin unbox verified fits atRow atInstruction oneDst lowers
    distinct history available scope
  simpa only [linked.entryParams] using values

private def floatConversionValue (unbox : Bool) (bits : UInt64) : FullVal :=
  if unbox then .f64 bits else .floatBits bits

/-- A successful float alias branch replays the source conversion and
keeps the target frame at the instruction following the erased chunk. -/
theorem PairedPeephole.replay_erased_float_conversion
    {linked : LinkedPeephole run coordinates source target external} {runtime : Runtime World}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {process : Process World} {entryArgs : List FullVal}
    (history : Gvn.ReferenceRun linked.original.cfg runtime source process entryArgs before.stack before)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {conversion : FloatConversion}
    {dsts args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId}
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
    (instructionAt : block.instrs.val[column]? = some (.Prim dsts conversion.opcode args fail))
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
  have remapResult := rewrite
  unfold opt.fold.peephole_instr at remapResult
  rw [bind_eq_ok] at remapResult
  obtain ⟨instruction, substituted, _⟩ := remapResult
  obtain ⟨rewritten, rfl, argsMap⟩ := remap_primitive_args substituted
  rw [List.append_nil, ← prefixAt] at suffixAt
  obtain ⟨_, oneDst, oneRewritten, dst, used, original, dstAt, usedAt, read, assigned⟩ :=
    peephole_erased_float_origin substituted rewrite suffixAt
  have widthRewritten : rewritten.val.length = 1 := congrArg UScalar.val oneRewritten
  have widthInput : args.val.length = 1 := by simpa only [argsMap, List.length_map] using widthRewritten
  obtain ⟨src, argsAre⟩ := List.length_eq_one_iff.mp widthInput
  have onlyDst : dsts.val = [dst] := by
    obtain ⟨entryId, singleton⟩ := List.length_eq_one_iff.mp (congrArg UScalar.val oneDst : dsts.val.length = 1)
    rw [singleton] at dstAt
    cases Option.some.inj dstAt
    exact singleton
  have onlyRewritten : rewritten.val = [used] := by
    obtain ⟨entryId, singleton⟩ := List.length_eq_one_iff.mp widthRewritten
    rw [singleton] at usedAt
    cases Option.some.inj usedAt
    exact singleton
  have substitutedRead : replacementId cursor.origins.subst.deref src = used := by
    rw [onlyRewritten, argsAre, List.map_singleton] at argsMap
    exact (List.cons.inj argsMap).1.symm
  have sourceUse : src ∈ verifierInstructionUses (.Prim dsts conversion.opcode args fail) := by
    simp only [verifierInstructionUses, argsAre, List.mem_cons_self]
  have defines : dst ∈ verifierDestinations (.Prim dsts conversion.opcode args fail) := by
    simp only [verifierDestinations, onlyDst, List.mem_cons_self]
  have recorded := linked.origin_instruction rowAt entry visited prefixAt read (by
    cases conversion <;> simp [FloatConversion.origin, FloatConversion.unboxes])
  have payload : OriginReadsRegister (conversion.origin original) original := by cases conversion <;> rfl
  obtain ⟨equalRead, fixedOriginal, different, _, distinct, available, _, _, targetHistory⟩ :=
    paired.erased_registers history rowAt instructionAt pc entry visited sourceUse defines substitutedRead
      recorded payload verified codeFit fits edgesFit targetVerified targetCodeFit targetEdgesFit tableFit targetReached
  have actualOrigin : conversion.origin original =
      (if !conversion.unboxes then .FloatUnboxed original else .FloatBoxed original) := by
    cases conversion <;> rfl
  rw [actualOrigin] at recorded
  obtain ⟨bits, converted, originalRead⟩ := recorded.float_values (!conversion.unboxes)
    targetVerified targetCodeFit targetEdgesFit targetHistory available distinct
  have operandRead : (operand linked.original.entry.params.val src).read before.frame.regs =
      some (floatConversionValue (!conversion.unboxes) bits) := equalRead.trans converted
  have resolved := entry.resolved_assignment rowAt instructionAt visited rewrite defines assigned different
    verified codeFit tableFit within fixed
  have removed : replacementId run.resolved dst ≠ dst := by rw [resolved]; exact Ne.symm different
  have saved : compared.frame.regs (slot linked.original.entry.params.val (replacementId run.resolved dst)) =
      some (floatConversionValue conversion.unboxes bits) := by
    rw [fixedOriginal] at originalRead
    rw [resolved]
    cases conversion <;> exact originalRead
  obtain ⟨actual, atCode, lowered⟩ := linked.original.instruction_at rowAt instructionAt
  let op := conversion.primitive
  have loweredShape : ∃ exit, actual = .prim ⟨op, [operand linked.original.entry.params.val src],
      [slot linked.original.entry.params.val dst], exit⟩ := by
    cases conversion <;> simp only [FloatConversion.opcode, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    all_goals
      obtain ⟨primitive, decoded, next⟩ := Option.bind_eq_some_iff.mp lowered
      cases Option.some.inj decoded
      obtain ⟨exit, _, code⟩ := Option.bind_eq_some_iff.mp next
      rw [argsAre, onlyDst, List.map_singleton, List.map_singleton] at code
      exact ⟨exit, (Option.some.inj code).symm⟩
  obtain ⟨exit, exactCode⟩ := loweredShape
  let body : PrimBlock := ⟨op, [operand linked.original.entry.params.val src],
    [slot linked.original.entry.params.val dst], exit⟩
  have moduleAt : before.currentModule = run.original.mod_atom.val := history.functionRun.inModule
  have loaded : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body) := by
    rw [moduleAt, pc, atCode, exactCode]
  have destinations : Gvn.verifierDestinations (.Prim dsts conversion.opcode args fail) = [dst] := by
    exact onlyDst
  refine paired.erase_primitive fits moduleAt rowAt instructionAt destinations piece pc loaded
    (args := [floatConversionValue (!conversion.unboxes) bits]) (by simp [body, operandRead]) ?_ rfl removed saved
  cases conversion <;> rfl

end BeamcProofs.Opt.FullPassSound.Fold
