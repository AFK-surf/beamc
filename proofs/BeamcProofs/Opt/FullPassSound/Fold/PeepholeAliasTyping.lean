import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasScope

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc)

private def aliasResultType : ssa.SsaInstr → Option ssa.ValType
  | .BoxI64 .. | .TupleGet .. | .ConsHead .. | .ConsTail .. | .Prim _ .FloatBox _ _ => some .Term
  | .UnboxI64 .. => some .I64
  | .Prim _ .FloatUnbox _ _ | .Prim _ .FloatFromTerm _ _ => some .F64
  | _ => none

private def originPayloadType : opt.fold.Origin → Option ssa.ValType
  | .Unboxed .. | .Tuple .. | .Cons .. | .FloatUnboxed .. => some .Term
  | .Boxed .. => some .I64
  | .FloatBoxed .. => some .F64
  | _ => none

private def producerOperandType : ssa.SsaInstr → Option ssa.ValType
  | .BoxI64 .. => some .I64
  | .UnboxI64 .. | .MakeTuple .. | .MakeCons .. | .Prim _ .FloatUnbox _ _ => some .Term
  | .Prim _ .FloatBox _ _ => some .F64
  | _ => none

private theorem alias_type_binding {state : opt.fold.PeepholeState}
    {dst rep : ssa.ValId} {instruction : ssa.SsaInstr}
    (selected : PeepholeAliasOriginAt state dst rep instruction) :
    ∃ (id payload : ssa.ValId) (origin : opt.fold.Origin) (type : ssa.ValType),
      opt.fold.origin state.origins.deref id = ok origin ∧ OriginReadsRegister origin payload ∧
      (rep = payload ∨ opt.fold.subst1 state.subst.deref payload = ok rep) ∧
      aliasResultType instruction = some type ∧ originPayloadType origin = some type := by
  cases selected with
  | @box src used remap origin =>
    exact ⟨used, rep, .Unboxed rep, .Term, origin, rfl, .inl rfl, rfl, rfl⟩
  | @unbox src used fail remap origin =>
    exact ⟨used, rep, .Boxed rep, .I64, origin, rfl, .inl rfl, rfl, rfl⟩
  | @float conversion dsts args rewritten fail used destination remap single read =>
    cases conversion
    · exact ⟨used, rep, _, .Term, read, rfl, .inl rfl, rfl, rfl⟩
    · exact ⟨used, rep, _, .F64, read, rfl, .inl rfl, rfl, rfl⟩
    · exact ⟨used, rep, _, .F64, read, rfl, .inl rfl, rfl, rfl⟩
  | @projection kind src used field origin remap observed selected lookup =>
    refine ⟨used, field, origin, .Term, observed, ?_, .inr lookup, ?_, ?_⟩
    · cases kind <;> cases origin <;>
        simp_all only [Projection.selected, reduceCtorEq, Option.some.injEq, OriginReadsRegister,
          or_true, true_or]
      exact List.mem_of_getElem? selected
    · cases kind <;> rfl
    · cases kind <;> cases origin <;>
        simp_all only [Projection.selected, reduceCtorEq, originPayloadType, Option.some.injEq]

private theorem emitted_operand_type {lits : Slice ssa.LitNode} {id : ssa.ValId}
    {origin : opt.fold.Origin} {opcode : ssa.SsaInstr}
    (emitted : EmittedOrigin lits id origin opcode) {type : ssa.ValType}
    (payload : originPayloadType origin = some type) :
    producerOperandType opcode = some type := by
  cases emitted <;> exact payload

private theorem emitted_operand_member {lits : Slice ssa.LitNode} {id payload : ssa.ValId}
    {origin : opt.fold.Origin} {opcode : ssa.SsaInstr}
    (emitted : EmittedOrigin lits id origin opcode) (reads : OriginReadsRegister origin payload) :
    payload ∈ verifierInstructionUses opcode := by
  cases emitted <;>
    simp_all only [OriginReadsRegister, verifierInstructionUses, List.mem_cons, List.not_mem_nil, or_false]

private theorem producer_type_under_substitution {aliases : Slice ssa.ValId}
    {lits : Slice ssa.LitNode} {id : ssa.ValId} {origin : opt.fold.Origin}
    {opcode rewritten : ssa.SsaInstr}
    (emitted : EmittedOrigin lits id origin opcode)
    (substitution : opt.ir.instr_subst_uses opcode aliases = ok rewritten) :
    producerOperandType rewritten = producerOperandType opcode := by
  cases emitted <;>
    simp only [opt.ir.instr_subst_uses, Aeneas.Std.lift, alloc.vec.Vec.deref_mut,
      bind_ok, BeamcProofs.Ssa.bind_eq_ok] at substitution
  all_goals
    repeat' first
      | obtain ⟨_, _, substitution⟩ := substitution
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at substitution
        rw [BeamcProofs.Ssa.bind_eq_ok] at substitution
    cases Result.ok_injective substitution
    rfl

private theorem SnapshotResolves.resolve_path {snapshot resolved : Slice ssa.ValId}
    (preserved : SnapshotResolves resolved (some snapshot))
    {first last : ssa.ValId} (path : AliasPath snapshot first last) :
    replacementId resolved first = replacementId resolved last := by
  induction path with
  | refl => rfl
  | @extend current next _ found reached =>
    have exactRead : replacementId snapshot current = next := by
      change snapshot.val[current.val]?.getD current = next
      rw [found]
      rfl
    have resolves := preserved snapshot rfl current
    rw [exactRead] at resolves
    exact reached.trans resolves.symm

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program}
  {external : Exports} {coordinates : PeepholeCoordinates run}


private def ScannedAliasUsesPayload
    (run : PeepholeExecution input output fi initial final)
    (origin : opt.fold.Origin) (payload : ssa.ValId) : Prop :=
  ∃ (row : U32) (block : ssa.SsaBlock) (column : Nat) (opcode : ssa.SsaInstr)
    (start cursor : PeepholeRowState) (dst rep used : ssa.ValId),
    run.original.blocks.val[row.val]? = some block ∧
    block.instrs.val[column]? = some opcode ∧ PeepholeRowEntry run row start ∧
    PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor ∧
    PeepholeAliasOriginAt cursor.origins dst rep opcode ∧
    opt.fold.origin cursor.origins.origins.deref used = ok origin ∧
    (rep = payload ∨ opt.fold.subst1 cursor.origins.subst.deref payload = ok rep)

/-- Only an actual alias assignment and its retained producer contribute
slot types. Numeric boxes and constructor fields use the production WF
checks. The corresponding checks on generic floating-point primitives
use the same slot contract. -/
structure PeepholeAliasSlotChecks (linked : LinkedPeephole run coordinates source target external) : Prop where
  erasedDestination : ∀ {row : U32} {block : ssa.SsaBlock} {column : Nat} {opcode : ssa.SsaInstr}
    {start cursor : PeepholeRowState} {dst rep : ssa.ValId} {type : ssa.ValType},
    run.original.blocks.val[row.val]? = some block →
    block.instrs.val[column]? = some opcode →
    PeepholeRowEntry run row start →
    PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor →
    PeepholeAliasOriginAt cursor.origins dst rep opcode →
    aliasResultType opcode = some type →
    run.original.val_types.val[dst.val]? = some type
  producerOperand : ∀ {row : U32} {block : ssa.SsaBlock} {position : Nat}
    {emitted opcode : ssa.SsaInstr} {id payload : ssa.ValId} {origin : opt.fold.Origin} {type : ssa.ValType},
    run.updated.blocks.val[row.val]? = some block →
    block.instrs.val[position]? = some opcode →
    EmittedOrigin input.literals.deref id origin emitted →
    OriginReadsRegister origin payload →
    ScannedAliasUsesPayload run origin payload →
    opt.ir.instr_subst_uses emitted run.resolved = ok opcode →
    producerOperandType opcode = some type →
    run.updated.val_types.val[(replacementId run.resolved payload).val]? = some type

/-- Follow a nontrivial resolved alias to the erased destination and
the actual final operand behind its earlier origin. -/
theorem LinkedPeephole.resolved_alias_types
    (linked : LinkedPeephole run coordinates source target external)
    (checks : PeepholeAliasSlotChecks linked)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (id : ssa.ValId) :
    run.updated.val_types.val[id.val]? =
      run.updated.val_types.val[(replacementId run.resolved id).val]? := by
  let rep := replacementId run.resolved id
  change run.updated.val_types.val[id.val]? = run.updated.val_types.val[rep.val]?
  by_cases same : rep = id
  · rw [same]
  have within := run.raw_substitution_within verified codeFit
  have finalFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
    obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
    rwa [congrArg ssa.SsaFunction.val_types fields]
  have fixed := linked.fixed_aliases verified codeFit rowsFit edgesFit finalFit
  have rawAt (value : ssa.ValId) :
      replacementId run.resolved value = replacementId run.rawSubstitution.slice value := by
    rw [run.resolved_of_fixed_aliases tableFit within fixed,
      run.completed_replacement tableFit within]
  have raw : replacementId run.rawSubstitution.slice id = rep := (rawAt id).symm
  have repFixed : replacementId run.resolved rep = rep := by
    rw [rawAt]
    change run.rawSubstitution.val[id.val]?.getD id = rep at raw
    cases found : run.rawSubstitution.val[id.val]? with
    | none =>
      have identity : rep = id := by
        simpa only [found, Option.getD_none] using raw.symm
      exact (same identity).elim
    | some v =>
      have exactValue : v = rep := by
        simpa only [found, Option.getD_some] using raw
      exact exactValue ▸ fixed id.val v found
  obtain ⟨row, block, column, opcode, start, cursor, rowAt, opcodeAt, _, entry, visited, selected⟩ :=
    run.raw_alias_origin verified codeFit raw same
  have inside := (List.getElem?_eq_some_iff.mp opcodeAt).1.le
  obtain ⟨producer, payload, origin, type, observed, used, chosen, oldType, originType⟩ :=
    alias_type_binding selected
  have orig := checks.erasedDestination rowAt opcodeAt entry visited selected oldType
  have sourceType : run.updated.val_types.val[id.val]? = some type := by
    obtain ⟨suffix, extension⟩ := run.function_frame.2.1
    rw [← extension, List.getElem?_append_left (List.getElem?_eq_some_iff.mp orig).1, orig]
  have live : origin ≠ .Unknown := by
    intro unknown
    subst origin
    cases used
  obtain ⟨staged, stagedAt, emitted⟩ := entry.output_prefix rowAt visited inside
  obtain ⟨producerRow, producerBlock, position, emittedOpcode, rewritten, compiled, originAt,
    rewrite, targetRow, targetOpcode, _, _, _, _⟩ :=
    linked.origin_instruction_of_prefix entry visited stagedAt emitted observed live
  have newType := (producer_type_under_substitution originAt rewrite).trans (emitted_operand_type originAt originType)
  have feeds : ScannedAliasUsesPayload run origin payload :=
    ⟨row, block, column.val, opcode, start, cursor, id, rep, producer,
      rowAt, opcodeAt, entry, visited, selected, observed, chosen⟩
  have targetType := checks.producerOperand targetRow targetOpcode originAt used feeds rewrite newType
  have finalLookup : replacementId run.resolved payload = rep := by
    rcases chosen with same | step
    · rw [← same]
      exact repFixed
    · have resolved := entry.snapshot_resolves rowAt visited inside verified codeFit tableFit within fixed
      exact (SnapshotResolves.resolve_path resolved (peephole_substitution_path step)).trans repFixed
  rw [finalLookup] at targetType
  exact sourceType.trans targetType.symm

/-- The cases of production opt/wf which type-check integer conversions
and constructor and projection slots. -/
def PeepholeAliasOpcodeWf (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .BoxI64 dst src => f.val_types.val[dst.val]? = some .Term ∧ f.val_types.val[src.val]? = some .I64
  | .UnboxI64 dst src _ => f.val_types.val[dst.val]? = some .I64 ∧ f.val_types.val[src.val]? = some .Term
  | .MakeTuple _ members _ => ∀ id ∈ members.val, f.val_types.val[id.val]? = some .Term
  | .MakeCons _ head tail => f.val_types.val[head.val]? = some .Term ∧ f.val_types.val[tail.val]? = some .Term
  | .TupleGet dst _ _ | .ConsHead dst _ | .ConsTail dst _ => f.val_types.val[dst.val]? = some .Term
  | .Prim _ .FloatUnbox args _ | .Prim _ .FloatFromTerm args _ =>
      ∀ id ∈ args.val, f.val_types.val[id.val]? = some .Term
  | .Prim _ (.FloatArith .Div) args _ =>
      ∀ id ∈ args.val, f.val_types.val[id.val]? = some .F64
  | _ => True

def PeepholeAliasFunctionWf (f : ssa.SsaFunction) : Prop :=
  ∀ {row position : Nat} {block : ssa.SsaBlock} {opcode : ssa.SsaInstr},
    f.blocks.val[row]? = some block → block.instrs.val[position]? = some opcode →
    PeepholeAliasOpcodeWf f opcode

private def genericPrim : ssa.SsaInstr → Prop
  | .Prim .. => True
  | _ => False

/-- Only generic floating-point primitive slots involved in an actual
round-trip erasure need the checks absent from production opt/wf. -/
structure PeepholeFloatAliasSlots (linked : LinkedPeephole run coordinates source target external) : Prop where
  erasedDestination : ∀ {row : U32} {block : ssa.SsaBlock} {column : Nat} {opcode : ssa.SsaInstr}
    {start cursor : PeepholeRowState} {dst rep : ssa.ValId} {type : ssa.ValType},
    run.original.blocks.val[row.val]? = some block →
    block.instrs.val[column]? = some opcode →
    PeepholeRowEntry run row start →
    PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor →
    PeepholeAliasOriginAt cursor.origins dst rep opcode →
    genericPrim opcode → aliasResultType opcode = some type →
    run.original.val_types.val[dst.val]? = some type
  producerOperand : ∀ {row : U32} {block : ssa.SsaBlock} {position : Nat}
    {emitted opcode : ssa.SsaInstr} {id payload : ssa.ValId} {origin : opt.fold.Origin} {type : ssa.ValType},
    run.updated.blocks.val[row.val]? = some block →
    block.instrs.val[position]? = some opcode →
    EmittedOrigin input.literals.deref id origin emitted →
    OriginReadsRegister origin payload →
    ScannedAliasUsesPayload run origin payload →
    opt.ir.instr_subst_uses emitted run.resolved = ok opcode →
    genericPrim opcode → producerOperandType opcode = some type →
    run.updated.val_types.val[(replacementId run.resolved payload).val]? = some type

theorem PeepholeAliasSlotChecks.of_wf {linked : LinkedPeephole run coordinates source target external}
    (sourceWf : PeepholeAliasFunctionWf run.original) (targetWf : PeepholeAliasFunctionWf run.updated)
    (float : PeepholeFloatAliasSlots linked) : PeepholeAliasSlotChecks linked := by
  constructor
  · intro row block column opcode start cursor dst rep type rowAt opcodeAt entry visited selected resultType
    have wf := sourceWf rowAt opcodeAt
    cases selected
    case box =>
      cases Option.some.inj resultType
      exact wf.1
    case unbox =>
      cases Option.some.inj resultType
      exact wf.1
    case' projection kind src used field origin remap observed selected lookup =>
      cases kind <;> cases Option.some.inj resultType <;> exact wf
    case float =>
      exact float.erasedDestination rowAt opcodeAt entry visited (by constructor <;> assumption) trivial resultType
  · intro row block position emitted opcode id payload origin type rowAt opcodeAt recorded reads feeds maps resultType
    have wf := targetWf rowAt opcodeAt
    have member : replacementId run.resolved payload ∈ verifierInstructionUses opcode := by
      rw [verifier_reads_substitution maps]
      exact List.mem_map_of_mem (emitted_operand_member recorded reads)
    cases opcode
    all_goals try (change (none : Option ssa.ValType) = some type at resultType; cases resultType)
    case BoxI64 dst src =>
      cases Option.some.inj resultType
      have same : replacementId run.resolved payload = src := by simpa only [verifierInstructionUses, List.mem_singleton] using member
      rw [same]
      exact wf.2
    case UnboxI64 dst src fail =>
      cases Option.some.inj resultType
      have same : replacementId run.resolved payload = src := by simpa only [verifierInstructionUses, List.mem_singleton] using member
      rw [same]
      exact wf.2
    case MakeTuple dst operands stackAlloc =>
      cases Option.some.inj resultType
      exact wf _ member
    case MakeCons dst head tail =>
      cases Option.some.inj resultType
      have pair : replacementId run.resolved payload = head ∨ replacementId run.resolved payload = tail := by
        simpa only [verifierInstructionUses, List.mem_cons, List.not_mem_nil, or_false] using member
      rcases pair with headAt | tailAt
      · rw [headAt]
        exact wf.1
      · rw [tailAt]
        exact wf.2
    case Prim =>
      exact float.producerOperand rowAt opcodeAt recorded reads feeds maps trivial resultType

private theorem alias_binding_non_boxed {state : opt.fold.PeepholeState} {dst rep : ssa.ValId}
    {instruction : ssa.SsaInstr} (selected : PeepholeAliasOriginAt state dst rep instruction)
    (notUnbox : ∀ s f, instruction ≠ .UnboxI64 dst s f) :
    ∃ (operand used payload : ssa.ValId) (origin : opt.fold.Origin),
      operand ∈ verifierInstructionUses instruction ∧
      replacementId state.subst.deref operand = used ∧
      opt.fold.origin state.origins.deref used = ok origin ∧ OriginReadsRegister origin payload ∧
      (rep = payload ∨ opt.fold.subst1 state.subst.deref payload = ok rep) ∧
      (∀ r, origin ≠ .Boxed r) := by
  cases selected with
  | @box src used remap origin =>
    exact ⟨src, used, rep, .Unboxed rep, List.mem_cons_self,
      (production_operand_replacement remap).symm, origin, rfl, .inl rfl, fun _ h => by cases h⟩
  | @unbox src used fail remap origin =>
    exact (notUnbox src fail rfl).elim
  | @float conversion dsts args rewritten fail used destination remap single read =>
    have atUse : used ∈ verifierInstructionUses (.Prim dsts conversion.opcode rewritten fail) := by
      simp only [verifierInstructionUses, single, List.mem_cons_self]
    rw [verifier_reads_substitution remap] at atUse
    obtain ⟨operand, member, lookup⟩ := List.mem_map.mp atUse
    refine ⟨operand, used, rep, _, member, lookup, read, ?_, .inl rfl, ?_⟩
    · cases conversion <;> rfl
    · intro _ h; cases conversion <;> cases h
  | @projection kind src used field origin remap observed selected lookup =>
    refine ⟨src, used, field, origin, ?_, (production_operand_replacement remap).symm, observed, ?_, .inr lookup, ?_⟩
    · cases kind <;> exact List.mem_cons_self
    · cases kind <;> cases origin <;>
        simp_all only [Projection.selected, reduceCtorEq, Option.some.injEq, OriginReadsRegister,
          or_true, true_or]
      exact List.mem_of_getElem? selected
    · intro _ h; subst h; cases kind <;> simp [Projection.selected] at selected

private theorem PeepholeChunkAt.origin_preimage_non_boxed {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32} {column : Nat}
    {start : PeepholeRowState} {block : ssa.SsaBlock} {leading chunk : List ssa.SsaInstr}
    {id read : ssa.ValId} {origin : opt.fold.Origin} {opcode : ssa.SsaInstr}
    (site : PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column leading chunk)
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (member : opcode ∈ chunk) (recorded : EmittedOrigin input.literals.deref id origin opcode)
    (reads : OriginReadsRegister origin read) (notBoxed : ∀ r, origin ≠ .Boxed r)
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    ∃ (original : ssa.SsaInstr) (cursor : PeepholeRowState) (operand : ssa.ValId),
      block.instrs.val[column]? = some original ∧
      PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor ∧
      id ∈ verifierDestinations original ∧
      operand ∈ verifierInstructionUses original ∧
      replacementId cursor.origins.subst.deref operand = read := by
  obtain ⟨original, cursor, after, found, visited, ran, previous, output⟩ := site.origin
  have live : chunk ≠ [] := fun absent => List.not_mem_nil (absent ▸ member)
  have notConversion : ¬ PeepholeLiteralOrComparison opcode := by
    cases recorded <;> simp only [OriginReadsRegister] at reads
    all_goals first | exact reads.elim | exact fun h => h
  have notPrefix {constants : List (ssa.ValId × I64)}
      (inConstants : opcode ∈ constants.map (fun (slot, n) => ssa.SsaInstr.ConstSmall slot n)) : False := by
    obtain ⟨⟨slot, n⟩, _, same⟩ := List.mem_map.mp inConstants
    exact notConversion (same ▸ True.intro : PeepholeLiteralOrComparison opcode)
  rcases peephole_chunk_shape ran (previous.symm ▸ output) live with
    ⟨constants, last, shape, same | converted | ⟨d, a, ex, hsub, rfl⟩ | ⟨d, a, ex, hsub, rfl⟩⟩ |
    ⟨op, dst, lhs, rhs, temporary, remap, last⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchunk, _⟩
  · rcases List.mem_append.mp (shape ▸ member) with impossible | lastAt
    · exact (notPrefix impossible).elim
    · have equal := List.mem_singleton.mp lastAt
      subst opcode
      have used := emitted_operand_member recorded reads
      rw [verifier_reads_substitution same] at used
      obtain ⟨operand, used, readAt⟩ := List.mem_map.mp used
      have writes : id ∈ verifierDestinations last := by
        cases recorded <;> simp_all [verifierDestinations]
      exact ⟨original, cursor, operand, found, visited,
        verifier_destinations_substitution same ▸ writes, used, readAt⟩
  · rcases List.mem_append.mp (shape ▸ member) with impossible | lastAt
    · exact (notPrefix impossible).elim
    · exact (notConversion (List.mem_singleton.mp lastAt ▸ converted)).elim
  · rcases List.mem_append.mp (shape ▸ member) with impossible | lastAt
    · exact (notPrefix impossible).elim
    · cases List.mem_singleton.mp lastAt
      have used := emitted_operand_member recorded reads
      change read ∈ verifierInstructionUses (.Prim d .FloatUnbox a (some ex)) at used
      rw [verifier_reads_substitution hsub] at used
      obtain ⟨operand, used, readAt⟩ := List.mem_map.mp used
      have writes : id ∈ verifierDestinations (.Prim d .FloatUnbox a (some ex)) := by
        cases recorded; simp_all [verifierDestinations]
      exact ⟨original, cursor, operand, found, visited,
        verifier_destinations_substitution hsub ▸ writes, used, readAt⟩
  · rcases List.mem_append.mp (shape ▸ member) with impossible | lastAt
    · exact (notPrefix impossible).elim
    · cases List.mem_singleton.mp lastAt
      cases recorded
  · obtain ⟨left, right, sourceShape⟩ := arithmetic_source_of_substitution remap
    obtain ⟨_, constants, rawLeft, rawRight, _, _, _, _, _, _, _, _, _, _, _, _, _, shape⟩ :=
      site.expanded_arithmetic entry rowAt (sourceShape ▸ found) last fits
    rcases List.mem_append.mp (shape ▸ member) with impossible | finalPair
    · exact (notPrefix impossible).elim
    · have atEnd : opcode = arithmeticInstruction op temporary rawLeft rawRight ∨
          opcode = .BoxI64 dst temporary := by simpa using finalPair
      rcases atEnd with operation | box
      · subst opcode; cases op <;> cases recorded
      · subst opcode; cases recorded; exact (notBoxed _ rfl).elim
  · rw [hchunk] at member
    rcases (by simpa using member : opcode = _ ∨ opcode = _) with rfl | rfl
    · cases recorded; cases reads
    · cases recorded

private theorem instruction_precedes_use_here
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    {use : Licm.SourcePoint f} {rank : Nat} (atRank : graph.rpo.val[rank]? = some use.row)
    {id : ssa.ValId} (scope : ReferenceValueInScope code id (use.pc base))
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (rowAt : f.blocks.val[row.val]? = some block)
    (columnAt : block.instrs.val[column]? = some instruction) (writes : id ∈ verifierDestinations instruction) :
    ∃ earlier, graph.rpo.val[earlier]? = some row ∧
      Prod.Lex (· < ·) (· < ·) (earlier, column) (rank, use.column) := by
  obtain ⟨definition, defined, scanned⟩ := reference_scope_rpo_order code built rowsFit atRank scope
  let point : Licm.SourcePoint f := ⟨row, block, rowAt, column + 1, (List.getElem?_eq_some_iff.mp columnAt).1⟩
  have samePc : definition.pc base = point.pc base :=
    defined.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits)
      (ReferenceWriteSite.instruction rowAt columnAt writes)
  have eqPoint : definition = point := Licm.SourcePoint.pc_injective samePc
  rw [eqPoint] at scanned
  rcases scanned with param | ⟨earlier, prior, atEarlier⟩ | ⟨sameRow, before⟩
  · change column + 1 = 0 at param; omega
  · exact ⟨earlier, atEarlier, Prod.Lex.left _ _ prior⟩
  · change row = use.row at sameRow
    change column + 1 ≤ use.column at before
    exact ⟨rank, sameRow.symm ▸ atRank, Prod.Lex.right _ before⟩

theorem PeepholeAliasFunctionWf.non_i64_rep_lt {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports}
    (sourceWf : PeepholeAliasFunctionWf run.original)
    (linked : LinkedPeephole run coordinates source target external)
    (aliasTypes : ∀ id : ssa.ValId, run.updated.val_types.val[id.val]? =
      run.updated.val_types.val[(replacementId run.resolved id).val]?)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative)
    {rank : Nat} {row : U32} {block : ssa.SsaBlock} {col : Nat} {id : ssa.ValId}
    (atRank : run.cfg.rpo.val[rank]? = some row)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (inside : col ≤ block.instrs.val.length)
    (inOrig : id.val < run.original.val_types.val.length)
    (notI64 : run.original.val_types.val[id.val]? ≠ some .I64)
    (scope : ReferenceValueInScope linked.original id (blockPc run.original run.replacement.referenceBase row.val + col)) :
    (replacementId run.rawSubstitution.slice id).val < run.original.val_types.val.length := by
  have typesFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
    rw [congrArg ssa.SsaFunction.val_types (Gvn.production_substitution_frame run.applied).2.1]
    exact tableFit
  have within := run.raw_substitution_within verified codeFit
  have hrep_eq : ∀ x : ssa.ValId, replacementId run.resolved x = replacementId run.rawSubstitution.slice x := by
    intro x
    rw [run.resolved_of_fixed_aliases tableFit within fixed,
      run.completed_replacement tableFit within]
  have hupd_orig : ∀ x : ssa.ValId, x.val < run.original.val_types.val.length →
      run.updated.val_types.val[x.val]? = run.original.val_types.val[x.val]? := by
    intro x hx
    obtain ⟨added, hExt⟩ := run.function_frame.2.1
    rw [← hExt, List.getElem?_append_left hx]
  let valid (pos : Nat × Nat) : Prop :=
    ∀ (use : Licm.SourcePoint run.original) (x : ssa.ValId),
      pos.2 = use.column →
      run.cfg.rpo.val[pos.1]? = some use.row →
      x.val < run.original.val_types.val.length →
      run.original.val_types.val[x.val]? ≠ some .I64 →
      ReferenceValueInScope linked.original x (use.pc run.replacement.referenceBase) →
      (replacementId run.rawSubstitution.slice x).val < run.original.val_types.val.length
  have all (pos : Nat × Nat) : valid pos := by
    induction pos using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction with
    | h pos ih =>
      intro use x colEq atRank hx hnotI64 hscope
      by_cases hsame : replacementId run.rawSubstitution.slice x = x
      · rw [hsame]; exact hx
      · obtain ⟨arow, ablock, acol, ains, astart, abefore, arowAt, acolAt, adef, aentry, avisited, aselected⟩ :=
          run.raw_alias_origin verified codeFit rfl hsame
        have hwf := sourceWf arowAt acolAt
        have hnotUnbox : ∀ s f, ains ≠ .UnboxI64 x s f := by
          intro s f heq; subst heq; exact hnotI64 hwf.1
        obtain ⟨aliasOp, originalRep, payload, origin, hused, hlookup, hobs, hreads, hchosen, hnotBoxed⟩ :=
          alias_binding_non_boxed aselected hnotUnbox
        have hlive : origin ≠ .Unknown := by intro hu; subst hu; exact hreads
        have ainside := (List.getElem?_eq_some_iff.mp acolAt).1
        let aliasUse : Licm.SourcePoint run.original := ⟨arow, ablock, arowAt, acol.val, ainside.le⟩
        obtain ⟨aliasRank, atAliasRank, hApre⟩ :=
          instruction_precedes_use_here linked.original run.built rowsFit verified codeFit atRank hscope
            arowAt acolAt adef
        have hAearlier : Prod.Lex (· < ·) (· < ·) (aliasRank, acol.val) pos := by
          cases pos with
          | mk r c => change c = use.column at colEq; rw [colEq]; exact hApre
        have haliasOpIn := ReferenceFunctionCode.verifier_use_in_scope linked.original verified codeFit edgesFit
          arowAt acolAt hused
        have hrawAliasOp : replacementId run.rawSubstitution.slice aliasOp = originalRep :=
          (aentry.lookup_is_final_of_scope arowAt avisited ainside.le linked.original rowsFit verified codeFit
            aliasOp haliasOpIn).trans (by
              have h := hlookup
              simp only [replacementId, BeamcProofs.Ssa.deref_val] at h
              exact h)
        obtain ⟨staged, stagedAt, emitted⟩ := aentry.output_prefix arowAt avisited ainside.le
        have hrec := linked.origin_instruction_of_prefix aentry avisited stagedAt emitted hobs hlive
        obtain ⟨prow, pblock, pcol, _, _, pop, pstart, prowAt, _, patOff, pdesc, pentry, psite, _⟩ :=
          hrec.source_site (List.mem_of_getElem? atAliasRank)
        obtain ⟨porig, pcursor, operand, patInstr, pvisited, pdef, huse, hpay⟩ :=
          psite.origin_preimage_non_boxed pentry prowAt (List.mem_of_getElem? patOff) pdesc hreads hnotBoxed typesFit
        have horigRepBound := Licm.verified_destination_bounds verified codeFit
          (List.mem_of_getElem? prowAt) (List.mem_of_getElem? patInstr) originalRep pdef
        have horigRepAvail := (linked.raw_representative_at_use verified codeFit rowsFit edgesFit typesFit
          (use := aliasUse) atAliasRank haliasOpIn).2
        rw [hrawAliasOp] at horigRepAvail
        have horigRepScope : ReferenceValueInScope linked.original originalRep (aliasUse.pc run.replacement.referenceBase) := by
          rcases horigRepAvail with hsc | hfresh
          · exact hsc
          · exact (Nat.not_lt_of_ge hfresh horigRepBound).elim
        obtain ⟨prank, atPRank, hPpre⟩ :=
          instruction_precedes_use_here linked.original run.built rowsFit verified codeFit atAliasRank horigRepScope
            prowAt patInstr pdef
        have hPearlier : Prod.Lex (· < ·) (· < ·) (prank, pcol) pos := by
          cases hPpre with
          | left _ _ h1 =>
            cases hAearlier with
            | left _ _ h2 => exact .left _ _ (Nat.lt_trans h1 h2)
            | right _ _ => exact .left _ _ h1
          | right _ h1 =>
            cases hAearlier with
            | left _ _ h2 => exact .left _ _ h2
            | right _ h2 => exact .right _ (Nat.lt_trans h1 h2)
        have hopScope := ReferenceFunctionCode.verifier_use_in_scope linked.original verified codeFit edgesFit
          prowAt patInstr huse
        have hopLt : operand.val < run.original.val_types.val.length := by
          obtain ⟨_, w, _⟩ := hopScope
          exact ReferenceWriteSite.slot_bounded w verified codeFit
        have hpayRaw : replacementId run.rawSubstitution.slice operand = payload :=
          (pentry.lookup_is_final_of_scope prowAt pvisited (List.getElem?_eq_some_iff.mp patInstr).1.le
            linked.original rowsFit verified codeFit operand hopScope).trans (by
              have h := hpay
              simp only [replacementId, BeamcProofs.Ssa.deref_val] at h
              exact h)
        have hrepEq : replacementId run.rawSubstitution.slice operand = replacementId run.rawSubstitution.slice x := by
          rcases hchosen with hsamePay | hstep
          · exact hpayRaw.trans hsamePay.symm
          · have hres := aentry.snapshot_resolves arowAt avisited ainside.le verified codeFit tableFit within fixed
            have h1 := SnapshotResolves.resolve_path hres (peephole_substitution_path hstep)
            rw [hrep_eq, hrep_eq] at h1
            rw [← hpayRaw] at h1
            have hfixed := (linked.raw_representative_at_use verified codeFit rowsFit edgesFit typesFit
              (use := ⟨prow, pblock, prowAt, pcol, (List.getElem?_eq_some_iff.mp patInstr).1.le⟩)
              atPRank hopScope).1
            have hfixedX := (linked.raw_representative_at_use verified codeFit rowsFit edgesFit typesFit
              (use := use) atRank hscope).1
            exact hfixed.symm.trans (h1.trans hfixedX)
        have hopNotI64 : run.original.val_types.val[operand.val]? ≠ some .I64 := by
          rw [← hupd_orig operand hopLt, aliasTypes operand, hrep_eq, hrepEq, ← hrep_eq, ← aliasTypes x, hupd_orig x hx]
          exact hnotI64
        rw [← hrepEq]
        exact ih (prank, pcol) hPearlier
          ⟨prow, pblock, prowAt, pcol, (List.getElem?_eq_some_iff.mp patInstr).1.le⟩
          operand rfl atPRank hopLt hopNotI64 hopScope
  exact all (rank, col) ⟨row, block, rowAt, col, inside⟩ id rfl atRank inOrig notI64 scope

end BeamcProofs.Opt.FullPassSound.Fold
