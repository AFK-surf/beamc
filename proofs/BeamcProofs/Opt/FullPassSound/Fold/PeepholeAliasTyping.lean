import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasScope

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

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

end BeamcProofs.Opt.FullPassSound.Fold
