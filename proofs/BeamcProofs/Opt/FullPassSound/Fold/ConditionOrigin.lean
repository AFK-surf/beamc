import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution
import BeamcProofs.Opt.FullPassSound.Dce.DefinitionSites
import BeamcProofs.Opt.FullPassSound.Fold.RowPoints
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierGraph
import BeamcProofs.Opt.FullPassSound.Fold.BranchComparisonValues
import BeamcProofs.Opt.FullPassSound.Fold.BranchRelationFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize sidx_ok vidx_ok)
open Gvn (verifierDestinations instructionCount ReferenceValueInScope ReferenceWriteSite verified_unique_destinations)
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (operand slot)

private def ComparisonAt (taken : Bool) (relation : opt.facts.Rel) : ssa.SsaInstr → Prop
  | .CmpEq _ lhs rhs => relation = (if taken then .Eq lhs rhs else .Ne lhs rhs)
  | .CmpLt _ lhs rhs => relation = .Lt lhs rhs taken
  | .Prim _ (.Cmp _) _ _ => True
  | _ => False

/-- A nonempty production relation is tied to the actual instruction
coordinate read from the supplied definition table. -/
theorem condition_relation_origin {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {condition : ssa.ValId} {taken : Bool} {relation : opt.facts.Rel}
    (computed : opt.facts.cond_relation f defs condition taken = ok relation)
    (isRelation : relation ≠ .None) :
    ∃ row column block instruction,
      defs.val[condition.val]? = some (.Instr row column) ∧
      f.blocks.val[row.val]? = some block ∧
      block.instrs.val[column.val]? = some instruction ∧ ComparisonAt taken relation instruction := by
  simp only [opt.facts.cond_relation, lift, bind_ok] at computed
  split at computed
  · exact False.elim (isRelation (Result.ok_injective computed).symm)
  · rw [bind_eq_ok] at computed
    obtain ⟨definition, lookedUp, computed⟩ := computed
    have atDef : defs.val[condition.val]? = some definition := by
      obtain ⟨inside, same⟩ := sidx_ok _ _ _ lookedUp
      have found := List.getElem?_eq_some_iff.mpr ⟨inside, same.symm⟩
      simpa only [cast_usize] using found
    cases definition <;> try exact False.elim (isRelation (Result.ok_injective computed).symm)
    case Instr row column =>
      rw [bind_eq_ok] at computed
      obtain ⟨block, atBlock, computed⟩ := computed
      rw [bind_eq_ok] at computed
      obtain ⟨instruction, atInstruction, computed⟩ := computed
      have present : f.blocks.val[row.val]? = some block := by
        obtain ⟨inside, same⟩ := vidx_ok _ _ _ atBlock
        have found := List.getElem?_eq_some_iff.mpr ⟨inside, same.symm⟩
        simpa only [cast_usize] using found
      have located : block.instrs.val[column.val]? = some instruction := by
        obtain ⟨inside, same⟩ := vidx_ok _ _ _ atInstruction
        have found := List.getElem?_eq_some_iff.mpr ⟨inside, same.symm⟩
        simpa only [cast_usize] using found
      refine ⟨row, column, block, instruction, atDef, present, located, ?_⟩
      cases instruction <;> try exact False.elim (isRelation (Result.ok_injective computed).symm)
      case CmpEq dst lhs rhs =>
        cases taken <;> exact (Result.ok_injective computed).symm
      case CmpLt dst lhs rhs =>
        exact (Result.ok_injective computed).symm
      case Prim dsts op args fail =>
        cases op <;> first | exact trivial | exact False.elim (isRelation (Result.ok_injective computed).symm)

private theorem comparison_at_changes_relation {taken : Bool} {relation : opt.facts.Rel}
    {instruction : ssa.SsaInstr} (hasRelation : ComparisonAt taken relation instruction) :
    IsComparison instruction := by
  cases instruction <;> simp only [ComparisonAt, IsComparison] at hasRelation ⊢
  case Prim dsts op args fail =>
    cases op <;> first | exact True.intro | exact False.elim hasRelation

/-- The real definition table and Fold staging agree about the instruction
that produced a nonempty relation, including its original destination. -/
theorem source_comparison_of_relation {original staged : ssa.SsaFunction}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {condition : ssa.ValId} {taken : Bool} {relation : opt.facts.Rel}
    (verified : ssa.verify.verify_code original = ok 0#u8)
    (rowFit : original.blocks.val.length ≤ 2 ^ 32)
    (codeFit : instructionCount original.blocks.val < 2 ^ 32)
    (definitions : opt.cfg.def_sites original = ok defs)
    (origin : ComparisonOrigins original staged)
    (computed : opt.facts.cond_relation staged defs.deref condition taken = ok relation)
    (isRelation : relation ≠ .None) :
    ∃ (row column : U32) (source : ssa.SsaBlock) (opcode : ssa.SsaInstr),
      original.blocks.val[row.val]? = some source ∧
      source.instrs.val[column.val]? = some opcode ∧
      condition ∈ verifierDestinations opcode ∧ ComparisonAt taken relation opcode := by
  obtain ⟨row, column, block, instruction, atSite, atBlock, atInstruction, compared⟩ :=
    condition_relation_origin computed isRelation
  rw [BeamcProofs.Ssa.deref_val] at atSite
  obtain ⟨graph, checkedDefs, _, _, _, _, numbered, collected, _⟩ :=
    BeamcProofs.Ssa.verify_dom_checks original verified
  obtain ⟨distinct, bounded⟩ :=
    Gvn.collect_defs_layout (Gvn.verifier_definition_nodes_fit numbered codeFit) collected
  obtain ⟨realRow, source, atSource, programSite⟩ :=
    Dce.production_definition_origin distinct bounded definitions atSite (by intro h; cases h)
  rcases programSite with ⟨_, _, impossible⟩ | ⟨realColumn, opcode, atOpcode, writes, position⟩
  · cases impossible
  have rowBound : realRow < 2 ^ 32 := (List.getElem?_eq_some_iff.mp atSource).1.trans_le rowFit
  have sourceBound : source.instrs.val.length ≤ instructionCount original.blocks.val :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨source, List.mem_of_getElem? atSource, rfl⟩)
  have columnBound : realColumn < 2 ^ 32 :=
    ((List.getElem?_eq_some_iff.mp atOpcode).1.trans_le sourceBound).trans codeFit
  have codes := opt.cfg.DefSite.Instr.inj position
  have pointRow := congrArg UScalar.val codes.1
  have pointColumn := congrArg UScalar.val codes.2
  have unsigned (n : Nat) : ((UScalar.ofNatCore (n % 2 ^ UScalarTy.U32.numBits)
      (Nat.mod_lt _ (Nat.two_pow_pos _)) : U32).val) = n % 2 ^ UScalarTy.U32.numBits :=
    UScalar.ofNatCore_val_eq _
  have pointRow := pointRow.trans (unsigned realRow)
  have pointColumn := pointColumn.trans (unsigned realColumn)
  rw [UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt rowBound] at pointRow
  rw [UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt columnBound] at pointColumn
  have scopedRow : staged.blocks.val[(UScalar.cast .Usize row).val]? = some block := by
    simpa only [cast_usize] using atBlock
  obtain ⟨previous, whereBlock, previousCode⟩ := origin scopedRow atInstruction
    (comparison_at_changes_relation compared)
  rw [cast_usize, pointRow] at whereBlock
  have sameSource := Option.some.inj (atSource.symm.trans whereBlock)
  subst previous
  rw [pointColumn] at previousCode
  have oldEq := Option.some.inj (atOpcode.symm.trans previousCode)
  exact ⟨row, column, source, opcode, pointRow.symm ▸ atSource,
    pointColumn.symm ▸ atOpcode, writes, oldEq.symm ▸ compared⟩

private theorem verifier_reads_of_compiled {fn : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {instruction : ssa.SsaInstr} {body : PrimBlock}
    (compiled : CoreToFullSsa.instr fn base entry instruction link = some (.prim body)) :
    Gvn.ReadsVerifierOperands instruction entry body.args := by
  intro arguments reads physical found
  have slots := Gvn.lowered_instruction_read_slots compiled
  change body.args.flatMap operandSlots = _ at slots
  rw [slots, ← Gvn.verifierInstructionUses_eq reads] at found
  obtain ⟨arg, member, same⟩ := List.mem_map.mp found
  exact ⟨arg, member, same.symm⟩

local elab "coreLowering%" helper:ident : term => do
  let namespaceName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore namespaceName (namespaceName.append helper.getId))

/-- The relation used by production pruning is determined by the actual
comparison at the original definition and the operands still in its frame. -/
theorem reference_condition_relation {program : Program} {original staged : ssa.SsaFunction}
    {base : Nat} {defs : alloc.vec.Vec opt.cfg.DefSite} {condition : ssa.ValId}
    {taken : Bool} {relation : opt.facts.Rel} {runtime : Runtime World} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World}
    (code : Gvn.ReferenceFunctionCode program original base)
    (verified : ssa.verify.verify_code original = ok 0#u8)
    (rowFit : original.blocks.val.length ≤ 2 ^ 32)
    (codeFit : instructionCount original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments original = ok g → g.slist.val.length < 2 ^ 32)
    (definitions : opt.cfg.def_sites original = ok defs)
    (origins : ComparisonOrigins original staged)
    (computed : opt.facts.cond_relation staged defs.deref condition taken = ok relation)
    (scope : Gvn.ReferenceValueInScope code condition state.frame.point.pc)
    (history : Gvn.ReferenceRun code.cfg runtime program process args callers state)
    (read : (operand code.entry.params.val condition).read state.frame.regs = some (.bool taken)) :
    BranchRelationHolds code.entry.params.val state.frame.regs relation ∧
      ∀ id ∈ branchRelationOperands relation, ReferenceValueInScope code id state.frame.point.pc := by
  by_cases noRelation : relation = .None
  · subst relation
    exact ⟨trivial, fun _ impossible => (List.not_mem_nil impossible).elim⟩
  obtain ⟨row, column, source, instruction, whereRow, whereInstruction, writes, compares⟩ :=
    source_comparison_of_relation verified rowFit codeFit definitions origins computed noRelation
  obtain ⟨actual, _, compiled⟩ := code.instruction_at whereRow whereInstruction
  have atCondition : state.frame.regs (slot code.entry.params.val condition) = some (.bool taken) := read
  have available {body : PrimBlock}
      (translated : CoreToFullSsa.instr original base code.entry.params.val instruction code.link =
        some (.prim body))
      (destination : body.replacements = [slot code.entry.params.val condition])
      (quiet : body.op.valueNumberable = true) :=
    comparison_at_branch code verified codeFit edgesFit whereRow whereInstruction translated writes
      destination quiet (verifier_reads_of_compiled translated) scope history
  have inScope {body : PrimBlock}
      (translated : CoreToFullSsa.instr original base code.entry.params.val instruction code.link =
        some (.prim body))
      (id : ssa.ValId) (read : operand code.entry.params.val id ∈ body.args) :
      ReferenceValueInScope code id state.frame.point.pc := by
    obtain ⟨writer, stored, dominates⟩ := scope
    have written := ReferenceWriteSite.instruction (base := base) whereRow whereInstruction writes
    have atWriter := stored.unique (verified_unique_destinations verified codeFit) written
    rw [atWriter] at dominates
    exact code.scope_through_continuation whereRow (List.getElem?_eq_some_iff.mp whereInstruction).1
      (code.instruction_reads_scope verified codeFit edgesFit whereRow whereInstruction translated read)
      dominates
  cases instruction <;> simp only [ComparisonAt] at compares
  case CmpEq dst lhs rhs =>
    have target : condition = dst := by
      simpa only [verifierDestinations, List.mem_singleton] using writes
    subst dst
    let equality : PrimBlock := ⟨.cmpI64Eq, [operand code.entry.params.val lhs,
      operand code.entry.params.val rhs], [slot code.entry.params.val condition], none⟩
    have sourceCode := compiled
    change (if (coreLowering% isI64) original lhs && (coreLowering% isI64) original rhs
      then some (.prim equality) else none) = some actual at compiled
    split at compiled
    swap
    · cases compiled
    have translated : CoreToFullSsa.instr original base code.entry.params.val
        (.CmpEq condition lhs rhs) code.link = some (.prim equality) :=
      sourceCode.trans (congrArg some (Option.some.inj compiled).symm)
    obtain ⟨x, y, left, right, result⟩ := cached_comparison_values (equality := true)
      (available translated rfl rfl) atCondition
    rw [compares]
    have operands (id : ssa.ValId) (listed : id ∈ [lhs, rhs]) :
        ReferenceValueInScope code id state.frame.point.pc := by
      apply inScope translated id
      change operand code.entry.params.val id ∈ [operand code.entry.params.val lhs,
        operand code.entry.params.val rhs]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
      exact listed.imp (congrArg (operand code.entry.params.val)) (congrArg (operand code.entry.params.val))
    cases taken
    · exact ⟨⟨x, y, left, right, by simpa using result.symm⟩, operands⟩
    · exact ⟨⟨x, y, left, right, by simpa using result.symm⟩, operands⟩
  case CmpLt dst lhs rhs =>
    have target : condition = dst := by
      simpa only [verifierDestinations, List.mem_singleton] using writes
    subst dst
    let less : PrimBlock := ⟨.cmpI64Lt, [operand code.entry.params.val lhs,
      operand code.entry.params.val rhs], [slot code.entry.params.val condition], none⟩
    have sourceCode := compiled
    change (if (coreLowering% isI64) original lhs && (coreLowering% isI64) original rhs
      then some (.prim less) else none) = some actual at compiled
    split at compiled
    swap
    · cases compiled
    have translated : CoreToFullSsa.instr original base code.entry.params.val
        (.CmpLt condition lhs rhs) code.link = some (.prim less) :=
      sourceCode.trans (congrArg some (Option.some.inj compiled).symm)
    obtain ⟨x, y, left, right, result⟩ := cached_comparison_values (equality := false)
      (available translated rfl rfl) atCondition
    rw [compares]
    have operands (id : ssa.ValId) (listed : id ∈ [lhs, rhs]) :
        ReferenceValueInScope code id state.frame.point.pc := by
      apply inScope translated id
      change operand code.entry.params.val id ∈ [operand code.entry.params.val lhs,
        operand code.entry.params.val rhs]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
      exact listed.imp (congrArg (operand code.entry.params.val)) (congrArg (operand code.entry.params.val))
    cases taken
    · exact ⟨⟨x, y, left, right, by simpa using result.symm⟩, operands⟩
    · exact ⟨⟨x, y, left, right, by simpa using result.symm⟩, operands⟩
  case Prim dsts op operands fail =>
    cases op <;> try exact False.elim compares
    case Cmp operation =>
      change (none : Option Block) = some actual at compiled
      cases compiled

end BeamcProofs.Opt.FullPassSound.Fold
