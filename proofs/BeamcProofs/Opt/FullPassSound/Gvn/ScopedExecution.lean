import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Gvn.Execution

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (blockPc operand slot)
open Compaction (blockOperands)

theorem operand_of_slot {entry : List ssa.ValId} {arg : Operand} {regs : List Operand}
    (member : arg ∈ regs)
    (recognized : ∀ index ∈ regs.flatMap operandSlots, ∃ id : ssa.ValId, index = slot entry id) :
    (∃ id, arg = operand entry id) ∨ arg = .param 0 ∨ ∃ v, arg = .constant v := by
  cases arg with
  | constant v => exact .inr (.inr ⟨v, rfl⟩)
  | param index =>
    cases index with
    | zero => exact .inr (.inl rfl)
    | succ index =>
      have found : index ∈ regs.flatMap operandSlots :=
        List.mem_flatMap.mpr ⟨.param (index + 1), member, by simp [operandSlots]⟩
      obtain ⟨id, atSlot⟩ := recognized _ found
      exact .inl ⟨id, by simp only [operand, atSlot]⟩

theorem vector_index_fits {α : Type} {values : alloc.vec.Vec α} {index : Nat}
    (inside : index < values.val.length) : index < 2 ^ UScalarTy.Usize.numBits := by
  have max : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
    simp [Usize.max, Usize.numBits]
  have valid : index < Usize.max := inside.trans_le values.slice.property
  rw [max] at valid
  omega

theorem ReferenceFunctionCode.instruction_reads_scope {program : Program} {f : ssa.SsaFunction}
    {base row column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {actual : Block}
    (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (rowAt : f.blocks.val[row]? = some block) (columnAt : block.instrs.val[column]? = some instruction)
    (lowered : Extracted.CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some actual)
    {id : ssa.ValId} (member : operand code.entry.params.val id ∈ blockOperands actual) :
    ReferenceValueInScope code id (blockPc f base row + column) := by
  obtain ⟨rowInside, _⟩ := List.getElem?_eq_some_iff.mp rowAt
  obtain ⟨colInside, _⟩ := List.getElem?_eq_some_iff.mp columnAt
  let r : Std.Usize := UScalar.ofNatCore row (vector_index_fits rowInside)
  let c : Std.Usize := UScalar.ofNatCore column (vector_index_fits colInside)
  have rVal : r.val = row := UScalar.ofNatCore_val_eq ..
  have cVal : c.val = column := UScalar.ofNatCore_val_eq ..
  have rInside : r.val < f.blocks.val.length := rVal.symm ▸ rowInside
  have rowAtIndex : f.blocks.val[r.val]? = some block := by rwa [rVal]
  have atRow : f.blocks.val[r.val] = block := (List.getElem?_eq_some_iff.mp rowAtIndex).2
  have cInside : c.val < f.blocks.val[r.val].instrs.val.length := by
    rw [atRow, cVal]
    exact colInside
  have columnAtIndex : f.blocks.val[r.val].instrs.val[c.val]? = some instruction := by rwa [atRow, cVal]
  have atColumn : f.blocks.val[r.val].instrs.val[c.val] = instruction :=
    (List.getElem?_eq_some_iff.mp columnAtIndex).2
  rw [← rVal, ← cVal]
  apply code.keyed_reads_in_scope accepted fits edgesFit r rInside c cInside ?_ member
  rw [atColumn]
  intro values computed index found
  rw [verifierInstructionUses_eq computed]
  rw [lowered_instruction_read_slots lowered] at found
  obtain ⟨read, belongs, equal⟩ := List.mem_map.mp found
  exact ⟨read, belongs, equal.symm⟩

theorem ReferenceFunctionCode.terminator_reads_scope {program : Program} {f : ssa.SsaFunction}
    {base row : Nat} {block : ssa.SsaBlock} {actual : Term}
    (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (rowAt : f.blocks.val[row]? = some block)
    (lowered : Extracted.CoreToFullSsa.term f base code.entry.params.val code.resolve block.term code.link =
      some actual)
    {id : ssa.ValId} (member : operand code.entry.params.val id ∈ controlOperands actual) :
    ReferenceValueInScope code id (blockPc f base row + block.instrs.val.length) := by
  obtain ⟨rowInside, _⟩ := List.getElem?_eq_some_iff.mp rowAt
  let r : Std.Usize := UScalar.ofNatCore row (vector_index_fits rowInside)
  have rVal : r.val = row := UScalar.ofNatCore_val_eq ..
  have rInside : r.val < f.blocks.val.length := rVal.symm ▸ rowInside
  have rowAtIndex : f.blocks.val[r.val]? = some block := by rwa [rVal]
  have atRow : f.blocks.val[r.val] = block := (List.getElem?_eq_some_iff.mp rowAtIndex).2
  obtain ⟨_, _, _, _, _, checked⟩ := accepted.dom
  obtain ⟨values, _, collected, _, _⟩ := (checked r rInside).1
  have read : slot code.entry.params.val id ∈ (controlOperands actual).flatMap operandSlots :=
    List.mem_flatMap.mpr ⟨_, member, by simp [operand, operandSlots]⟩
  have origin := lowered_terminator_read_slots lowered read
  obtain ⟨used, original, slotEq⟩ := List.mem_map.mp origin
  obtain rfl := Extracted.CoreToFullSsa.slot_injective code.entry.params.val slotEq
  have computed := collected
  rw [atRow] at computed
  rw [← verifierTerminatorUses_eq lowered computed] at original
  have scope := code.verified_terminator_writer accepted fits edgesFit r rInside collected original
  change ReferenceValueInScope code used (blockPc f base r.val + f.blocks.val[r.val].instrs.val.length) at scope
  rwa [atRow, rVal] at scope

/-- The selected activation forgets a physical register exactly when its
source definition was removed by production GVN. -/
noncomputable def deletedSlot (f : ssa.SsaFunction) (marks : alloc.vec.Vec (alloc.vec.Vec Bool))
    (entry : List ssa.ValId) (index : Nat) : Bool := by
  classical
  exact decide (∃ value : ssa.ValId, DeletedValue f marks value ∧ slot entry value = index)

theorem deletedSlot_eq_false {f : ssa.SsaFunction} {marks : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {value : ssa.ValId} (entry : List ssa.ValId) (live : ¬ DeletedValue f marks value) :
    deletedSlot f marks entry (slot entry value) = false := by
  classical
  unfold deletedSlot
  apply decide_eq_false
  rintro ⟨other, deleted, same⟩
  exact live ((Extracted.CoreToFullSsa.slot_injective entry same) ▸ deleted)

theorem deletedSlot_eq_true {f : ssa.SsaFunction} {marks : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {value : ssa.ValId} (entry : List ssa.ValId) (deleted : DeletedValue f marks value) :
    deletedSlot f marks entry (slot entry value) = true := by
  classical
  unfold deletedSlot
  exact decide_eq_true ⟨value, deleted, rfl⟩

private theorem selected_read_of_scope {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32} {run : GvnExecution input optimized fi removed}
    {program : Program} {code : ReferenceFunctionCode program run.original run.referenceBase}
    {runtime : Runtime World} {initial : Process World} {arguments : List FullVal}
    {callers : List Continuation} {state : State World}
    {snapshot : Option (Slice ssa.ValId)} {id : ssa.ValId}
    (checked : BeamcProofs.Opt.Preserve.VerifiedFacts run.original)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (reached : ReferenceRun code.cfg runtime program initial arguments callers state)
    (scope : ReferenceValueInScope code id state.frame.point.pc)
    (resolved : ScopedAliases code runtime run.resolved)
    (scanned : ∀ aliases, snapshot = some aliases → ScopedAliases code runtime aliases) :
    (selectedOperandRewrite code.entry.params.val run.resolved snapshot (operand code.entry.params.val id)).read
        (forgetRegisters (deletedSlot run.original run.marks code.entry.params.val) state.frame.regs) =
      (operand code.entry.params.val id).read state.frame.regs := by
  have final {source : ssa.ValId} (valid : ReferenceValueInScope code source state.frame.point.pc) :
      (rewriteReferenceOperand code.entry.params.val run.resolved (operand code.entry.params.val source)).read
          (forgetRegisters (deletedSlot run.original run.marks code.entry.params.val) state.frame.regs) =
        (operand code.entry.params.val source).read state.frame.regs := by
    have retained := deletedSlot_eq_false code.entry.params.val (run.replacement_retained checked fits source)
    calc
      _ = (rewriteReferenceOperand code.entry.params.val run.resolved (operand code.entry.params.val source)).read
          state.frame.regs := by
            rw [rewrite_reference_operand]
            simp only [operand, Operand.read, forgetRegisters, retained, Bool.false_eq_true, ite_false]
      _ = _ := resolved.rewrite_reference_read reached valid
  cases snapshot with
  | none => exact final scope
  | some aliases =>
    have valid := scanned aliases rfl
    change (rewriteReferenceOperand code.entry.params.val run.resolved
        (rewriteReferenceOperand code.entry.params.val aliases (operand code.entry.params.val id))).read _ = _
    rw [rewrite_reference_operand code.entry.params.val aliases id]
    have nextScope := (valid.replacement id).2.inScope _ scope
    exact (final nextScope).trans ((valid.replacement id).2.sameValue reached scope).symm

/-- At a retained instruction, both production substitutions preserve
all reads after the deleted result slots have been forgotten. -/
theorem selected_instruction_reads {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32} {run : GvnExecution input optimized fi removed}
    {program : Program} {code : ReferenceFunctionCode program run.original run.referenceBase}
    {runtime : Runtime World} {initial : Process World} {arguments : List FullVal}
    {callers : List Continuation} {state : State World} {snapshot : Option (Slice ssa.ValId)}
    {row column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {actual : Block}
    (checked : BeamcProofs.Opt.Preserve.VerifiedFacts run.original)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (rowAt : run.original.blocks.val[row]? = some block)
    (columnAt : block.instrs.val[column]? = some instruction)
    (lowered : Extracted.CoreToFullSsa.instr run.original run.referenceBase code.entry.params.val
      instruction code.link = some actual)
    (reached : ReferenceRun code.cfg runtime program initial arguments callers state)
    (located : state.frame.point.pc = blockPc run.original run.referenceBase row + column)
    (resolved : ScopedAliases code runtime run.resolved)
    (scanned : ∀ aliases, snapshot = some aliases → ScopedAliases code runtime aliases)
    {arg : Operand} (member : arg ∈ blockOperands actual) :
    (selectedOperandRewrite code.entry.params.val run.resolved snapshot arg).read
        (forgetRegisters (deletedSlot run.original run.marks code.entry.params.val) state.frame.regs) =
      arg.read state.frame.regs := by
  have slots (index : Nat) (found : index ∈ (blockOperands actual).flatMap operandSlots) :
      ∃ id : ssa.ValId, index = slot code.entry.params.val id := by
    rw [lowered_instruction_read_slots lowered] at found
    obtain ⟨id, _, equal⟩ := List.mem_map.mp found
    exact ⟨id, equal.symm⟩
  rcases operand_of_slot member slots with ⟨id, rfl⟩ | rfl | ⟨v, rfl⟩
  · have scope := code.instruction_reads_scope checked fits edgesFit rowAt columnAt lowered member
    exact selected_read_of_scope checked fits reached (located.symm ▸ scope) resolved scanned
  · cases snapshot <;> rfl
  · cases snapshot <;> rfl

/-- The final production substitution preserves all terminator reads, including
edge arguments, after discarding the redundant result slots. -/
theorem selected_terminator_reads {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32} {run : GvnExecution input optimized fi removed}
    {program : Program} {code : ReferenceFunctionCode program run.original run.referenceBase}
    {runtime : Runtime World} {initial : Process World} {arguments : List FullVal}
    {callers : List Continuation} {state : State World}
    {row : Nat} {block : ssa.SsaBlock} {actual : Term}
    (checked : BeamcProofs.Opt.Preserve.VerifiedFacts run.original)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (rowAt : run.original.blocks.val[row]? = some block)
    (lowered : Extracted.CoreToFullSsa.term run.original run.referenceBase code.entry.params.val
      code.resolve block.term code.link = some actual)
    (reached : ReferenceRun code.cfg runtime program initial arguments callers state)
    (located : state.frame.point.pc = blockPc run.original run.referenceBase row + block.instrs.val.length)
    (resolved : ScopedAliases code runtime run.resolved)
    {arg : Operand} (member : arg ∈ controlOperands actual) :
    (rewriteReferenceOperand code.entry.params.val run.resolved arg).read
        (forgetRegisters (deletedSlot run.original run.marks code.entry.params.val) state.frame.regs) =
      arg.read state.frame.regs := by
  have slots (index : Nat) (found : index ∈ (controlOperands actual).flatMap operandSlots) :
      ∃ id : ssa.ValId, index = slot code.entry.params.val id := by
    obtain ⟨id, _, equal⟩ := List.mem_map.mp (lowered_terminator_read_slots lowered found)
    exact ⟨id, equal.symm⟩
  rcases operand_of_slot member slots with ⟨id, rfl⟩ | rfl | ⟨v, rfl⟩
  · have scope := code.terminator_reads_scope checked fits edgesFit rowAt lowered member
    exact selected_read_of_scope (snapshot := none) checked fits reached (located.symm ▸ scope)
      resolved (fun _ impossible => nomatch impossible)
  · rfl
  · rfl

/-- Every marked instruction is a silent source step whose sole write
is to the actual dropped register. The compacted activation is unchanged. -/
theorem selected_duplicate_step {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32} {run : GvnExecution input optimized fi removed}
    {program : Program} {code : ReferenceFunctionCode program run.original run.referenceBase}
    {runtime : Runtime World} {initial : Process World} {arguments : List FullVal}
    {callers : List Continuation} {state : State World} {row column : Nat}
    (marked : Marked run.marks row column)
    (cached : CachedDeletionMarks code runtime run.marks)
    (reached : ReferenceRun code.cfg runtime program initial arguments callers state)
    (located : state.frame.point.pc = blockPc run.original run.referenceBase row + column) :
    ∃ after, FullSsa.step runtime program state = .next [] after ∧
      ssaLocalStep runtime program state = .next [] after ∧
      after.frame.point.pc = state.frame.point.pc + 1 ∧ after.frame.handlers = state.frame.handlers ∧
      after.stack = state.stack ∧ after.process = state.process ∧
      projectDuplicateFrame run.pcLayout (deletedSlot run.original run.marks code.entry.params.val) after =
        projectDuplicateFrame run.pcLayout (deletedSlot run.original run.marks code.entry.params.val) state := by
  obtain ⟨blocks, markedBlock, patched, entry, dst, rowIndex, colIndex, shapes, _,
    rfl, rfl, atBlock, atInstr, numbered, _⟩ := run.mark_origin marked
  obtain ⟨block, instruction, rowAt, instrAt, _, _, opcode⟩ :=
    scanShape_instruction shapes atBlock atInstr
  have keyTag : (keyOperands instruction).map Prod.fst = some entry.key.op := by
    rw [opcode, (production_key_components numbered).1]
    rfl
  obtain ⟨original, originalAt, lowered⟩ := code.instruction_at rowAt instrAt
  obtain ⟨loweredBody, defined, rfl, _, definedAt, _, dest, _⟩ := lowered_keyed_result keyTag lowered
  obtain ⟨body, actual, representative, fetched, eligible, writes, available⟩ := cached _ _ marked reached located
  have modAtom : state.currentModule = run.original.mod_atom.val := reached.functionRun.inModule
  have sameBody : body = loweredBody := by
    rw [modAtom, located, originalAt] at fetched
    exact Block.prim.inj (Option.some.inj fetched).symm
  subst loweredBody
  have sameSlot : slot code.entry.params.val actual = slot code.entry.params.val defined :=
    List.cons.inj (writes.symm.trans definedAt) |>.1
  have dropped : DeletedValue run.original run.marks actual := by
    refine ⟨_, _, marked, block, instruction, rowAt, instrAt, ?_⟩
    simp only [dest, List.mem_singleton]
    exact Extracted.CoreToFullSsa.slot_injective code.entry.params.val sameSlot
  have notKept : run.keepPc run.referenceBase state.currentModule state.frame.point.pc = false := by
    have colInside := (List.getElem?_eq_some_iff.mp instrAt).1
    rw [modAtom, located, run.keepPc_instruction _ rowAt colInside.le, ite_eq_left colInside]
    exact retainedAt_false_iff.mpr marked
  let after := state.advance.withRegs (restoreAlias state.frame.regs
    (slot code.entry.params.val actual) (slot code.entry.params.val representative))
  have site : DuplicateSite runtime program (run.keepPc run.referenceBase)
      (deletedSlot run.original run.marks code.entry.params.val) state body
      (slot code.entry.params.val actual) (slot code.entry.params.val representative) :=
    ⟨fetched, eligible, writes, available, notKept, deletedSlot_eq_true _ dropped⟩
  refine ⟨after, site.execute.1, ?_, rfl, rfl, rfl, rfl, site.execute.2⟩
  exact scopedStep_next.mpr ⟨site.execute.1, by simp [ssaLocalPoint, fetched, ssaLocalBlock, Spec.FullSsa.Block.isLocal], rfl, rfl⟩

private theorem selected_operand_live {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32} (run : GvnExecution input optimized fi removed)
    (checked : BeamcProofs.Opt.Preserve.VerifiedFacts run.original)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (entry : List ssa.ValId) (snapshot : Option (Slice ssa.ValId))
    {operands : List Operand} {argument : Operand}
    (member : argument ∈ operands)
    (origins : ∀ index ∈ operands.flatMap operandSlots, ∃ id : ssa.ValId, index = slot entry id) :
    ∀ index ∈ operandSlots (selectedOperandRewrite entry run.resolved snapshot argument),
      deletedSlot run.original run.marks entry index = false := by
  rcases operand_of_slot member origins with ⟨id, rfl⟩ | rfl | ⟨value, rfl⟩
  · have final (id : ssa.ValId) :
        ∀ index ∈ operandSlots
          (rewriteReferenceOperand entry run.resolved (operand entry id)),
          deletedSlot run.original run.marks entry index = false := by
      rw [rewrite_reference_operand]
      intro index member
      simp only [operand, operandSlots, List.mem_singleton] at member
      subst index
      exact deletedSlot_eq_false entry (run.replacement_retained checked fits id)
    cases snapshot with
    | none => exact final id
    | some aliases =>
      change ∀ index ∈ operandSlots (rewriteReferenceOperand entry run.resolved
        (rewriteReferenceOperand entry aliases (operand entry id))),
        deletedSlot run.original run.marks entry index = false
      rw [rewrite_reference_operand entry aliases id]
      exact final _
  · cases snapshot <;> simp [selectedOperandRewrite, rewriteReferenceOperand, operandSlots]
  · cases snapshot <;> simp [selectedOperandRewrite, rewriteReferenceOperand, operandSlots]

theorem selected_instruction_operand_live {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32} (run : GvnExecution input optimized fi removed)
    (checked : BeamcProofs.Opt.Preserve.VerifiedFacts run.original)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    {entry : List ssa.ValId} {link : Extracted.CoreToFullSsa.Link} {instruction : ssa.SsaInstr}
    {actual : Block} (lowered : Extracted.CoreToFullSsa.instr run.original run.referenceBase entry
      instruction link = some actual) (snapshot : Option (Slice ssa.ValId))
    {argument : Operand} (member : argument ∈ blockOperands actual) :
    ∀ index ∈ operandSlots (selectedOperandRewrite entry run.resolved snapshot argument),
      deletedSlot run.original run.marks entry index = false := by
  apply selected_operand_live run checked fits entry snapshot member
  intro index used
  rw [lowered_instruction_read_slots lowered] at used
  obtain ⟨id, _, equal⟩ := List.mem_map.mp used
  exact ⟨id, equal.symm⟩

theorem selected_terminator_operand_live {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32} (run : GvnExecution input optimized fi removed)
    (checked : BeamcProofs.Opt.Preserve.VerifiedFacts run.original)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    {entry : List ssa.ValId} {link : Extracted.CoreToFullSsa.Link}
    {resolve : ssa.FuncId → Option Nat} {term : ssa.SsaTerm} {actual : Term}
    (lowered : Extracted.CoreToFullSsa.term run.original run.referenceBase entry resolve term link =
      some actual) {argument : Operand} (member : argument ∈ controlOperands actual) :
    ∀ index ∈ operandSlots (rewriteReferenceOperand entry run.resolved argument),
      deletedSlot run.original run.marks entry index = false := by
  apply selected_operand_live run checked fits entry none member
  intro index used
  obtain ⟨id, _, equal⟩ := List.mem_map.mp (lowered_terminator_read_slots lowered used)
  exact ⟨id, equal.symm⟩

end BeamcProofs.Opt.FullPassSound.Gvn
