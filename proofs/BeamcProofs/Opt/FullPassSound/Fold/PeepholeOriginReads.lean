import BeamcProofs.Opt.FullPassSound.Fold.PrimitiveOrigin

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

private theorem read_argument_at {args : List Operand} {index : Nat} {arg : Operand}
    {regs : RegFile} {values : List FullVal}
    (argument : args[index]? = some arg)
    (reads : args.mapM (Operand.read regs) = some values) :
    ∃ value, arg.read regs = some value ∧ values[index]? = some value := by
  induction args generalizing index values with
  | nil => cases index <;> cases argument
  | cons first tail ih =>
    simp only [List.mapM_cons] at reads
    cases initial : first.read regs with
    | none => simp [initial] at reads
    | some head =>
      cases remaining : tail.mapM (Operand.read regs) with
      | none => simp [initial, remaining] at reads
      | some rest =>
        rw [initial, remaining] at reads
        change some (head :: rest) = some values at reads
        have same := Option.some.inj reads
        subst values
        cases index with
        | zero =>
          have sameOperand := Option.some.inj argument
          subst arg
          exact ⟨head, initial, rfl⟩
        | succ offset =>
          obtain ⟨value, found, selected⟩ := ih argument remaining
          exact ⟨value, found, selected⟩

/-- A primitive relates the value at its dominated use to a selected
original operand at that same use, possibly after other loop iterations. -/
theorem reference_primitive_operand_origin {program : Program} {f : ssa.SsaFunction}
    {base row index operandIndex : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {dst readId : ssa.ValId} {body : PrimBlock} {runtime : Runtime World}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    {related : Option FullVal → Option FullVal → Prop}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (blockAt : f.blocks.val[row]? = some block) (instructionAt : block.instrs.val[index]? = some instruction)
    (written : dst ∈ verifierDestinations instruction)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some (.prim body))
    (input : body.args[operandIndex]? = some (operand code.entry.params.val readId))
    (outputs : body.replacements = [slot code.entry.params.val dst])
    (different : dst ≠ readId)
    (operation : ∀ (before : State World) operands value result resultProcess trace,
      operands[operandIndex]? = some value →
      body.op.eval runtime before.currentModule before.process operands = .values [result] resultProcess trace →
      related (some result) (some value))
    (run : ReferenceRun code.cfg runtime program process args callers state)
    (definitionScope : ReferenceValueInScope code dst state.frame.point.pc)
    (operandScope : ReferenceValueInScope code readId (blockPc f base row + index)) :
    related (state.frame.regs (slot code.entry.params.val dst))
      (state.frame.regs (slot code.entry.params.val readId)) := by
  have inside := (List.getElem?_eq_some_iff.mp instructionAt).1
  let writtenPc := blockPc f base row + (index + 1)
  have afterEntry : base < writtenPc :=
    instruction_continuation_after_base (List.getElem?_eq_some_iff.mp blockAt).1
  have endsAway {pc : Nat} (bypass : PathAvoids (CfgSuccessor code.cfg) writtenPc base pc) :
      pc ≠ writtenPc := by
    induction bypass with
    | refl => exact Nat.ne_of_lt afterEntry
    | tail _ final _ => exact final.2
  have here : DominatesFrom (CfgSuccessor code.cfg) base writtenPc writtenPc :=
    .inr (fun bypass => endsAway bypass rfl)
  obtain ⟨operandPc, atOperand, alwaysBefore⟩ := code.scope_through_continuation blockAt inside operandScope here
  have atDest := ReferenceWriteSite.instruction (base := base) blockAt instructionAt written
  obtain ⟨actualPc, actualWriter, dominates⟩ := definitionScope
  cases actualWriter.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits) atDest
  apply code.relate_reads_after_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits atDest atOperand (Nat.ne_of_gt afterEntry)
    alwaysBefore _ run dominates
  intro initial args callers current history atPc
  obtain ⟨before, writes, earlier, beforeAt, transfer⟩ :=
    ReferenceRun.at_instruction_continuation code blockAt inside history atPc
  obtain ⟨actual, loaded, decoded⟩ := code.instruction_at blockAt instructionAt
  have located : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body) := by
    rw [earlier.functionRun.inModule, beforeAt]
    exact loaded.trans (congrArg some (Option.some.inj (decoded.symm.trans compiled)))
  obtain ⟨events, noHandlers, takes⟩ := transfer.primitive located
  obtain ⟨actualStep, _, sameStack, _⟩ := scopedStep_next.mp takes
  have sequential : current.frame.point.pc = before.frame.point.pc + 1 := by
    rw [atPc, beforeAt, Nat.add_assoc]
  have evaluates : execPrim runtime before body = .next events current := by
    simpa only [step, located, exec] using actualStep
  obtain ⟨operands, result, nextProcess, readOperands, evaluated, updated⟩ :=
    code.sequential_primitive_evaluates blockAt instructionAt compiled beforeAt sequential outputs
      noHandlers sameStack.symm evaluates
  obtain ⟨value, read, selected⟩ := read_argument_at input readOperands
  have physical : before.frame.regs (slot code.entry.params.val readId) = some value := read
  have readSlotsDiffer : slot code.entry.params.val dst ≠ slot code.entry.params.val readId :=
    fun same => different (CoreToFullSsa.slot_injective _ same)
  rw [updated]
  change related (before.frame.regs.write _ result _) (before.frame.regs.write _ result _)
  simpa only [RegFile.write, ite_true, ite_eq_right readSlotsDiffer, physical] using
    operation before operands value result nextProcess events selected evaluated

/-- At a dominated projection, an original constructor's field still
agrees with its original operand register. -/
theorem reference_tuple_field_origin {program : Program} {f : ssa.SsaFunction}
    {base row column index : Nat} {code : ReferenceFunctionCode program f base}
    {runtime : Runtime World} {block : ssa.SsaBlock} {dst field : ssa.ValId}
    {elements : alloc.vec.Vec ssa.ValId} {flag : Bool}
    {state : State World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atConstructor : block.instrs.val[column]? = some (.MakeTuple dst elements flag))
    (atField : elements.val[index]? = some field) (distinct : dst ≠ field)
    (history : ReferenceRun code.cfg runtime program process args callers state)
    (available : ReferenceValueInScope code dst state.frame.point.pc)
    (fieldScope : ReferenceValueInScope code field (blockPc f base row + column)) :
    ∃ values value, values[index]? = some value ∧
      (operand code.entry.params.val dst).read state.frame.regs = some (.tuple values) ∧
      (operand code.entry.params.val field).read state.frame.regs = some value := by
  let operands := elements.val.map (operand code.entry.params.val)
  have atArg : operands[index]? = some (operand code.entry.params.val field) := by
    simp [operands, List.getElem?_map, atField]
  refine reference_primitive_operand_origin (operandIndex := index)
    (body := ⟨.makeTuple, operands, [slot code.entry.params.val dst], none⟩)
    (related := fun tuple operand => ∃ (values : List FullVal) (value : FullVal),
      values[index]? = some value ∧ tuple = some (.tuple values) ∧ operand = some value)
    code verified fits atRow atConstructor List.mem_cons_self rfl atArg rfl distinct
    ?_ history available fieldScope
  intro before values value result after trace read evaluated
  change PrimOutcome.values [.tuple values] before.process [] = .values [result] after trace at evaluated
  cases evaluated
  exact ⟨values, value, read, rfl, rfl⟩

end BeamcProofs.Opt.FullPassSound.Fold
