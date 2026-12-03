import BeamcProofs.Opt.FullPassSound.Fold.CheckedPrimitiveCommit
import BeamcProofs.Opt.FullPassSound.Fold.CheckedBinaryWrites
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceNumericTransfers
import BeamcProofs.Opt.FullPassSound.Fold.ParameterEdges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open FactsCheckProofs (InstrOK getP)
open FactsProofs (gamma)

theorem checked_binary_operands {program : Program} {f : ssa.SsaFunction} {base row index : Nat}
    {code : ReferenceFunctionCode program f base} {block : ssa.SsaBlock} {opcode : ssa.SsaInstr}
    {table : Slice witness.ValFact} {before : State World} {primitive : Prim}
    {args : List FullVal} {lhs rhs : ssa.ValId} {fail : Option Nat} {destinations : List Nat}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block) (atOp : block.instrs.val[index]? = some opcode)
    (positioned : before.frame.point.pc = CoreToFullSsa.blockPc f base row + index)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val opcode code.link =
      some (.prim ⟨primitive, [operand code.entry.params.val lhs, operand code.entry.params.val rhs],
        destinations, fail⟩))
    (known : ScopedFacts code table before.frame.point.pc before.frame.regs)
    (reads : [operand code.entry.params.val lhs, operand code.entry.params.val rhs].mapM
      (Operand.read before.frame.regs) = some args) :
    ∃ a b, args = [a, b] ∧ gamma (getP table.val lhs) (factValue a) ∧
      gamma (getP table.val rhs) (factValue b) := by
  cases observedLeft : (operand code.entry.params.val lhs).read before.frame.regs with
  | none => simp [observedLeft] at reads
  | some a =>
    cases observedRight : (operand code.entry.params.val rhs).read before.frame.regs with
    | none => simp [observedLeft, observedRight] at reads
    | some b =>
      have exactArgs : args = [a, b] := by
        simpa [observedLeft, observedRight] using reads.symm
      have left := code.instruction_reads_scope verified fits edgesFit atRow atOp compiled
        (show operand code.entry.params.val lhs ∈ [operand code.entry.params.val lhs, operand code.entry.params.val rhs]
          from List.mem_cons_self)
      have right := code.instruction_reads_scope verified fits edgesFit atRow atOp compiled
        (show operand code.entry.params.val rhs ∈ [operand code.entry.params.val lhs, operand code.entry.params.val rhs]
          from List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨a, b, exactArgs, known (positioned ▸ left) observedLeft, known (positioned ▸ right) observedRight⟩

private theorem singleton_result_indices {id dst : ssa.ValId} {index : Nat} {value : FullVal}
    {results : List FullVal}
    (destination : ([dst] : List ssa.ValId)[index]? = some id)
    (atValue : results[index]? = some value) (width : results.length = 1) :
    id = dst ∧ results = [value] := by
  have bound := (List.getElem?_eq_some_iff.mp destination).1
  have zero : index = 0 := by simpa using bound
  subst index
  cases Option.some.inj destination
  obtain ⟨actual, single⟩ := List.length_eq_one_iff.mp width
  rw [single] at atValue
  cases Option.some.inj atValue
  exact ⟨rfl, single⟩

/-- An actual comparison commits the fact for the actual raw-I64 inputs,
for both boxed and raw Boolean results. -/
theorem checked_comparison_commit {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {program : Program} {f : ssa.SsaFunction} {base row index : Nat}
    {code : ReferenceFunctionCode program f base} {block : ssa.SsaBlock}
    {before : State World} {runtime : Runtime World} {process : Process World} {trace : Trace}
    {dst lhs rhs id : ssa.ValId} {equality : Bool} {body : PrimBlock}
    {args results : List FullVal} {value : FullVal} {pos : Nat} {table : alloc.vec.Vec witness.ValFact}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atOp : block.instrs.val[index]? = some (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs))
    (pc : before.frame.point.pc = CoreToFullSsa.blockPc f base row + index)
    (checked : InstrOK core fi.val (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true) (tableAt : facts.vals.val[fi.val]? = some table)
    (known : ScopedFacts code table.deref before.frame.point.pc before.frame.regs)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val
      (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs) code.link = some (.prim body))
    (reads : body.args.mapM (Operand.read before.frame.regs) = some args)
    (evaluated : body.op.eval runtime before.currentModule before.process args = .values results process trace)
    (written : body.replacements.length = results.length)
    (destination : ([dst] : List ssa.ValId)[pos]? = some id)
    (atValue : results[pos]? = some value) :
    gamma (getP table.val id) (factValue value) := by
  obtain ⟨boxed, shape⟩ := lower_integer_comparison compiled
  cases Block.prim.inj shape
  obtain ⟨a, b, rfl, left, right⟩ :=
    checked_binary_operands verified fits edgesFit atRow atOp pc compiled known reads
  obtain ⟨rfl, rfl⟩ := singleton_result_indices destination atValue written.symm
  rw [FactsCheckProofs.deref_val] at left right
  exact checked_comparison_result checked accepted tableAt left right evaluated

/-- Read the actual operands of a successful division or remainder and
commit the checked fact for its single result. -/
theorem checked_division_commit {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {program : Program} {f : ssa.SsaFunction} {base row index : Nat}
    {code : ReferenceFunctionCode program f base} {block : ssa.SsaBlock}
    {before : State World} {runtime : Runtime World} {process : Process World} {trace : Trace}
    {dst lhs rhs id : ssa.ValId} {failure : ssa.BlockId} {rem : Bool} {body : PrimBlock}
    {args results : List FullVal} {value : FullVal} {pos : Nat} {table : alloc.vec.Vec witness.ValFact}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atOp : block.instrs.val[index]? = some (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure))
    (pc : before.frame.point.pc = CoreToFullSsa.blockPc f base row + index)
    (checked : InstrOK core fi.val (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true) (tableAt : facts.vals.val[fi.val]? = some table)
    (known : ScopedFacts code table.deref before.frame.point.pc before.frame.regs)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val
      (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure) code.link = some (.prim body))
    (reads : body.args.mapM (Operand.read before.frame.regs) = some args)
    (evaluated : body.op.eval runtime before.currentModule before.process args = .values results process trace)
    (written : body.replacements.length = results.length)
    (destination : ([dst] : List ssa.ValId)[pos]? = some id)
    (atValue : results[pos]? = some value) :
    gamma (getP table.val id) (factValue value) := by
  obtain ⟨raw, exit, shape⟩ := reference_division_body compiled
  cases Block.prim.inj shape
  obtain ⟨a, b, rfl, left, right⟩ :=
    checked_binary_operands verified fits edgesFit atRow atOp pc compiled known reads
  obtain ⟨rfl, rfl⟩ := singleton_result_indices destination atValue written.symm
  rw [FactsCheckProofs.deref_val] at left right
  exact checked_division_result checked accepted tableAt left right evaluated

/-- The arithmetic operand and result checks use the successful
primitive evaluation from the concrete activation. -/
theorem checked_arithmetic_commit {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {program : Program} {f : ssa.SsaFunction} {base row index : Nat}
    {code : ReferenceFunctionCode program f base} {block : ssa.SsaBlock}
    {before : State World} {runtime : Runtime World} {process : Process World} {trace : Trace}
    {dst lhs rhs id : ssa.ValId} {failure : Option ssa.BlockId} {op : I64Op} {body : PrimBlock}
    {args results : List FullVal} {value : FullVal} {pos : Nat} {table : alloc.vec.Vec witness.ValFact}
    (functionAt : core.functions.val[fi.val]? = some f)
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atOp : block.instrs.val[index]? = some (arithmeticInstruction op dst lhs rhs failure))
    (pc : before.frame.point.pc = CoreToFullSsa.blockPc f base row + index)
    (checked : InstrOK core fi.val (arithmeticInstruction op dst lhs rhs failure) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true) (tableAt : facts.vals.val[fi.val]? = some table)
    (known : ScopedFacts code table.deref before.frame.point.pc before.frame.regs)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val
      (arithmeticInstruction op dst lhs rhs failure) code.link = some (.prim body))
    (reads : body.args.mapM (Operand.read before.frame.regs) = some args)
    (evaluated : body.op.eval runtime before.currentModule before.process args = .values results process trace)
    (written : body.replacements.length = results.length)
    (destination : ([dst] : List ssa.ValId)[pos]? = some id)
    (atValue : results[pos]? = some value)
    (bounded : failure.isSome = true → opt.facts.is_term f dst = ok true →
      ∃ z, factValue value = .int z ∧ fixMin ≤ z ∧ z ≤ fixMax) :
    gamma (getP table.val id) (factValue value) := by
  obtain ⟨exit, shape⟩ := reference_arithmetic_body compiled
  cases Block.prim.inj shape
  obtain ⟨a, b, rfl, left, right⟩ :=
    checked_binary_operands verified fits edgesFit atRow atOp pc compiled known reads
  obtain ⟨rfl, rfl⟩ := singleton_result_indices destination atValue written.symm
  rw [FactsCheckProofs.deref_val] at left right
  obtain ⟨arithmetic, rfl, rfl⟩ := arithmetic_success evaluated
  refine checked_arithmetic_result checked accepted tableAt left right arithmetic evaluated ?_
  intro actual atActual hasExit typed
  cases Option.some.inj (atActual.symm.trans functionAt)
  exact bounded hasExit typed

end BeamcProofs.Opt.FullPassSound.Fold
