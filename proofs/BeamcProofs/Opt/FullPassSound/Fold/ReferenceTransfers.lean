import BeamcProofs.Opt.FullPassSound.Fold.ReferenceFacts
import BeamcProofs.Opt.FullPassSound.Fold.PrimitiveOrigin
import BeamcProofs.Opt.FullPassSound.Fold.BoxTransfer
import BeamcProofs.Opt.FullPassSound.Fold.ComparisonFacts
import BeamcProofs.Opt.FullPassSound.Fold.BranchComparisonValues
import BeamcProofs.Opt.FullPassSound.Fold.LiteralFacts
import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)
open FactsProofs (gamma)

variable {program : Program} {f : ssa.SsaFunction} {base row index : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}
  {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {dst : ssa.ValId} {body : PrimBlock}
  {value : FullVal}

/-- The fact table concerns a specific SSA destination. At a dominated read,
its value came from that primitive's actual successful write. -/
theorem reference_slot_write
    (verified : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block) (atInstruction : block.instrs.val[index]? = some instruction)
    (defines : dst ∈ verifierDestinations instruction)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some (.prim body))
    (output : body.replacements = [slot code.entry.params.val dst])
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    ∃ (before : State World) (initial : Process World) (args : List FullVal) (callers : List Continuation)
      (operands : List FullVal) (process : Process World) (trace : Trace),
      ProgramReachable runtime program before ∧
      ReachableReferenceRun code.cfg runtime program initial args callers before ∧
      before.frame.point.pc = blockPc f base row + index ∧
      body.args.mapM (Operand.read before.frame.regs) = some operands ∧
      body.op.eval runtime before.currentModule before.process operands = .values [value] process trace := by
  obtain ⟨_, id, initial, args, callers, state, same, _, history, scope, read⟩ := realized
  cases UScalar.eq_of_val_eq same
  obtain ⟨before, after, operands, process, trace, previous, reached, pc, reads, eval, _⟩ :=
    reference_primitive_origin code verified fits atRow atInstruction defines compiled output history scope read
  exact ⟨before, initial, args, callers, operands, process, trace, reached, previous, pc, reads, eval⟩

/-- A constant-producing reference operation has exactly the value it
writes, even when the queried slot is read later in a loop iteration. -/
theorem reference_constant_write {constant : FullVal}
    (verified : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block) (atInstruction : block.instrs.val[index]? = some instruction)
    (defines : dst ∈ verifierDestinations instruction)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val instruction code.link =
      some (.prim ⟨.move, [.constant constant], [slot code.entry.params.val dst], none⟩))
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    value = constant := by
  obtain ⟨before, initial, args, callers, operands, process, trace, reached, history, pc, read, done⟩ :=
    reference_slot_write verified fits atRow atInstruction defines compiled rfl realized
  have arguments : operands = [constant] := by
    simpa [Operand.read] using read.symm
  rw [arguments] at done
  have same : ([constant] : List FullVal) = [value] :=
    (PrimOutcome.values.inj done).1
  exact (List.cons.inj same).1.symm

/-- Production boxing, unboxing and comparison transfers use operand
facts in the state of the actual write. The verifier places those reads
within the defining activation. -/
theorem reference_operand_at_write {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact}
    {before : State World} {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {id : ssa.ValId} {fact : witness.ValFact}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block) (atInstruction : block.instrs.val[index]? = some instruction)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some (.prim body))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (reached : ProgramReachable runtime program before)
    (history : ReachableReferenceRun code.cfg runtime program initial args callers before)
    (pc : before.frame.point.pc = blockPc f base row + index)
    (uses : operand code.entry.params.val id ∈ body.args)
    (read : (operand code.entry.params.val id).read before.frame.regs = some value)
    (gets : opt.facts.get table.deref id = ok fact) :
    gamma fact (factValue value) := by
  have scope := code.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits edgesFit atRow atInstruction compiled uses
  rw [← pc] at scope
  exact reference_slot_fact (initial := initial) (args := args) known stored reached history scope read gets


/-- Reference constant transfers are realized at their actual definition
site and use the same immediate encoding checks as production. -/
theorem reference_transfer_const_small {number : I64}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? = some (.ConstSmall dst number))
    (typed : f.val_types.val[dst.val]? = some .Term ∨ f.val_types.val[dst.val]? = some .I64)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    gamma (.SmallInt number number) (factValue value) := by
  obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
  obtain ⟨constant, rfl, known⟩ := const_small_fact typed lowered
  have same := reference_constant_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow atInstruction List.mem_cons_self lowered realized
  exact same.symm ▸ known

theorem reference_transfer_const_atom {atom : U32}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? = some (.ConstAtom dst atom))
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    value = .atom atom.val :=
  reference_constant_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow atInstruction List.mem_cons_self rfl realized

theorem reference_transfer_const_nil
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? = some (.ConstNil dst))
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    value = .nil :=
  reference_constant_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow atInstruction List.mem_cons_self rfl realized

private theorem reference_unary_write {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact}
    {src : ssa.ValId} {op : Prim} {fail : Option Nat}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block) (atInstruction : block.instrs.val[index]? = some instruction)
    (defines : dst ∈ verifierDestinations instruction)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val instruction code.link =
      some (.prim ⟨op, [operand code.entry.params.val src], [slot code.entry.params.val dst], fail⟩))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    ∃ (before : State World) (arg : FullVal) (process : Process World) (trace : Trace),
      ProgramReachable runtime program before ∧
      before.frame.point.pc = blockPc f base row + index ∧
      (operand code.entry.params.val src).read before.frame.regs = some arg ∧
      op.eval runtime before.currentModule before.process [arg] = .values [value] process trace ∧
      ∀ fact, opt.facts.get table.deref src = ok fact → gamma fact (factValue arg) := by
  obtain ⟨before, initial, args, callers, operands, process, trace, reached, history, pc, read, done⟩ :=
    reference_slot_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow atInstruction defines compiled rfl realized
  cases received : (operand code.entry.params.val src).read before.frame.regs with
  | none =>
    simp [received] at read
  | some arg =>
    have arguments : operands = [arg] := by simpa [received] using read.symm
    rw [arguments] at done
    exact ⟨before, arg, process, trace, reached, pc, received, done, fun _ gets =>
      reference_operand_at_write verified fits edgesFit atRow atInstruction compiled known stored
        reached history pc List.mem_cons_self received gets⟩

theorem reference_transfer_box_i64 {src : ssa.ValId} {facts : opt.facts.Facts}
    {table : alloc.vec.Vec witness.ValFact} {fact : witness.ValFact}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? = some (.BoxI64 dst src))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (gets : opt.facts.get table.deref src = ok fact)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    gamma fact (factValue value) := by
  obtain ⟨before, input, process, trace, _, _, _, done, validated⟩ :=
    reference_unary_write verified fits edgesFit atRow atInstruction List.mem_cons_self
      (op := .boxI64) (fail := none) rfl known stored realized
  cases input <;> cases done
  exact validated _ gets

theorem reference_transfer_unbox_i64 {src : ssa.ValId} {exit : ssa.BlockId}
    {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? = some (.UnboxI64 dst src exit))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    (∀ fact, opt.facts.get table.deref src = ok fact → gamma fact (factValue value)) ∧
      ∃ n, factValue value = .int n ∧ fixMin ≤ n ∧ n ≤ fixMax := by
  obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
  simp only [CoreToFullSsa.instr] at lowered
  obtain ⟨fail, computed, returned⟩ := Option.bind_eq_some_iff.mp lowered
  cases Option.some.inj returned
  have compiled : CoreToFullSsa.instr f base code.entry.params.val (.UnboxI64 dst src exit) code.link =
      some (.prim ⟨.unboxI64, [operand code.entry.params.val src], [slot code.entry.params.val dst], fail⟩) := by
    simp only [CoreToFullSsa.instr, computed]
    rfl
  obtain ⟨before, input, process, trace, _, _, _, done, validated⟩ :=
    reference_unary_write verified fits edgesFit atRow atInstruction List.mem_cons_self compiled
      known stored realized
  obtain ⟨same, bounded⟩ :=
    reference_unbox_int_fact runtime before.currentModule before.process done
  exact ⟨fun fact gets => by rw [same]; exact validated fact gets, bounded⟩


/-- The reference writer consumes both operands in order, with facts drawn
from the same reached state and the same production value table. -/
theorem reference_binary_write {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact}
    {lhs rhs : ssa.ValId} {op : Prim} {fail : Option Nat}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block) (atInstruction : block.instrs.val[index]? = some instruction)
    (defines : dst ∈ verifierDestinations instruction)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val instruction code.link =
      some (.prim ⟨op, [operand code.entry.params.val lhs, operand code.entry.params.val rhs],
        [slot code.entry.params.val dst], fail⟩))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    ∃ (before : State World) (a b : FullVal) (process : Process World) (trace : Trace),
      op.eval runtime before.currentModule before.process [a, b] = .values [value] process trace ∧
      (∀ fact, opt.facts.get table.deref lhs = ok fact → gamma fact (factValue a)) ∧
      (∀ fact, opt.facts.get table.deref rhs = ok fact → gamma fact (factValue b)) := by
  obtain ⟨before, initial, args, callers, operands, process, trace, reached, history, pc, read, done⟩ :=
    reference_slot_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow atInstruction defines compiled rfl realized
  cases first : (operand code.entry.params.val lhs).read before.frame.regs with
  | none => simp [first] at read
  | some a =>
    cases second : (operand code.entry.params.val rhs).read before.frame.regs with
    | none => simp [first, second] at read
    | some b =>
      have arguments : operands = [a, b] := by simpa [first, second] using read.symm
      rw [arguments] at done
      refine ⟨before, a, b, process, trace, done, ?_, ?_⟩
      · exact fun _ gets => reference_operand_at_write verified fits edgesFit atRow atInstruction compiled known
          stored reached history pc List.mem_cons_self first gets
      · exact fun _ gets => reference_operand_at_write verified fits edgesFit atRow atInstruction compiled known
          stored reached history pc (List.mem_cons_of_mem _ List.mem_cons_self) second gets

local elab "coreLowering%" helper:ident : term => do
  let namespaceName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore namespaceName (namespaceName.append helper.getId))

/-- The reference literal write uses the actual recursively lowered table
entry, whose CoreSSA literal transfer is already checked. -/
theorem reference_transfer_literal {input : ssa.SsaProgram} {id : U32} {learned : witness.ValFact}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? = some (.ConstLiteral dst id))
    (link : code.link = CoreToFullSsa.programLink (funIndex := none) input)
    (transfer : opt.facts.lit_fact input.literals.deref id = ok learned)
    (tupleFits : ∀ elements, input.literals.val[id.val]? = some (.Tuple elements) →
      elements.val.length < 2 ^ 32)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    gamma learned (factValue value) := by
  obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
  simp only [CoreToFullSsa.instr] at lowered
  cases typed : (coreLowering% valueType) f dst with
  | none =>
    rw [typed] at lowered
    cases lowered
  | some kind =>
    rw [typed] at lowered
    cases kind <;> try solve | cases lowered
    case Term =>
      change (code.link.literal id.val).bind _ = some actual at lowered
      obtain ⟨constant, loaded, _⟩ := Option.bind_eq_some_iff.mp lowered
      have found := loaded
      rw [link] at found
      change ((CoreToFullSsa.literalTable input)[id.val]?).join = some constant at found
      have lookup : (CoreToFullSsa.literalTable input)[id.val]? = some (some constant) := by
        cases h : (CoreToFullSsa.literalTable input)[id.val]? with
        | none => rw [h] at found; cases found
        | some result => rw [h] at found; exact congrArg some found
      have compiled : CoreToFullSsa.instr f base code.entry.params.val (.ConstLiteral dst id) code.link =
          some (.prim ⟨.move, [.constant constant], [slot code.entry.params.val dst], none⟩) := by
        simp only [CoreToFullSsa.instr, typed]
        change (code.link.literal id.val).bind _ = _
        rw [loaded]
        rfl
      have same := reference_constant_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow atInstruction List.mem_cons_self compiled realized
      exact same.symm ▸ (reference_literal_fact lookup transfer tupleFits).1

private theorem comparison_fact_value (equality boxed : Bool) (x y : Int64)
    {before : State World} {value : FullVal} {process : Process World} {trace : Trace}
    (evaluated : (comparisonOp equality boxed).eval runtime before.currentModule before.process
      [.i64 x, .i64 y] = .values [value] process trace) :
    factValue value = factValue (.bool (if equality then x == y else decide (x < y))) := by
  cases equality <;> cases boxed
  all_goals have same := (List.cons.inj (PrimOutcome.values.inj evaluated).1).1
  all_goals rw [← same]
  · rfl
  · by_cases less : x < y <;> simp [factValue, less, atomFalse, atomTrue]
  · rfl
  · cases x == y <;> simp [factValue, atomFalse, atomTrue]

/-- The production comparison fact describes either a raw Bool or its
boxed atom, according to the destination type used by the bridge. -/
theorem reference_transfer_comparison {equality : Bool} {lhs rhs : ssa.ValId}
    {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact}
    {left right learned : witness.ValFact} {test : U8}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? =
      some (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (lookupLeft : opt.facts.get table.deref lhs = ok left)
    (lookupRight : opt.facts.get table.deref rhs = ok right)
    (decided : (if equality then opt.facts.decide_eq left right else opt.facts.decide_lt left right) = ok test)
    (inferred : opt.facts.bool_fact test = ok learned)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    gamma learned (factValue value) := by
  obtain ⟨actual, _, compiled⟩ := code.instruction_at atRow atInstruction
  obtain ⟨boxed, compiledShape⟩ := lower_integer_comparison compiled
  rw [compiledShape] at compiled
  have writes : dst ∈ verifierDestinations (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs) := by
    cases equality <;> exact List.mem_cons_self
  obtain ⟨before, a, b, process, trace, done, readLeft, readRight⟩ :=
    reference_binary_write verified fits edgesFit atRow atInstruction writes compiled known stored realized
  have holdsLeft := readLeft left lookupLeft
  have holdsRight := readRight right lookupRight
  cases equality <;> cases a <;> cases b <;> try solve | cases boxed <;> cases done
  case false.i64.i64 x y =>
    rw [comparison_fact_value false boxed x y done]
    exact integer_lt_fact holdsLeft holdsRight decided inferred
  case true.i64.i64 x y =>
    have equality : (x == y) = decide (x.toInt = y.toInt) := by
      by_cases equal : x = y
      · subst y
        simp
      · have projected : x.toInt ≠ y.toInt := fun h =>
          equal (by simpa only [Int64.ofInt_toInt] using congrArg Int64.ofInt h)
        cases eq : x == y
        · simp only [projected, decide_false]
        · exact False.elim (equal (beq_iff_eq.mp eq))
    rw [comparison_fact_value true boxed x y done]
    simp only [ite_true, equality]
    exact integer_eq_fact holdsLeft holdsRight decided inferred

/-- The generated Float test uses a boxed operand only when its
production input fact is Float. The source frontend gives this operand
type Term, but opt/wf.rs:320 omits the check for generic Prim operands.
CoreToFullSsa does not lower TypeTest(Number). -/
theorem reference_transfer_float_test {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact}
    {dsts arguments : alloc.vec.Vec ssa.ValId} {src : ssa.ValId} {fail : Option ssa.BlockId}
    {claim learned : witness.ValFact} {test : U8}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? = some (.Prim dsts (.TypeTest .Float) arguments fail))
    (output : dsts.val = [dst]) (source : arguments.val = [src])
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (claimAt : opt.facts.get table.deref src = ok claim)
    (transfer : opt.facts.type_test_fact .Float claim = ok test)
    (inferred : opt.facts.bool_fact test = ok learned)
    (boxed : claim = .Float → ∀ (before : State World) arg, ProgramReachable runtime program before →
      before.frame.point.pc = blockPc f base row + index →
      (operand code.entry.params.val src).read before.frame.regs = some arg →
      ∃ bits, arg = .floatBits bits)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    gamma learned (factValue value) := by
  obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
  simp only [CoreToFullSsa.instr, CoreToFullSsa.prim, output, source] at lowered
  change ((coreLowering% continuation) f base fail).bind _ = _ at lowered
  obtain ⟨exit, selected, _⟩ := Option.bind_eq_some_iff.mp lowered
  have compiled : CoreToFullSsa.instr f base code.entry.params.val
      (.Prim dsts (.TypeTest .Float) arguments fail) code.link =
      some (.prim ⟨.isFloat (CoreToFullSsa.boxedFor f dsts.val),
        [operand code.entry.params.val src], [slot code.entry.params.val dst], exit⟩) := by
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.resultRep, output, source, selected]
  have defines : dst ∈ verifierDestinations (.Prim dsts (.TypeTest .Float) arguments fail) := by
    simp [verifierDestinations, output]
  obtain ⟨before, input, process, trace, reached, pc, read, evaluated, valid⟩ :=
    reference_unary_write verified fits edgesFit atRow atInstruction defines compiled known stored realized
  exact float_type_test_fact (valid _ claimAt) (fun h => boxed h before input reached pc read)
    transfer inferred evaluated

end BeamcProofs.Opt.FullPassSound.Fold
