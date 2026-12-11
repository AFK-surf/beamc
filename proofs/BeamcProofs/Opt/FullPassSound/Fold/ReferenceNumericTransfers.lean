import BeamcProofs.Opt.FullPassSound.Fold.ReferenceTransfers
import BeamcProofs.Opt.FullPassSound.Fold.ArithmeticExecution
import BeamcProofs.Opt.FullPassSound.Fold.DivisionExecution
import BeamcProofs.Opt.FullPassSound.Fold.FactMaterialization
import BeamcProofs.Opt.FullPassSound.Fold.FactRanges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open FactsProofs (gamma)

local elab "coreLowering%" helper:ident : term => do
  let namespaceName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore namespaceName (namespaceName.append helper.getId))

local elab "unfoldCoreLowering " helper:ident " at " hyp:ident : tactic => do
  let namespaceName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let declaration := Lean.mkPrivateNameCore namespaceName (namespaceName.append helper.getId)
  Lean.Elab.Tactic.unfoldLocalDecl declaration (← Lean.Elab.Tactic.getFVarId hyp)

variable {program : Program} {f : ssa.SsaFunction} {base row index : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}
  {block : ssa.SsaBlock} {dst lhs rhs : ssa.ValId} {value : FullVal}
  {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact}
  {left right learned : witness.ValFact}

def loweredArithmetic (raw exitFree : Bool) (op : I64Op) : Prim :=
  if raw then (if exitFree then .wrapI64 op else .checkedI64 op) else
    if exitFree then boxedArithmetic op else .fixnumChecked op

theorem loweredArithmetic_wrap {raw exitFree : Bool} {op op' : I64Op}
    (h : loweredArithmetic raw exitFree op = .wrapI64 op') : exitFree = true := by
  cases raw <;> cases exitFree <;> cases op <;> simp_all [loweredArithmetic, boxedArithmetic]

theorem arithmetic_success {op : I64Op} {raw exitFree : Bool} {a b value : FullVal}
    {runtime : Runtime World} {caller : Nat} {before after : Process World} {trace : Trace}
    (eval : (loweredArithmetic raw exitFree op).eval runtime caller before [a, b] = .values [value] after trace) :
    ArithmeticValues op (loweredArithmetic raw exitFree op) [a, b] value ∧ after = before ∧ trace = [] := by
  cases raw with
  | false =>
    cases exitFree with
    | true =>
      change (boxedArithmetic op).eval runtime caller before [a, b] = _ at eval
      change ArithmeticValues op (boxedArithmetic op) [a, b] value ∧ _
      have evaluated := eval
      rw [boxedArithmetic_eq, Prim.eval_boxedPrim] at evaluated
      by_cases ints : ∃ x y, a = .int x ∧ b = .int y
      · obtain ⟨x, y, rfl, rfl⟩ := ints
        change arithOutcome before (some (.int (op.eval x y))) = _ at evaluated
        cases fits : intFits (op.eval x y)
        · simp only [arithOutcome, fits, Bool.false_eq_true, if_false] at evaluated
          cases evaluated
        · rw [arithOutcome_int fits] at evaluated
          cases evaluated
          exact ⟨.boxed _ _ fits, rfl, rfl⟩
      · rw [mixedArithmetic_float ints] at evaluated
        cases mixed : mixedFloat op.floatOp a b with
        | none =>
          rw [mixed] at evaluated
          cases evaluated
        | some result =>
          rw [mixed] at evaluated
          obtain ⟨_, same, values, rfl, rfl⟩ := arithOutcome_values evaluated
          cases same
          cases values
          exact ⟨.mixed _ _ _ ints mixed, rfl, rfl⟩
    | false =>
      change (Prim.fixnumChecked op).eval runtime caller before [a, b] = _ at eval
      change ArithmeticValues op (.fixnumChecked op) [a, b] value ∧ _
      rw [Prim.eval_fixnumChecked] at eval
      cases fast : fixnumArith op a b with
      | none =>
        rw [fast] at eval
        cases eval
      | some result =>
        rw [fast] at eval
        cases eval
        obtain ⟨x, y, rfl, rfl, rfl, fits⟩ := fixnumArith_some fast
        exact ⟨.fixnum x y fits, rfl, rfl⟩
  | true =>
    cases exitFree with
    | true =>
      cases a <;> try solve | cases eval
      case i64 x =>
        cases b <;> try solve | cases eval
        case i64 y =>
          cases eval
          exact ⟨.wrap x y, rfl, rfl⟩
    | false =>
    cases a <;> try solve | cases eval
    case i64 x =>
      cases b <;> try solve | cases eval
      case i64 y =>
        change (if Int64.minValue.toInt ≤ op.eval x.toInt y.toInt ∧
          op.eval x.toInt y.toInt ≤ Int64.maxValue.toInt then
          PrimOutcome.values [.i64 (Int64.ofInt (op.eval x.toInt y.toInt))] before []
          else .failed ⟨.error, .atom atomBadarith, .nil⟩ before []) = _ at eval
        split at eval
        · cases eval
          exact ⟨.raw x y, rfl, rfl⟩
        · cases eval

theorem reference_arithmetic_body {link : CoreToFullSsa.Link} {entry : List ssa.ValId}
    {op : I64Op} {failure : Option ssa.BlockId} {actual : Block}
    (lowered : CoreToFullSsa.instr f base entry (arithmeticInstruction op dst lhs rhs failure) link = some actual) :
    ∃ exit, actual = .prim ⟨loweredArithmetic ((coreLowering% isI64) f dst) failure.isNone op,
      [operand entry lhs, operand entry rhs], [slot entry dst], exit⟩ := by
  have calculation : (coreLowering% arith) f base entry op dst lhs rhs failure = some actual := by
    cases op <;> exact lowered
  change ((coreLowering% continuation) f base failure).bind _ = some actual at calculation
  obtain ⟨exit, _, next⟩ := Option.bind_eq_some_iff.mp calculation
  refine ⟨exit, (Option.some.inj next).symm.trans ?_⟩
  cases op <;> rfl

theorem reference_raw_arithmetic_body {link : CoreToFullSsa.Link} {entry : List ssa.ValId}
    {op : I64Op} {actual : Block} {failure : Option ssa.BlockId}
    (typed : f.val_types.val[dst.val]? = some .I64)
    (lowered : CoreToFullSsa.instr f base entry (arithmeticInstruction op dst lhs rhs failure) link = some actual) :
    ∃ exit, actual = .prim ⟨if failure.isNone then .wrapI64 op else .checkedI64 op,
      [operand entry lhs, operand entry rhs], [slot entry dst], exit⟩ := by
  obtain ⟨exit, shape⟩ := reference_arithmetic_body lowered
  have isRaw : (coreLowering% isI64) f dst = true := by
    change (match f.val_types.val[dst.val]? with | some .I64 => true | _ => false) = _
    rw [typed]
  rw [isRaw] at shape
  exact ⟨exit, shape⟩

/-- An unchecked source instruction lowers to the wrapping raw reference
operation with no local failure continuation. -/
theorem reference_unchecked_raw_body {link : CoreToFullSsa.Link} {entry : List ssa.ValId}
    {op : I64Op} {actual : Block}
    (typed : f.val_types.val[dst.val]? = some .I64)
    (lowered : CoreToFullSsa.instr f base entry (arithmeticInstruction op dst lhs rhs) link = some actual) :
    actual = .prim ⟨.wrapI64 op, [operand entry lhs, operand entry rhs], [slot entry dst], none⟩ := by
  have calculation : (coreLowering% arith) f base entry op dst lhs rhs none = some actual := by
    cases op <;> exact lowered
  unfoldCoreLowering arith at calculation
  have isRaw : (coreLowering% isI64) f dst = true := by
    change (match f.val_types.val[dst.val]? with | some .I64 => true | _ => false) = _
    rw [typed]
  simp only [isRaw, ↓reduceIte] at calculation
  exact (Option.some.inj calculation).symm

/-- The exit-free boxed operation being materialized uses the source boxed
operands and writes the mathematical result. -/
theorem boxed_arithmetic_materialization {link : CoreToFullSsa.Link} {entry : List ssa.ValId}
    {op : I64Op} {body : PrimBlock} {state : State World}
    {a b : Int}
    (compiled : CoreToFullSsa.instr f base entry (arithmeticInstruction op dst lhs rhs none) link =
      some (.prim body))
    (typed : f.val_types.val[dst.val]? = some .Term)
    (readLeft : (operand entry lhs).read state.frame.regs = some (.int a))
    (readRight : (operand entry rhs).read state.frame.regs = some (.int b))
    (fits : intFits (op.eval a b) = true) :
    ∃ args value, body.args.mapM (Operand.read state.frame.regs) = some args ∧
      body.op.eval runtime state.currentModule state.process args = .values [value] state.process [] ∧
      MaterializationRep f dst value := by
  obtain ⟨exit, atBody⟩ := reference_arithmetic_body compiled
  have isBoxed : (coreLowering% isI64) f dst = false := by
    change (match f.val_types.val[dst.val]? with | some .I64 => true | _ => false) = _
    rw [typed]
  rw [isBoxed] at atBody
  cases Block.prim.inj atBody
  exact ⟨[.int a, .int b], .int (op.eval a b), by simp [readLeft, readRight],
    boxed_arithmetic_eval op a b runtime _ _ fits, typed⟩

/-- A checked boxed operation whose overflow the fold cleared stays on the
fixnum fast path: the certified operand facts are fixnum ranges. -/
theorem checked_boxed_arithmetic_materialization {link : CoreToFullSsa.Link} {entry : List ssa.ValId}
    {op : I64Op} {failure : ssa.BlockId} {body : PrimBlock} {state : State World} {a b : Int}
    (compiled : CoreToFullSsa.instr f base entry (arithmeticInstruction op dst lhs rhs (some failure))
      link = some (.prim body))
    (typed : f.val_types.val[dst.val]? = some .Term)
    (readLeft : (operand entry lhs).read state.frame.regs = some (.int a))
    (readRight : (operand entry rhs).read state.frame.regs = some (.int b))
    (certified : opt.facts.arith_proven_small (i64ArithmeticCode op) left right = ok (some learned))
    (formedLeft : FactWellFormed left) (formedRight : FactWellFormed right)
    (leftValid : gamma left (.int a)) (rightValid : gamma right (.int b)) :
    ∃ args value, body.args.mapM (Operand.read state.frame.regs) = some args ∧
      body.op.eval runtime state.currentModule state.process args = .values [value] state.process [] ∧
      MaterializationRep f dst value := by
  obtain ⟨exit, atBody⟩ := reference_arithmetic_body compiled
  have isBoxed : (coreLowering% isI64) f dst = false := by
    change (match f.val_types.val[dst.val]? with | some .I64 => true | _ => false) = _
    rw [typed]
  rw [isBoxed] at atBody
  cases Block.prim.inj atBody
  exact ⟨[.int a, .int b], .int (op.eval a b), by simp [readLeft, readRight],
    fixnum_checked_eval op (fixnum_of_proven_small certified formedLeft formedRight leftValid rightValid)
      runtime _ _, typed⟩

/-- For raw arithmetic the production range proof is needed before the
singleton result fact can be used. A checked primitive may otherwise fail
before it writes any value. -/
theorem raw_arithmetic_materialization {link : CoreToFullSsa.Link} {entry : List ssa.ValId}
    {op : I64Op} {failure : Option ssa.BlockId} {body : PrimBlock} {state : State World}
    {a b : Int64}
    (compiled : CoreToFullSsa.instr f base entry (arithmeticInstruction op dst lhs rhs failure) link =
      some (.prim body))
    (typed : f.val_types.val[dst.val]? = some .I64)
    (readLeft : (operand entry lhs).read state.frame.regs = some (.i64 a))
    (readRight : (operand entry rhs).read state.frame.regs = some (.i64 b))
    (certified : opt.facts.arith_proven_small (i64ArithmeticCode op) left right = ok (some learned))
    (leftValid : gamma left (.int a.toInt)) (rightValid : gamma right (.int b.toInt)) :
    ∃ args value, body.args.mapM (Operand.read state.frame.regs) = some args ∧
      body.op.eval runtime state.currentModule state.process args = .values [value] state.process [] ∧
      MaterializationRep f dst value := by
  obtain ⟨exit, atBody⟩ := reference_raw_arithmetic_body typed compiled
  cases Block.prim.inj atBody
  refine ⟨[.i64 a, .i64 b], .i64 (Int64.ofInt (op.eval a.toInt b.toInt)),
    by simp [readLeft, readRight], ?_, typed⟩
  split
  · exact wrap_i64_eval op a b runtime _ _
  · exact checked_i64_eval_of_facts op a b certified leftValid rightValid runtime _ _

/-- A reachable overflow on raw operands excludes every informative
production transfer fact for that unchecked arithmetic instruction. -/
theorem raw_overflow_produces_no_fact {op : I64Op} {a b : Int64} {caller : Nat}
    {process after : Process World} {raised : Exception} {trace : Trace}
    (failed : Prim.eval runtime caller process (.checkedI64 op) [.i64 a, .i64 b] = .failed raised after trace)
    (leftValid : gamma left (.int a.toInt)) (rightValid : gamma right (.int b.toInt))
    (transfer : opt.facts.arith_fact (i64ArithmeticCode op) left right false = ok learned) :
    learned = .Any := by
  unfold opt.facts.arith_fact at transfer
  rw [BeamcProofs.Ssa.bind_eq_ok] at transfer
  obtain ⟨fact, tested, emitted⟩ := transfer
  cases fact with
  | none => exact (Result.ok_injective emitted).symm
  | some fact =>
    rw [checked_i64_eval_of_facts op a b tested leftValid rightValid runtime caller process] at failed
    cases failed

/-- The range learned at the actual arithmetic definition holds for every
dominated observation of its result. Checked Term uses the approved
fixnum bound on a successful reference write. -/
theorem reference_transfer_arithmetic {op : I64Op} {failure : Option ssa.BlockId} {checkedTerm : Bool}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? = some (arithmeticInstruction op dst lhs rhs failure))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (lookupLeft : opt.facts.get table.deref lhs = ok left)
    (lookupRight : opt.facts.get table.deref rhs = ok right)
    (transfer : opt.facts.arith_fact (i64ArithmeticCode op) left right checkedTerm = ok learned)
    (checked : checkedTerm = true → ∃ z, factValue value = .int z ∧ fixMin ≤ z ∧ z ≤ fixMax)
    (exitFreeUnchecked : failure.isNone = true → checkedTerm = false)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    gamma learned (factValue value) := by
  obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
  obtain ⟨fail, rfl⟩ := reference_arithmetic_body lowered
  have writes : dst ∈ verifierDestinations (arithmeticInstruction op dst lhs rhs failure) := by
    cases op <;> exact List.mem_cons_self
  obtain ⟨before, a, b, process, trace, eval, readLeft, readRight⟩ :=
    reference_binary_write verified fits edgesFit atRow atInstruction writes lowered known stored realized
  obtain ⟨shape, rfl, rfl⟩ := arithmetic_success eval
  exact reference_arithmetic_fact shape eval (readLeft _ lookupLeft) (readRight _ lookupRight) checked transfer
    (fun hw => exitFreeUnchecked (loweredArithmetic_wrap hw))

theorem reference_division_body {link : CoreToFullSsa.Link} {entry : List ssa.ValId}
    {rem : Bool} {failure : ssa.BlockId} {actual : Block}
    (lowered : CoreToFullSsa.instr f base entry
      (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure) link = some actual) :
    ∃ raw exit, actual = .prim ⟨divisionOperation rem raw,
      [operand entry lhs, operand entry rhs], [slot entry dst], exit⟩ := by
  have calculation : (coreLowering% divide) f base entry rem dst lhs rhs failure = some actual := by
    cases rem <;> exact lowered
  cases rem <;> unfoldCoreLowering divide at calculation
  all_goals
    dsimp only at calculation
    split at calculation
  all_goals try solve | cases calculation
  all_goals
    change ((coreLowering% continuation) f base (some failure)).bind _ = some actual at calculation
    obtain ⟨exit, _, next⟩ := Option.bind_eq_some_iff.mp calculation
    first | exact ⟨false, exit, (Option.some.inj next).symm⟩
          | exact ⟨true, exit, (Option.some.inj next).symm⟩

theorem reference_transfer_division {rem : Bool} {failure : ssa.BlockId}
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[index]? =
      some (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (lookupLeft : opt.facts.get table.deref lhs = ok left)
    (lookupRight : opt.facts.get table.deref rhs = ok right)
    (transfer : divisionFact rem left right = ok learned)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    gamma learned (factValue value) ∧ FactWellFormed learned := by
  obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
  obtain ⟨raw, fail, rfl⟩ := reference_division_body lowered
  have writes : dst ∈ verifierDestinations
      (if rem then .IntRem dst lhs rhs failure else .IntDiv dst lhs rhs failure) := by
    cases rem <;> exact List.mem_cons_self
  obtain ⟨before, a, b, process, trace, eval, readLeft, readRight⟩ :=
    reference_binary_write verified fits edgesFit atRow atInstruction writes lowered known stored realized
  exact reference_div_rem_execution (readLeft _ lookupLeft) (readRight _ lookupRight) transfer eval

end BeamcProofs.Opt.FullPassSound.Fold
