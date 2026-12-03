import BeamcProofs.Opt.FullPassSound.Fold.Instructions
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules
import BeamcProofs.Opt.FullPassSound.Fold.FactRanges
import BeamcProofs.Opt.FullPassSound.Fold.FactMaterialization

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (operand)
open FactsProofs (gamma)

/-- Keep the operand facts checked by the actual materializer. Raw arithmetic
has a separate result-type test. Only guarded arithmetic can reach the
materializer after the overflow check has been discharged. -/
inductive MaterializationGuard (f : ssa.SsaFunction) (fi : Usize) (facts : opt.facts.Facts) :
    ssa.SsaInstr → Prop
  | box {dst src} : MaterializationGuard f fi facts (.BoxI64 dst src)
  | unbox {dst src exit} : opt.fold.is_int facts fi src = ok true →
      MaterializationGuard f fi facts (.UnboxI64 dst src exit)
  | comparison {dst lhs rhs} (equality : Bool) :
      MaterializationGuard f fi facts (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs)
  | arithmetic {dst lhs rhs} (op : I64Op) :
      f.val_types.val[dst.val]? = some .I64 ∨
        (opt.fold.is_int facts fi lhs = ok true ∧ opt.fold.is_int facts fi rhs = ok true) →
      MaterializationGuard f fi facts (arithmeticInstruction op dst lhs rhs none)

private theorem materialization_arithmetic_test {f : ssa.SsaFunction} {fi : Usize}
    {facts : opt.facts.Facts} {dst lhs rhs found : ssa.ValId} {op : I64Op}
    (tested : (do
      let ty ← opt.fold.ty f dst
      let raw ← match ty with
        | .Term => ok false
        | .I64 => ok true
        | .F64 => ok false
        | .Bool => ok false
        | .RawHeapPtr => ok false
      let enabled ← if raw then ok true else do
        let left ← opt.fold.is_int facts fi lhs
        if left then opt.fold.is_int facts fi rhs else ok false
      ok (some dst, enabled) : Result (Option ssa.ValId × Bool)) = ok (some found, true)) :
    MaterializationGuard f fi facts (arithmeticInstruction op dst lhs rhs none) := by
  rw [bind_eq_ok] at tested
  obtain ⟨ty, selected, tested⟩ := tested
  have atDst : f.val_types.val[dst.val]? = some ty := by
    simp only [opt.fold.ty, lift, bind_ok] at selected
    simpa only [cast_usize] using vector_index.mp selected
  refine .arithmetic op ?_
  cases ty
  case I64 => exact .inl atDst
  all_goals
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, bind_eq_ok] at tested
    obtain ⟨enabled, ⟨allowedLeft, first, second⟩, finish⟩ := tested
    have enabledTrue : enabled = true := (Prod.mk.inj (Result.ok_injective finish)).2
    rw [enabledTrue] at second
    cases allowedLeft
    · cases Result.ok_injective second
    · exact .inr ⟨first, second⟩

/-- Every emitted constant comes from an instruction whose concrete scan
returned an enabled guard. -/
theorem materialization_guard {f : ssa.SsaFunction} {fi : Usize} {facts : opt.facts.Facts}
    {instruction constant : ssa.SsaInstr}
    (materialized : opt.fold.materialize_constant f fi facts instruction = ok (some constant)) :
    MaterializationGuard f fi facts instruction := by
  unfold opt.fold.materialize_constant at materialized
  rw [bind_eq_ok] at materialized
  obtain ⟨⟨destination, enabled⟩, checked, produced⟩ := materialized
  cases enabled
  · cases Result.ok_injective produced
  cases destination with
  | none => cases Result.ok_injective produced
  | some destination =>
    cases instruction <;> try solve | cases Result.ok_injective checked
    case BoxI64 => exact .box
    case UnboxI64 dst src exit =>
      change Std.bind (opt.fold.is_int facts fi src) (fun allowed => ok (some dst, allowed)) =
        ok (some destination, true) at checked
      rw [bind_eq_ok] at checked
      obtain ⟨allowed, isInt, checked⟩ := checked
      have yes := (Prod.mk.inj (Result.ok_injective checked)).2
      exact .unbox (yes ▸ isInt)
    case CmpEq => exact .comparison true
    case CmpLt => exact .comparison false
    case' Add dst lhs rhs exit =>
      cases exit <;> try solve | cases Result.ok_injective checked
      exact materialization_arithmetic_test (op := .add) checked
    case' Sub dst lhs rhs exit =>
      cases exit <;> try solve | cases Result.ok_injective checked
      exact materialization_arithmetic_test (op := .sub) checked
    case' Mul dst lhs rhs exit =>
      cases exit <;> try solve | cases Result.ok_injective checked
      exact materialization_arithmetic_test (op := .mul) checked

/-- The actual Fold composition either checks the original instruction or
checks it after production has proved its overflow edge unnecessary. -/
theorem fold_materialization_guard {f : ssa.SsaFunction} {fi : Usize} {facts : opt.facts.Facts}
    {instruction constant : ssa.SsaInstr} {dst : ssa.ValId} {fact : witness.ValFact}
    (folded : opt.fold.fold_instr f fi facts instruction = ok (some constant))
    (literal : ConstantFromFact dst fact constant) :
    ∃ checked, (checked = instruction ∨ ClearedOverflow fi facts instruction checked) ∧
      MaterializationGuard f fi facts checked := by
  unfold opt.fold.fold_instr at folded
  rw [bind_eq_ok] at folded
  obtain ⟨candidate, safe, folded⟩ := folded
  cases candidate with
  | none => exact ⟨instruction, .inl rfl, materialization_guard folded⟩
  | some checked =>
    have removed := without_overflow_sound safe
    change Std.bind (opt.fold.materialize_constant f fi facts checked) _ = _ at folded
    rw [bind_eq_ok] at folded
    obtain ⟨candidate, emitted, folded⟩ := folded
    cases candidate with
    | some result =>
      cases Option.some.inj (Result.ok_injective folded)
      exact ⟨checked, .inr removed, materialization_guard emitted⟩
    | none =>
      have same : checked = constant := Option.some.inj (Result.ok_injective folded)
      subst constant
      cases removed <;> cases literal

/-- The test in both optimizer passes reads an actual small-integer fact. -/
theorem small_fact_of_integer_test {fi : Usize} {facts : opt.facts.Facts} {id : ssa.ValId}
    (tested : opt.fold.is_int facts fi id = ok true) :
    ∃ lo hi, opt.facts.Facts.val facts fi id = ok (.SmallInt lo hi) := by
  unfold opt.fold.is_int at tested
  rw [bind_eq_ok] at tested
  obtain ⟨fact, fromSlot, tested⟩ := tested
  cases fact <;> simp only [FactsProofs.int_range_eq, bind_ok] at tested
  all_goals first | exact ⟨_, _, fromSlot⟩ | cases Result.ok_injective tested

theorem integer_test_fixnum {fi : Usize} {facts : opt.facts.Facts} {id : ssa.ValId} {value : Int}
    (wellFormed : FactRowsWellFormed facts.vals)
    (tested : opt.fold.is_int facts fi id = ok true)
    (valid : ∀ {fact}, opt.facts.Facts.val facts fi id = ok fact → gamma fact (.int value)) :
    fixMin ≤ value ∧ value ≤ fixMax := by
  obtain ⟨lo, hi, stored⟩ := small_fact_of_integer_test tested
  have within : lo.val ≤ value ∧ value ≤ hi.val := valid stored
  unfold opt.facts.Facts.val at stored
  rw [bind_eq_ok] at stored
  obtain ⟨row, atRow, atValue⟩ := stored
  rw [FactsCheckProofs.get_eq, FactsCheckProofs.getP, FactsCheckProofs.deref_val] at atValue
  cases found : row.val[id.val]? with
  | none => simp [List.getD, found] at atValue
  | some fact =>
    have same : fact = .SmallInt lo hi := by simpa [List.getD, found] using atValue
    rw [same] at found
    have range : fixMin ≤ lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ fixMax :=
      wellFormed (vector_index.mp atRow) found
    exact ⟨range.1.trans within.1, within.2.trans range.2.2⟩

theorem box_materialization_evaluates {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {body : PrimBlock} {dst src : ssa.ValId}
    {runtime : Runtime World} {state : State World} {raw : Int64}
    (compiled : CoreToFullSsa.instr f base entry (.BoxI64 dst src) link = some (.prim body))
    (typed : f.val_types.val[dst.val]? = some .Term)
    (read : (operand entry src).read state.frame.regs = some (.i64 raw)) :
    ∃ args value, body.args.mapM (Operand.read state.frame.regs) = some args ∧
      body.op.eval runtime state.currentModule state.process args = .values [value] state.process [] ∧
      MaterializationRep f dst value := by
  cases Option.some.inj compiled
  exact ⟨[.i64 raw], .int raw.toInt, by simp [read], rfl, typed⟩

theorem unbox_materialization_evaluates {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {body : PrimBlock} {dst src : ssa.ValId} {failure : ssa.BlockId}
    {runtime : Runtime World} {state : State World} {value : Int} {fi : Usize}
    {facts : opt.facts.Facts}
    (compiled : CoreToFullSsa.instr f base entry (.UnboxI64 dst src failure) link = some (.prim body))
    (typed : f.val_types.val[dst.val]? = some .I64)
    (read : (operand entry src).read state.frame.regs = some (.int value))
    (wellFormed : FactRowsWellFormed facts.vals)
    (tested : opt.fold.is_int facts fi src = ok true)
    (valid : ∀ {fact}, opt.facts.Facts.val facts fi src = ok fact → gamma fact (.int value)) :
    ∃ args value, body.args.mapM (Operand.read state.frame.regs) = some args ∧
      body.op.eval runtime state.currentModule state.process args = .values [value] state.process [] ∧
      MaterializationRep f dst value := by
  obtain ⟨exit, _, lowered⟩ := Option.bind_eq_some_iff.mp compiled
  cases Option.some.inj lowered
  have fits := integer_test_fixnum wellFormed tested valid
  refine ⟨[.int value], .i64 (Int64.ofInt value), by simp [read], ?_, typed⟩
  change (if fixMin ≤ value ∧ value ≤ fixMax
    then PrimOutcome.values [.i64 (Int64.ofInt value)] state.process []
    else PrimOutcome.failed ⟨.error, .atom atomBadarg, .nil⟩ state.process []) = _
  rw [ite_eq_left fits]

theorem comparison_materialization_evaluates {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {body : PrimBlock}
    {dst lhs rhs : ssa.ValId} {equality : Bool} {runtime : Runtime World}
    {state : State World} {left right : Int64}
    (compiled : CoreToFullSsa.instr f base entry (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs)
      link = some (.prim body))
    (typed : f.val_types.val[dst.val]? = some .Term)
    (first : (operand entry lhs).read state.frame.regs = some (.i64 left))
    (second : (operand entry rhs).read state.frame.regs = some (.i64 right)) :
    ∃ args value, body.args.mapM (Operand.read state.frame.regs) = some args ∧
      body.op.eval runtime state.currentModule state.process args = .values [value] state.process [] ∧
      MaterializationRep f dst value := by
  cases equality <;> simp only [Bool.false_eq_true, ↓reduceIte, CoreToFullSsa.instr] at compiled
  all_goals
    split at compiled
    swap
    · cases compiled
    obtain ⟨op, selected, shape⟩ := Option.map_eq_some_iff.mp compiled
    cases Block.prim.inj shape
    change CoreToFullSsa.intComparison _ f.val_types.val[dst.val]? = _ at selected
    rw [typed] at selected
    cases Option.some.inj selected
    exact ⟨[.i64 left, .i64 right], .atom _, by simp [first, second], rfl, typed⟩

/-- Materialization consults the result type before emitting either literal. -/
theorem materialization_destination_type {f : ssa.SsaFunction} {fi : Usize}
    {facts : opt.facts.Facts} {instruction constant : ssa.SsaInstr}
    (materialized : opt.fold.materialize_constant f fi facts instruction = ok (some constant)) :
    match constant with
    | .ConstSmall dst _ => f.val_types.val[dst.val]? = some .Term ∨ f.val_types.val[dst.val]? = some .I64
    | .ConstAtom dst _ => f.val_types.val[dst.val]? = some .Term
    | _ => False := by
  unfold opt.fold.materialize_constant at materialized
  rw [bind_eq_ok] at materialized
  obtain ⟨⟨destination, enabled⟩, _, materialized⟩ := materialized
  cases enabled
  · cases Result.ok_injective materialized
  cases destination with
  | none => cases Result.ok_injective materialized
  | some dst =>
    change Std.bind (opt.facts.Facts.val facts fi dst) _ = _ at materialized
    rw [bind_eq_ok] at materialized
    obtain ⟨fact, _, materialized⟩ := materialized
    rw [bind_eq_ok] at materialized
    obtain ⟨ty, read, materialized⟩ := materialized
    rw [bind_eq_ok] at materialized
    obtain ⟨value, _, materialized⟩ := materialized
    have atType : f.val_types.val[dst.val]? = some ty := by
      simp only [opt.fold.ty, lift, bind_ok] at read
      simpa only [cast_usize] using vector_index.mp read
    cases value with
    | none =>
      cases fact <;> simp at materialized
      case Atom atom =>
        cases ty <;> simp at materialized
        subst constant
        exact atType
    | some value =>
      cases ty <;> simp at materialized
      case Term => subst constant; exact Or.inl atType
      case I64 => subst constant; exact Or.inr atType
      all_goals cases fact <;> simp at materialized

end BeamcProofs.Opt.FullPassSound.Fold
