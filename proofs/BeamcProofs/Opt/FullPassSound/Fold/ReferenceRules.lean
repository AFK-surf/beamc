import BeamcProofs.Opt.FullPassSound.Shared.ArithmeticFacts
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.Extracted.Fold

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa
open FactsProofs (gamma)

def arithmeticInstruction (op : I64Op) (dst lhs rhs : ssa.ValId)
    (exit : Option ssa.BlockId := none) : ssa.SsaInstr :=
  match op with
  | .add => .Add dst lhs rhs exit
  | .sub => .Sub dst lhs rhs exit
  | .mul => .Mul dst lhs rhs exit

/-- A boxed integer operation evaluates in the reference machine's mathematical
integer domain. -/
def boxedArithmetic : I64Op → Prim
  | .add => .add
  | .sub => .sub
  | .mul => .mul

theorem boxed_arithmetic_eval (op : I64Op) (left right : Int)
    (runtime : Runtime World) (caller : Nat) (process : Process World)
    (fits : intFits (op.eval left right) = true) :
    Prim.eval runtime caller process (boxedArithmetic op) [.int left, .int right] =
      .values [.int (op.eval left right)] process [] := by
  cases op <;> exact Prim.eval_boxedPrim_int runtime caller process _ left right fits

theorem boxedArithmetic_eq (op : I64Op) : boxedArithmetic op = op.boxedPrim := by
  cases op <;> rfl

/-- The fast path of checked `Term` arithmetic on two fixnums with a fixnum
result. -/
theorem fixnum_checked_eval (op : I64Op) {left right : Int}
    (fits : fixMin ≤ left ∧ left ≤ fixMax ∧ fixMin ≤ right ∧ right ≤ fixMax ∧
      fixMin ≤ op.eval left right ∧ op.eval left right ≤ fixMax)
    (runtime : Runtime World) (caller : Nat) (process : Process World) :
    Prim.eval runtime caller process (.fixnumChecked op) [.int left, .int right] =
      .values [.int (op.eval left right)] process [] := by
  rw [Prim.eval_fixnumChecked]
  simp only [fixnumArith, if_pos fits]

/-- The successful evaluations of the arithmetic primitives the lowering
selects. -/
inductive ArithmeticValues (op : I64Op) : Prim → List FullVal → FullVal → Prop where
  | boxed (left right : Int) (fits : intFits (op.eval left right) = true) :
      ArithmeticValues op (boxedArithmetic op) [.int left, .int right] (.int (op.eval left right))
  /-- Exit-free boxed arithmetic with a float operand: OTP mixed arithmetic. -/
  | mixed (a b value : FullVal) (notInts : ¬ ∃ x y, a = .int x ∧ b = .int y)
      (eval : mixedFloat op.floatOp a b = some value) :
      ArithmeticValues op (boxedArithmetic op) [a, b] value
  /-- Checked `Term` arithmetic: the fixnum fast path. -/
  | fixnum (left right : Int)
      (fits : fixMin ≤ left ∧ left ≤ fixMax ∧ fixMin ≤ right ∧ right ≤ fixMax ∧
        fixMin ≤ op.eval left right ∧ op.eval left right ≤ fixMax) :
      ArithmeticValues op (.fixnumChecked op) [.int left, .int right] (.int (op.eval left right))
  | raw (left right : Int64) :
      ArithmeticValues op (.checkedI64 op) [.i64 left, .i64 right]
        (.i64 (Int64.ofInt (op.eval left.toInt right.toInt)))
  /-- Exit-free raw arithmetic: the machine's wrapping result. -/
  | wrap (left right : Int64) :
      ArithmeticValues op (.wrapI64 op) [.i64 left, .i64 right]
        (.i64 (Int64.ofInt (op.eval left.toInt right.toInt)))

/-- Dropping the checked arithmetic's failure continuation is valid under
the actual production operand range witnesses. -/
theorem arithmetic_values_eval {op : I64Op} {primitive : Prim} {args : List FullVal}
    {value : FullVal} {leftFact rightFact resultFact : witness.ValFact}
    (values : ArithmeticValues op primitive args value)
    (certified : opt.facts.arith_proven_small (i64ArithmeticCode op) leftFact rightFact =
      ok (some resultFact))
    (leftValid : ∀ left right, args = [.i64 left, .i64 right] → gamma leftFact (.int left.toInt))
    (rightValid : ∀ left right, args = [.i64 left, .i64 right] → gamma rightFact (.int right.toInt))
    (runtime : Runtime World) (caller : Nat) (process : Process World) :
    Prim.eval runtime caller process primitive args = .values [value] process [] := by
  cases values with
  | boxed left right fits => exact boxed_arithmetic_eval op left right runtime caller process fits
  | mixed a b value notInts eval =>
    rw [boxedArithmetic_eq, Prim.eval_boxedPrim, mixedArithmetic_float notInts, eval]
    obtain ⟨⟨bits, rfl⟩, -, -⟩ := mixedFloat_some eval
    rfl
  | fixnum left right fits => exact fixnum_checked_eval op fits runtime caller process
  | raw left right =>
    exact checked_i64_eval_of_facts op left right certified (leftValid left right rfl)
      (rightValid left right rfl) runtime caller process
  | wrap left right => exact wrap_i64_eval op left right runtime caller process

/-- The reference primitive's failure continuation is irrelevant after its
operands have been read and the primitive has succeeded. -/
theorem remove_failure_after_values {runtime : Runtime World} {s : State World}
    {p : PrimBlock} {args results : List FullVal} {process : Process World} {events : Trace}
    (read : p.args.mapM (Operand.read s.frame.regs) = some args)
    (eval : p.op.eval runtime s.currentModule s.process args = .values results process events) :
    execPrim runtime s { p with failBlock := none } = execPrim runtime s p := by
  simp only [execPrim, read, eval]

def PrimitiveCannotFail (runtime : Runtime World) (state : State World) (body : PrimBlock) : Prop :=
  ∀ args error process trace, body.args.mapM (Operand.read state.frame.regs) = some args →
    body.op.eval runtime state.currentModule state.process args ≠ .failed error process trace

/-- An unreadable or malformed operation has the same stuck result after
clearing the failure continuation. Only a raised exception can use it. -/
theorem remove_unreachable_failure {runtime : Runtime World} {s : State World} {body : PrimBlock}
    (safe : PrimitiveCannotFail runtime s body) :
    execPrim runtime s { body with failBlock := none } = execPrim runtime s body := by
  simp only [execPrim]
  cases read : body.args.mapM (Operand.read s.frame.regs) with
  | none => rfl
  | some args =>
    cases eval : body.op.eval runtime s.currentModule s.process args with
    | values => simp only [eval]
    | malformed => simp only [eval]
    | failed => exact (safe args _ _ _ read eval).elim

/-- Clearing the failure continuation of checked I64 arithmetic that cannot
raise here, and making it the wrapping operation, keeps the step. -/
theorem remove_unreachable_failure_wrap {runtime : Runtime World} {s : State World} {body : PrimBlock}
    {op : I64Op} (isChecked : body.op = .checkedI64 op) (safe : PrimitiveCannotFail runtime s body) :
    execPrim runtime s { body with op := .wrapI64 op, failBlock := none } = execPrim runtime s body := by
  simp only [execPrim]
  cases read : body.args.mapM (Operand.read s.frame.regs) with
  | none => rfl
  | some args =>
    have same : Prim.eval runtime s.currentModule s.process (.wrapI64 op) args =
        body.op.eval runtime s.currentModule s.process args := by
      rw [isChecked]
      exact Prim.eval_wrapI64_of_not_failed (fun e p t => by
        have := safe args e p t read
        rwa [isChecked] at this)
    simp only [same]
    cases eval : body.op.eval runtime s.currentModule s.process args with
    | values => simp only [eval]
    | malformed => simp only [eval]
    | failed => exact (safe args _ _ _ read eval).elim

/-- Clearing the failure continuation of checked `Term` arithmetic that
cannot take it here, and making it the full Erlang operation, keeps the step. -/
theorem remove_unreachable_failure_boxed {runtime : Runtime World} {s : State World}
    {body : PrimBlock} {op : I64Op} {boxed : Prim} (isBoxed : boxed = op.boxedPrim)
    (isChecked : body.op = .fixnumChecked op) (safe : PrimitiveCannotFail runtime s body) :
    execPrim runtime s { body with op := boxed, failBlock := none } = execPrim runtime s body := by
  subst isBoxed
  simp only [execPrim]
  cases read : body.args.mapM (Operand.read s.frame.regs) with
  | none => rfl
  | some args =>
    have same : Prim.eval runtime s.currentModule s.process op.boxedPrim args =
        body.op.eval runtime s.currentModule s.process args := by
      rw [isChecked]
      exact Prim.eval_boxedPrim_of_not_failed (fun e p t => by
        have := safe args e p t read
        rwa [isChecked] at this)
    simp only [same]
    cases eval : body.op.eval runtime s.currentModule s.process args with
    | values => simp only [eval]
    | malformed => simp only [eval]
    | failed => exact (safe args _ _ _ read eval).elim

/-- Writing the same single value into the same SSA slot preserves the
reference step. The constant form removes only successful empty-trace work. -/
theorem materialize_primitive_value {runtime : Runtime World} {s : State World}
    {p : PrimBlock} {args : List FullVal} {dst : Nat} {value : FullVal}
    (read : p.args.mapM (Operand.read s.frame.regs) = some args)
    (eval : p.op.eval runtime s.currentModule s.process args = .values [value] s.process [])
    (destination : p.replacements = [dst]) :
    execPrim runtime s ⟨.move, [.constant value], [dst], none⟩ = execPrim runtime s p := by
  simp only [execPrim, read, eval, destination]
  rfl

/-- Reference branch collapse preserves the edge argument reads and its
single jump accounting step when the dropped condition reads the chosen tag. -/
theorem collapse_reference_branch {runtime : Runtime World} {p : Program} {s : State World}
    {condition : Operand} {yes no : Edge} {value : Bool}
    (read : condition.read s.frame.regs = some (.bool value)) :
    let chosen := if value then yes else no
    execTerm runtime p s (.condBr (.constant (.bool true)) chosen chosen) =
      execTerm runtime p s (.condBr condition yes no) := by
  simp only [execTerm, read]
  rfl

end BeamcProofs.Opt.FullPassSound.Fold
