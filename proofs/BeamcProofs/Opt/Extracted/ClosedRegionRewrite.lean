import BeamcProofs.Opt.Extracted.RelocatedCodeRegion
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted

open Spec FullMachine FullSsa FullPassSound
open private evalIndependent from BeamcProofs.Spec.FullPrim

/-- A literal comparison or type test fixes its own result and representation. -/
inductive RegionLiteralTest : Prim → List FullVal → FullVal → Prop where
  | i64Eq (left right : Int64) :
      RegionLiteralTest .cmpI64Eq [.i64 left, .i64 right] (.bool (left == right))
  | i64Lt (left right : Int64) :
      RegionLiteralTest .cmpI64Lt [.i64 left, .i64 right] (.bool (decide (left < right)))
  | i64EqTerm (left right : Int64) :
      RegionLiteralTest .cmpI64EqTerm [.i64 left, .i64 right]
        (.atom (if left == right then atomTrue else atomFalse))
  | i64LtTerm (left right : Int64) :
      RegionLiteralTest .cmpI64LtTerm [.i64 left, .i64 right]
        (.atom (if left < right then atomTrue else atomFalse))
  | isFloat (boxed : Bool) (value : FullVal) :
      RegionLiteralTest (.isFloat boxed) [value]
        (FullVal.ofBool boxed (match value with | .floatBits _ => true | _ => false))

private theorem RegionLiteralTest.eval {World : Type} {op : Prim} {inputs : List FullVal}
    {value : FullVal} (checked : RegionLiteralTest op inputs value)
    (runtime : Runtime World) (caller : Nat) (process : Process World) :
    Prim.eval runtime caller process op inputs = .values [value] process [] := by
  cases checked with
  | isFloat boxed input => cases input <;> rfl
  | _ => rfl

/-- Structural checks for a sequence of row edits at the same PC.
Materialization preserves the destination, and branch folding preserves the
selected edge's parallel copies. -/
inductive RegionRowRewrite : Option Block → Option Block → Prop where
  | unchanged (row : Option Block) : RegionRowRewrite row row
  | trans {before middle after : Option Block}
      (first : RegionRowRewrite before middle) (second : RegionRowRewrite middle after) :
      RegionRowRewrite before after
  /-- Folding boxed `+ - *` of two integer constants. `fits`: the result is an integer term
  (otherwise the primitive raises `system_limit`, so the row cannot fold). R10: not
  instantiated: `exec_eq` consumes this constructor, but no proof produces it yet. -/
  | boxedArithmetic (op : I64Op) (left right : Int) (dst : Nat) (failure : Option Nat)
      (fits : intFits (op.eval left right) = true) :
      RegionRowRewrite
        (some (.prim ⟨Fold.boxedArithmetic op, [.constant (.int left), .constant (.int right)],
          [dst], failure⟩))
        (some (.prim ⟨.move, [.constant (.int (op.eval left right))], [dst], none⟩))
  | checkedArithmetic (op : I64Op) (left right : Int64) (dst : Nat) (failure : Option Nat)
      (fits : Int64.minValue.toInt ≤ op.eval left.toInt right.toInt ∧
        op.eval left.toInt right.toInt ≤ Int64.maxValue.toInt) :
      RegionRowRewrite
        (some (.prim ⟨.checkedI64 op, [.constant (.i64 left), .constant (.i64 right)],
          [dst], failure⟩))
        (some (.prim ⟨.move, [.constant (.i64 (Int64.ofInt (op.eval left.toInt right.toInt)))],
          [dst], none⟩))
  | literalTest {op : Prim} {inputs : List FullVal} {value : FullVal}
      (test : RegionLiteralTest op inputs value) (dst : Nat) (failure : Option Nat) :
      RegionRowRewrite (some (.prim ⟨op, inputs.map Operand.constant, [dst], failure⟩))
        (some (.prim ⟨.move, [.constant value], [dst], none⟩))
  | literalBranch (condition : Bool) (yes no : Edge) :
      RegionRowRewrite (some (.control (.condBr (.constant (.bool condition)) yes no)))
        (let chosen := if condition then yes else no
         some (.control (.condBr (.constant (.bool true)) chosen chosen)))
  | plainBranch (target : Nat) :
      RegionRowRewrite
        (some (.control (.condBr (.constant (.bool true)) ⟨target, []⟩ ⟨target, []⟩)))
        (some (.control (.branch target)))

private theorem eval_checkedArithmetic {World : Type} (runtime : Runtime World)
    (caller : Nat) (process : Process World) (op : I64Op) (left right : Int64)
    (fits : Int64.minValue.toInt ≤ op.eval left.toInt right.toInt ∧
      op.eval left.toInt right.toInt ≤ Int64.maxValue.toInt) :
    Prim.eval runtime caller process (.checkedI64 op) [.i64 left, .i64 right] =
      .values [.i64 (Int64.ofInt (op.eval left.toInt right.toInt))] process [] := by
  simp only [Prim.eval, evalIndependent, ite_eq_left fits]

private def execFetched {World : Type} (runtime : Runtime World) (program : Program)
    (state : State World) : Option Block → TracedStep (State World)
  | none => .stuck
  | some row => exec runtime program state row

private theorem execFetched_same_tables {World : Type} (runtime : Runtime World)
    (source target : Program) (state : State World)
    (exports : target.exports = source.exports) (funs : target.funs = source.funs)
    (code : Option Block) :
    execFetched runtime source state code = execFetched runtime target state code := by
  cases code with
  | none => rfl
  | some row =>
    cases row with
    | ext body =>
      simp only [execFetched, exec]
      exact execExt_congr runtime state body exports.symm funs.symm
    | prim body => rfl
    | control term => cases term <;> simp only [execFetched, exec, execTerm, exports, funs]

private theorem read_literals (regs : RegFile) (values : List FullVal) :
    (values.map Operand.constant).mapM (Operand.read regs) = some values := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp [List.mapM_cons, Operand.read, ih]

private theorem RegionRowRewrite.exec_eq {World : Type} (runtime : Runtime World)
    (program : Program) (state : State World)
    {before after : Option Block} (checked : RegionRowRewrite before after) :
    execFetched runtime program state before = execFetched runtime program state after := by
  induction checked with
  | unchanged => rfl
  | trans _ _ first second => exact first.trans second
  | boxedArithmetic op left right dst failure fits =>
    let original : PrimBlock := ⟨Fold.boxedArithmetic op,
      [.constant (.int left), .constant (.int right)], [dst], failure⟩
    exact (Fold.materialize_primitive_value (s := state) (p := original) rfl
      (Fold.boxed_arithmetic_eval op left right runtime state.currentModule state.process fits) rfl).symm
  | checkedArithmetic op left right dst failure fits =>
    let original : PrimBlock := ⟨.checkedI64 op,
      [.constant (.i64 left), .constant (.i64 right)], [dst], failure⟩
    exact (Fold.materialize_primitive_value (s := state) (p := original) rfl
      (eval_checkedArithmetic runtime state.currentModule state.process op left right fits) rfl).symm
  | literalTest test dst failure =>
    rename_i op inputs value
    let original : PrimBlock := ⟨op, inputs.map Operand.constant, [dst], failure⟩
    exact (Fold.materialize_primitive_value (s := state) (p := original)
      (read_literals state.frame.regs inputs) (test.eval runtime state.currentModule state.process) rfl).symm
  | literalBranch condition yes no =>
    exact (Fold.collapse_reference_branch (runtime := runtime) (p := program) (s := state)
      (condition := .constant (.bool condition)) (yes := yes) (no := no) rfl).symm
  | plainBranch => rfl

/-- Rows eligible for a local rewrite are exactly those inspected by the next
closed-region certificate. The local pass keeps the original table coordinates. -/
structure ClosedRegionRewrite (inside : Point → Prop) (source target : Program) : Prop where
  rows : ∀ point, inside point →
    RegionRowRewrite (source.blocks point.modAtom)[point.pc]? (target.blocks point.modAtom)[point.pc]?
  exports : target.exports = source.exports
  funs : target.funs = source.funs

namespace ClosedRegionRewrite

theorem refl (inside : Point → Prop) (program : Program) :
    ClosedRegionRewrite inside program program :=
  ⟨fun _ _ => .unchanged _, rfl, rfl⟩

/-- Successive rewrites check their intermediate rows in the same coordinates.
The final rewritten program supplies the closure proof for the whole chain. -/
theorem trans {source middle target : Program} {inside : Point → Prop}
    (first : ClosedRegionRewrite inside source middle)
    (second : ClosedRegionRewrite inside middle target) : ClosedRegionRewrite inside source target :=
  ⟨fun point member => .trans (first.rows point member) (second.rows point member),
    second.exports.trans first.exports, second.funs.trans first.funs⟩

theorem step_eq {World : Type} {runtime : Runtime World}
    {source target : Program} {inside : Point → Prop} (rewrite : ClosedRegionRewrite inside source target)
    {state : State World} (started : ClosedCodeRegion.StateInside inside state) :
    step runtime source state = step runtime target state :=
  ((rewrite.rows state.frame.point started.frame.point).exec_eq runtime source state).trans
    (execFetched_same_tables runtime source target state rewrite.exports rewrite.funs _)

/-- The rewritten program's closure supplies the induction invariant. An
edge discarded by a checked fold may point outside the retained region. -/
theorem run_eq {World : Type} {runtime : Runtime World}
    {source rewritten reference : Program} (region : ClosedCodeRegion rewritten reference)
    (rewrite : ClosedRegionRewrite region.inside source rewritten)
    (atoms : runtime.atomNames = rewritten.atomTable)
    {start : State World} (started : region.Starts start) (fuel : Nat) :
    TracedStep.run (step runtime source) fuel start =
      TracedStep.run (step runtime rewritten) fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    have same := rewrite.step_eq (runtime := runtime) started
    have stays := (region.step_eq_and_stays runtime atoms started).2
    simp only [TracedStep.run, same]
    cases next : step runtime rewritten start with
    | next trace state =>
      rw [next] at stays
      dsimp only
      rw [ih stays]
    | _ => rfl

/-- Compose a genuine checked row edit with relocation, using the same
invocation state and the same closed-region invariant at their boundary. -/
theorem refines {World : Type} {runtime : Runtime World}
    {source rewritten target : Program} (region : RelocatedCodeRegion rewritten target)
    (rewrite : ClosedRegionRewrite region.closed.inside source rewritten)
    (atoms : runtime.atomNames = rewritten.atomTable)
    {start : State World} (started : region.Starts start) :
    ForwardRewrite.Refines runtime source target start (region.layout.state start) := by
  have same (fuel : Nat) := rewrite.run_eq (runtime := runtime) region.closed atoms started fuel
  have localRefinement : ForwardRewrite.Refines runtime source rewritten start start := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨events, ⟨fuel, ran⟩, visible⟩
      exact ⟨events, ⟨fuel, (congrArg Prod.fst (same fuel)).trans ran⟩, visible⟩
    · intro fuel trace _ ran
      exact ⟨fuel, trace, (same fuel).trans ran, rfl⟩
  exact localRefinement.trans (region.refines atoms started)

end ClosedRegionRewrite
end BeamcProofs.Opt.Extracted
