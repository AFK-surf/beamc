import BeamcProofs.Opt.Extracted.RelocatedCodeRegion
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted

open Spec FullMachine FullSsa FullPassSound
open private evalIndependent from BeamcProofs.Spec.FullPrim

/-- Structural checks for a changed row at the same PC. Arithmetic
materialization computes the literal from the two operands and preserves the
destination. Branch folding keeps all of the selected edge's parallel copies. -/
inductive RegionRowRewrite : Option Block → Option Block → Prop where
  | unchanged (row : Option Block) : RegionRowRewrite row row
  | boxedArithmetic (op : I64Op) (left right : Int) (dst : Nat) (failure : Option Nat) :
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
  | literalBranch (condition : Bool) (yes no : Edge) :
      RegionRowRewrite (some (.control (.condBr (.constant (.bool condition)) yes no)))
        (let chosen := if condition then yes else no
         some (.control (.condBr (.constant (.bool true)) chosen chosen)))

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

private theorem RegionRowRewrite.exec_eq {World : Type} (runtime : Runtime World)
    (source target : Program) (state : State World)
    (exports : target.exports = source.exports) (funs : target.funs = source.funs)
    {before after : Option Block} (checked : RegionRowRewrite before after) :
    execFetched runtime source state before = execFetched runtime target state after := by
  cases checked with
  | unchanged =>
    cases before with
    | none => rfl
    | some row =>
      cases row with
      | prim body => rfl
      | control term => cases term <;> simp only [execFetched, exec, execTerm, exports, funs]
  | boxedArithmetic op left right dst failure =>
    let original : PrimBlock := ⟨Fold.boxedArithmetic op,
      [.constant (.int left), .constant (.int right)], [dst], failure⟩
    exact (Fold.materialize_primitive_value (s := state) (p := original) rfl
      (Fold.boxed_arithmetic_eval op left right runtime state.currentModule state.process) rfl).symm
  | checkedArithmetic op left right dst failure fits =>
    let original : PrimBlock := ⟨.checkedI64 op,
      [.constant (.i64 left), .constant (.i64 right)], [dst], failure⟩
    exact (Fold.materialize_primitive_value (s := state) (p := original) rfl
      (eval_checkedArithmetic runtime state.currentModule state.process op left right fits) rfl).symm
  | literalBranch condition yes no =>
    exact (Fold.collapse_reference_branch (runtime := runtime) (p := source) (s := state)
      (condition := .constant (.bool condition)) (yes := yes) (no := no) rfl).symm

/-- Rows eligible for a local rewrite are exactly those inspected by the next
closed-region certificate. The local pass keeps the original table coordinates. -/
structure ClosedRegionRewrite (inside : Point → Prop) (source target : Program) : Prop where
  rows : ∀ point, inside point →
    RegionRowRewrite (source.blocks point.modAtom)[point.pc]? (target.blocks point.modAtom)[point.pc]?
  exports : target.exports = source.exports
  funs : target.funs = source.funs

namespace ClosedRegionRewrite

theorem step_eq {World : Type} {runtime : Runtime World}
    {source target : Program} {inside : Point → Prop} (rewrite : ClosedRegionRewrite inside source target)
    {state : State World} (started : ClosedCodeRegion.StateInside inside state) :
    step runtime source state = step runtime target state :=
  (rewrite.rows state.frame.point started.frame.point).exec_eq runtime source target state
    rewrite.exports rewrite.funs

/-- The rewritten program's closure supplies the induction invariant. An
edge discarded by a checked fold may point outside the retained region. -/
theorem run_eq {World : Type} {runtime : Runtime World}
    {source rewritten reference : Program} (region : ClosedCodeRegion rewritten reference)
    (rewrite : ClosedRegionRewrite region.inside source rewritten)
    {start : State World} (started : region.Starts start) (fuel : Nat) :
    TracedStep.run (step runtime source) fuel start =
      TracedStep.run (step runtime rewritten) fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    have same := rewrite.step_eq (runtime := runtime) started
    have stays := (region.step_eq_and_stays runtime started).2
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
    {start : State World} (started : region.Starts start) :
    ForwardRewrite.Refines runtime source target start (region.layout.state start) := by
  have same (fuel : Nat) := rewrite.run_eq (runtime := runtime) region.closed started fuel
  have localRefinement : ForwardRewrite.Refines runtime source rewritten start start := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨events, ⟨fuel, ran⟩, visible⟩
      exact ⟨events, ⟨fuel, (congrArg Prod.fst (same fuel)).trans ran⟩, visible⟩
    · intro fuel trace _ ran
      exact ⟨fuel, trace, (same fuel).trans ran, rfl⟩
  exact localRefinement.trans (region.refines started)

end ClosedRegionRewrite
end BeamcProofs.Opt.Extracted
