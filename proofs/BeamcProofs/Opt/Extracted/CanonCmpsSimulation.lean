import BeamcProofs.Opt.Extracted.CanonCmpsScan
import BeamcProofs.Opt.Extracted.LiftCompare
import BeamcProofs.Opt.Extracted.ForwardRewrite

namespace BeamcProofs.Opt.Extracted.CanonCmps

open BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open ForwardRewrite ProgramSimulation

/-- Both exact equality and the runtime's ordered term comparison give
complementary decisions for the three pairs selected by production. -/
theorem Complement.result {old new : ssa.CmpOp} (kind : Complement old new)
    (names : List String) (x y : FullVal) (passes : Bool)
    (read : LiftCompare.comparisonResult names x y old = some passes) :
    LiftCompare.comparisonResult names x y new = some (!passes) := by
  cases kind
  case neExact =>
    simp only [LiftCompare.comparisonResult, Comparison.test, Option.some.injEq] at read ⊢
    rw [← read, Bool.not_not]
  all_goals
    cases compared : x.compareTerm names y with
    | none => simp [LiftCompare.comparisonResult, Comparison.test, compared] at read
    | some order =>
      cases order <;> cases passes <;>
        simp_all [LiftCompare.comparisonResult, Comparison.test]

def guardState {World : Type} (s : State World) (passes : Bool) (fail : Nat) : State World :=
  if passes then s.advance else s.atPc fail

/-- One executable guard step in the existing FullSsa comparison
projection. Forward failure edges have an empty observable trace. -/
theorem guard_step {World : Type} (runtime : Runtime World) (p : Program) (s : State World)
    (names : List String) (kind : ssa.CmpOp) (a b : Operand) (x y : FullVal)
    (fail : Nat) (passes : Bool)
    (code : CoreToFullSsa.codeAt p s =
      some (.prim ⟨LiftCompare.comparisonPrim names kind, [a, b], [], some fail⟩))
    (left : a.read s.frame.regs = some x) (right : b.read s.frame.regs = some y)
    (forward : s.frame.point.pc < fail)
    (decision : LiftCompare.comparisonResult names x y kind = some passes) :
    step runtime p s = .next [] (guardState s passes fail) := by
  have eval := LiftCompare.comparison_eval runtime s.currentModule s.process names kind x y passes decision
  change (p.blocks s.currentModule)[s.frame.point.pc]? = _ at code
  cases passes <;>
    simp [guardState, FullSsa.step, FullSsa.exec, FullSsa.execPrim, code, left, right, eval,
      FullSsa.bindResults, TracedStep.prepend, jump, Nat.not_le.mpr forward]
  rfl

/-- Swapping complete branch arms together with the comparison preserves
which successor and which arguments are selected. -/
theorem swapped_selection {α : Type} (yes no : α) (passes : Bool) :
    (if passes then yes else no) = (if !passes then no else yes) := by
  cases passes <;> rfl

end BeamcProofs.Opt.Extracted.CanonCmps
