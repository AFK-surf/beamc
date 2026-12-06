import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

def compactedCallee : ssa.SsaFunction :=
  { callee with blocks := vec [
    ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32, .ConstSmall 3#u32 1#i64, .Add 4#u32 0#u32 3#u32 none],
      .Return (vec [4#u32])⟩] }

def mergedCallee : ssa.SsaFunction :=
  { compactedCallee with blocks := vec [compactedCallee.blocks.val[0], ⟨1#u32, vec [], vec [], .Unreachable⟩] }

theorem merge_callee : opt.rewrite.merge_blocks callee = ok (1#u32, mergedCallee) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem compact_callee : opt.rewrite.remove_unreachable mergedCallee = ok compactedCallee := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

inductive Stage where
  | lifted | merged | compacted
  deriving DecidableEq

def Stage.core : Stage → ssa.SsaProgram
  | .lifted => TryCall.core atomVector
  | .merged => { TryCall.core atomVector with functions := vec [caller, mergedCallee] }
  | .compacted => { TryCall.core atomVector with functions := vec [caller, compactedCallee] }

def external : Exports := fun _ _ _ => .undefined

private theorem code_exists (stage : Stage) :
    (LiftSsaExt.program stage.core external).isSome = true := by
  cases stage <;> with_unfolding_all rfl

def Stage.code (stage : Stage) : LiftSsaExt.Program :=
  (LiftSsaExt.program stage.core external).get (code_exists stage)

theorem code_projected (stage : Stage) :
    LiftSsaExt.program stage.core external = some stage.code := (Option.some_get (code_exists stage)).symm

theorem code_export (stage : Stage) : stage.code.tables.exports 31 32 1 = .function 0 := by
  cases stage <;> with_unfolding_all rfl

theorem optimized_differs : Stage.compacted.core ≠ Stage.lifted.core := by
  intro same
  have width := congrArg (fun p : ssa.SsaProgram => p.functions.val.map (·.blocks.val.length)) same
  change [4, 1] = [4, 2] at width
  cases width

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
