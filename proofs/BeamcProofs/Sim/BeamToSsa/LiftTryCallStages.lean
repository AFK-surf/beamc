import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture
import BeamcProofs.Sim.BeamToSsa.LiftParallel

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

private def callerBody (failure : ssa.BlockId) : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32, .ConstNil 4#u32,
    .CallDirect (vec [5#u32]) 1#u32 (vec [4#u32]) (some failure)], .Return (vec [5#u32])⟩

private def callerHandler (id : ssa.BlockId) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.Prim (vec [6#u32, 7#u32, 8#u32]) .GetException (vec []) none],
    .Return (vec [0#u32])⟩

def mergedCaller : ssa.SsaFunction :=
  { caller with blocks := vec [callerBody 3#u32, ⟨1#u32, vec [], vec [], .Unreachable⟩,
    ⟨2#u32, vec [], vec [], .Unreachable⟩, callerHandler 3#u32] }

def compactedCaller : ssa.SsaFunction :=
  { caller with blocks := vec [callerBody 1#u32, callerHandler 1#u32] }

theorem merge_caller : opt.rewrite.merge_blocks caller = ok (2#u32, mergedCaller) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem compact_caller : opt.rewrite.remove_unreachable mergedCaller = ok compactedCaller := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

inductive Stage where
  | lifted | merged | compacted
  deriving DecidableEq

def Stage.core : Stage → ssa.SsaProgram
  | .lifted => TryCall.core atomVector
  | .merged => { TryCall.core atomVector with functions := vec [mergedCaller, mergedCallee] }
  | .compacted => { TryCall.core atomVector with functions := vec [compactedCaller, compactedCallee] }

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
  change [2, 1] = [4, 2] at width
  cases width

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
