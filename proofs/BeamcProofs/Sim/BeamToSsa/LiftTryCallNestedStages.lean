import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedFixture
import BeamcProofs.Sim.BeamToSsa.LiftTryCallStages

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

def compactedMiddle : ssa.SsaFunction :=
  { forward with blocks := vec [⟨0#u32, vec [0#u32],
      vec [.RedsCheck 1#u32, .CallDirect (vec [3#u32]) 2#u32 (vec [0#u32]) none], .Return (vec [3#u32])⟩] }

def mergedMiddle : ssa.SsaFunction :=
  { compactedMiddle with blocks := vec [compactedMiddle.blocks.val[0], ⟨1#u32, vec [], vec [], .Unreachable⟩] }

def mergedFault : ssa.SsaFunction := { mergedCallee with id := 2#u32, fun_atom := 36#u32 }
def compactedFault : ssa.SsaFunction := { compactedCallee with id := 2#u32, fun_atom := 36#u32 }

theorem merge_middle : opt.rewrite.merge_blocks forward = ok (1#u32, mergedMiddle) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem compact_middle : opt.rewrite.remove_unreachable mergedMiddle = ok compactedMiddle := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem merge_fault : opt.rewrite.merge_blocks fault = ok (1#u32, mergedFault) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem compact_fault : opt.rewrite.remove_unreachable mergedFault = ok compactedFault := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

def stageCore : Stage → ssa.SsaProgram
  | .lifted => core
  | .merged => { core with functions := vec [mergedCaller, mergedMiddle, mergedFault] }
  | .compacted => { core with functions := vec [compactedCaller, compactedMiddle, compactedFault] }

private theorem code_exists (stage : Stage) :
    (LiftSsaExt.program (funIndex := none) (stageCore stage) external).isSome = true := by
  cases stage <;> with_unfolding_all rfl

def code (stage : Stage) : LiftSsaExt.Program :=
  (LiftSsaExt.program (funIndex := none) (stageCore stage) external).get (code_exists stage)

theorem code_projected (stage : Stage) :
    LiftSsaExt.program (funIndex := none) (stageCore stage) external = some (code stage) := (Option.some_get (code_exists stage)).symm

theorem code_export (stage : Stage) : (code stage).tables.exports 31 32 1 = .function 0 := by
  cases stage <;> with_unfolding_all rfl

theorem optimized_differs : stageCore .compacted ≠ stageCore .lifted := by
  intro same
  have rows := congrArg (fun program : ssa.SsaProgram => program.functions.val.map (·.blocks.val.length)) same
  change [2, 1, 1] = [4, 2, 2] at rows
  cases rows

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
