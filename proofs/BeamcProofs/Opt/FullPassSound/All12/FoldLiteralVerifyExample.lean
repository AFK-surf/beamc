import BeamcProofs.Opt.FullPassSound.All12.FoldLiteralRunExample
import BeamcProofs.Opt.FullPassSound.Dce.Closure
import BeamcProofs.Opt.Extracted.CoreToFullSsa

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

namespace BeamcProofs.Opt.FullPassSound.FoldLiteralExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted
open scoped OptimizerFixture.Evaluation

def external : Exports := fun _ _ _ => .undefined

theorem after_verified : ssa.verify.verify_code afterFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem declarations_check : Dce.checkClosureDeclarations input output = true := by
  cbv

theorem lower_before : ∃ source, CoreToFullSsa.program (funIndex := none) input external = some source :=
  ⟨_, by conv_lhs => cbv⟩

theorem lower_after : ∃ target, CoreToFullSsa.program (funIndex := none) output external = some target :=
  ⟨_, by conv_lhs => cbv⟩

/-- Preserve a dead row through the actual Fold sweep so the following
extracted pass exercises nontrivial block compaction. -/
private def deadRow : ssa.SsaBlock :=
  ⟨1#u32, vector [], vector [], .Unreachable⟩

def beforeWithDead : ssa.SsaFunction :=
  { beforeFn with blocks := vector [row (vector [raw, boxed]), deadRow] }

def foldedWithDead : ssa.SsaFunction :=
  { afterFn with blocks := vector [row (vector [raw, folded]), deadRow] }

def inputWithDead : ssa.SsaProgram := EmittedIsaYieldAndMultiPass.mkCoreProg beforeWithDead

def foldedProgramWithDead : ssa.SsaProgram := EmittedIsaYieldAndMultiPass.mkCoreProg foldedWithDead

def initialFactsWithDead : opt.facts.Facts :=
  { initialFacts with exec := vector [⟨vector [3#u64]⟩] }

def finalFactsWithDead : opt.facts.Facts :=
  { finalFacts with exec := initialFactsWithDead.exec }

theorem folds_with_dead_row : opt.fold.fold_function inputWithDead 0#usize initialFactsWithDead true =
    ok (foldedProgramWithDead, finalFactsWithDead) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem removes_folded_dead_row : opt.rewrite.remove_unreachable foldedWithDead = ok afterFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

namespace ThreePass

private def jumpRow (instructions : alloc.vec.Vec ssa.SsaInstr) : ssa.SsaBlock :=
  { row instructions with term := .Jump 1#u32 (vector []) }

private def returnRow : ssa.SsaBlock :=
  { row (vector []) with id := 1#u32, params := vector [] }

private def lastDead : ssa.SsaBlock := { deadRow with id := 2#u32 }

def original : ssa.SsaFunction :=
  { beforeFn with blocks := vector [jumpRow (vector [raw, boxed]), returnRow, lastDead] }

def foldedFunction : ssa.SsaFunction :=
  { original with blocks := vector [jumpRow (vector [raw, folded]), returnRow, lastDead] }

def pruned : ssa.SsaFunction :=
  { foldedFunction with blocks := vector [jumpRow (vector [raw, folded]), returnRow] }

def merged : ssa.SsaFunction :=
  { afterFn with blocks := vector [row (vector [raw, folded]), deadRow] }

theorem fold_run :
    opt.fold.fold_function (EmittedIsaYieldAndMultiPass.mkCoreProg original) 0#usize initialFactsWithDead true =
      ok (EmittedIsaYieldAndMultiPass.mkCoreProg foldedFunction, finalFactsWithDead) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem remove_run : opt.rewrite.remove_unreachable foldedFunction = ok pruned := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem merge_run : opt.rewrite.merge_blocks pruned = ok (1#u32, merged) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end ThreePass

end BeamcProofs.Opt.FullPassSound.FoldLiteralExample
