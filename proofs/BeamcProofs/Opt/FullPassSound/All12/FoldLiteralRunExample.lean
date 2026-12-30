import BeamcProofs.Opt.FullPassSound.All12.MultiPassRewriteFixture
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

namespace BeamcProofs.Opt.FullPassSound.FoldLiteralExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open EmittedIsaYieldAndMultiPass (mkCoreProg afterMergeBlocksFn)
open scoped OptimizerFixture.Evaluation

def vector (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α := alloc.vec.Vec.from xs fits

def raw : ssa.SsaInstr := .ConstSmall 1#u32 41#i64
def boxed : ssa.SsaInstr := .BoxI64 2#u32 1#u32
def folded : ssa.SsaInstr := .ConstSmall 2#u32 41#i64

def row (instructions : alloc.vec.Vec ssa.SsaInstr) : ssa.SsaBlock :=
  ⟨0#u32, vector [0#u32], instructions, .Return (vector [2#u32])⟩

def beforeFn : ssa.SsaFunction :=
  { afterMergeBlocksFn with
    blocks := vector [row (vector [raw, boxed])]
    val_types := vector [.Term, .I64, .Term] }

def afterFn : ssa.SsaFunction :=
  { beforeFn with blocks := vector [row (vector [raw, folded])] }

def input : ssa.SsaProgram := mkCoreProg beforeFn
def output : ssa.SsaProgram := mkCoreProg afterFn

def initialFacts : opt.facts.Facts :=
  { vals := vector [vector [.Any, .Any, .Any]]
    rets := vector [vector [.Any]]
    exec := vector [⟨vector [1#u64]⟩]
    accepted := ⟨vector [0#u64]⟩ }

def finalFacts : opt.facts.Facts :=
  { initialFacts with vals := vector [vector [.Any, .SmallInt 41#i64 41#i64, .SmallInt 41#i64 41#i64]] }

/-- The extracted fold replaces the raw-literal box by a tagged constant. -/
theorem folds_box : opt.fold.fold_function input 0#usize initialFacts false = ok (output, finalFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Opt.FullPassSound.FoldLiteralExample
