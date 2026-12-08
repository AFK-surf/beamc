import BeamcProofs.Opt.FullPassSound.All12.MultiPassRewriteFixture
import BeamcProofs.Opt.FullPassSound.Licm.Production

namespace BeamcProofs.Opt.FullPassSound.Licm.ProductionExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open EmittedIsaYieldAndMultiPass (mkCoreProg afterMergeBlocksFn)
open scoped OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

private def vector (values : List α)
    (size : values.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α :=
  alloc.vec.Vec.from values size

def deadConstant : ssa.SsaInstr := .ConstSmall 1#u32 41#i64

def entryRow (instructions : List ssa.SsaInstr)
    (size : instructions.length ≤ Usize.max) : ssa.SsaBlock :=
  ⟨0#u32, vector [0#u32], vector instructions size, .Jump 1#u32 (vector [])⟩

def loopRow (instructions : List ssa.SsaInstr)
    (size : instructions.length ≤ Usize.max) : ssa.SsaBlock :=
  ⟨1#u32, vector [], vector instructions size, .Jump 1#u32 (vector [])⟩

def beforeFn : ssa.SsaFunction :=
  { afterMergeBlocksFn with
    blocks := vector [entryRow [] (by scalar_tac), loopRow [.RedsCheck 1#u32, deadConstant] (by scalar_tac)] }

def afterFn : ssa.SsaFunction :=
  { beforeFn with
    blocks := vector [entryRow [deadConstant] (by scalar_tac), loopRow [.RedsCheck 1#u32] (by scalar_tac)] }

def input : ssa.SsaProgram := mkCoreProg beforeFn
def output : ssa.SsaProgram := mkCoreProg afterFn

def facts : opt.facts.Facts :=
  { vals := vector [vector [.Any, .Any]]
    rets := vector [vector [.Any]]
    exec := vector [⟨vector [3#u64]⟩]
    accepted := ⟨vector [0#u64]⟩ }

theorem hoists_constant : opt.licm.licm input 0#usize facts = ok (1#u32, output, facts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

def body : opt.util.BitSet := ⟨vector [2#u64]⟩
def candidates : CandidatePositions := vector [(1#u32, 1#u32)]

def graph : opt.cfg.Cfg :=
  { succs := vector [vector [1#u32], vector [1#u32]]
    preds := vector [vector [], vector [0#u32, 1#u32]]
    rpo := vector [0#u32, 1#u32]
    rpo_index := vector [0#u32, 1#u32]
    idom := vector [0#u32, 0#u32]
    dom_pre := vector [0#u32, 1#u32]
    dom_last := vector [1#u32, 1#u32] }

def loops : opt.cfg.Loops :=
  { headers := vector [1#u32], bodies := vector [body], depth := vector [0#u32, 1#u32] }

end BeamcProofs.Opt.FullPassSound.Licm.ProductionExample
