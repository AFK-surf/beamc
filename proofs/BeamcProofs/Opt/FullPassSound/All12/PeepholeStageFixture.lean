import BeamcProofs.Opt.FullPassSound.All12.MultiPassRewriteFixture
import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.FullPassSound.Fold.PeepholeExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open EmittedIsaYieldAndMultiPass (mkCoreProg afterMergeBlocksFn)
open Spec FullMachine FullSsa Extracted
open scoped OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 600000

def vector (values : List α)
    (size : values.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α :=
  alloc.vec.Vec.from values size

def makeTuple : ssa.SsaInstr := .MakeTuple 1#u32 (vector [0#u32]) false
def tupleGet : ssa.SsaInstr := .TupleGet 2#u32 1#u32 0#u32

def row (instructions : alloc.vec.Vec ssa.SsaInstr) (returned : U32) : ssa.SsaBlock :=
  ⟨0#u32, vector [0#u32], instructions, .Return (vector [returned])⟩

def beforeFn : ssa.SsaFunction :=
  { afterMergeBlocksFn with
    blocks := vector [row (vector [makeTuple, tupleGet]) 2#u32]
    val_types := vector [.Term, .Term, .Term] }

def afterFn : ssa.SsaFunction :=
  { beforeFn with blocks := vector [row (vector [makeTuple]) 0#u32] }

def input : ssa.SsaProgram := mkCoreProg beforeFn
def output : ssa.SsaProgram := mkCoreProg afterFn

def factRow : alloc.vec.Vec witness.ValFact := vector [.Any, .Any, .Any]

def facts : opt.facts.Facts :=
  { vals := vector [factRow]
    rets := vector [vector [.Any]]
    exec := vector [⟨vector [1#u64]⟩]
    accepted := ⟨vector [0#u64]⟩ }

def external : Exports := fun _ _ _ => .undefined

/-- The real scan eliminates the projection and returns its original operand. -/
theorem removes_tuple_projection : opt.fold.peephole input 0#usize facts = ok (output, facts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem verify_before : ssa.verify.verify_code beforeFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem verify_after : ssa.verify.verify_code afterFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem lower_before : ∃ source, CoreToFullSsa.program (funIndex := none) input external = some source := by
  exact ⟨_, by conv_lhs => cbv⟩

theorem lower_after : ∃ target, CoreToFullSsa.program (funIndex := none) output external = some target := by
  exact ⟨_, by conv_lhs => cbv⟩

theorem source_edges_fit {graph} (built : ssa.verify.build_segments beforeFn = ok graph) :
    graph.slist.val.length < 2 ^ 32 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs at built => cbv
    cases Result.ok_injective built
    change 0 < 2 ^ 32
    decide

theorem target_edges_fit {graph} (built : ssa.verify.build_segments afterFn = ok graph) :
    graph.slist.val.length < 2 ^ 32 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs at built => cbv
    cases Result.ok_injective built
    change 0 < 2 ^ 32
    decide

end BeamcProofs.Opt.FullPassSound.Fold.PeepholeExample
