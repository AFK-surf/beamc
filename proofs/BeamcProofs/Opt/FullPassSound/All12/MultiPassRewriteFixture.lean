import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval
import BeamcCore.Opt.Funs
import BeamcProofs.Opt.Extracted.ValidatedSteps

namespace BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass

open Aeneas Aeneas.Std Result beamc_core
open BeamcCore.Opt

open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

/-- 3-block `ssa.SsaFunction` with:
- unreachable dead block `id = 2` (deleted by `opt.rewrite.remove_unreachable`),
- single-predecessor block parameter `1` forwarded from `0` (forwarded by `opt.rewrite.forward_single_pred_params`),
- unconditional jump chain `0 → 1` (merged by `opt.rewrite.merge_blocks`). -/
def multiPassCoreFn : ssa.SsaFunction :=
  { id := 0#u32
    mod_atom := 0#u32
    fun_atom := 1#u32
    arity := 1#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Jump 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

/-- Output of Stage 2 (`opt.rewrite.remove_unreachable`): 2 blocks (dead block 2 deleted),
still carrying single-predecessor block parameter `1` on block 1. -/
def afterRemoveUnreachableFn : ssa.SsaFunction :=
  { id := 0#u32
    mod_atom := 0#u32
    fun_atom := 1#u32
    arity := 1#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Jump 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

/-- Output of Stage 3 (`opt.rewrite.forward_single_pred_params`): 2 blocks with
block parameter `1` forwarded to `0` and edge argument list cleared. -/
def afterForwardParamsFn : ssa.SsaFunction :=
  { id := 0#u32
    mod_atom := 0#u32
    fun_atom := 1#u32
    arity := 1#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Jump 1#u32 (alloc.vec.Vec.new _) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

/-- Output of Stage 4 (`opt.rewrite.merge_blocks`): block 0's `Jump 1 []` is merged
with block 1's `Return [0]`, leaving block 1 as an empty `Unreachable` shell. -/
def afterMergeBlocksFn : ssa.SsaFunction :=
  { id := 0#u32
    mod_atom := 0#u32
    fun_atom := 1#u32
    arity := 1#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Unreachable } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

def mkCoreProg (f : ssa.SsaFunction) : ssa.SsaProgram :=
  { atom_table := alloc.vec.Vec.from ["m", "f", "erlang", "load_nif"] (by scalar_tac)
    functions := alloc.vec.Vec.from [f] (by scalar_tac)
    exports := alloc.vec.Vec.from [(0#u32, 1#u32, 1#u32, 0#u32)] (by scalar_tac)
    literals := alloc.vec.Vec.new _
    on_load := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _ }

theorem multiPass_remove_unreachable_run :
    opt.rewrite.remove_unreachable multiPassCoreFn = ok afterRemoveUnreachableFn := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem multiPass_forward_params_run :
    opt.rewrite.forward_single_pred_params afterRemoveUnreachableFn BeamcProofs.Opt.Extracted.ValidatedSteps.offStats =
      ok (1#u32, afterForwardParamsFn, BeamcProofs.Opt.Extracted.ValidatedSteps.offStats) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem multiPass_merge_blocks_run :
    opt.rewrite.merge_blocks afterForwardParamsFn = ok (1#u32, afterMergeBlocksFn) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
