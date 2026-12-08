import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval
import BeamcCore.Opt.Funs

namespace BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses

open Aeneas Aeneas.Std Result beamc_core
open BeamcCore.Opt

open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

/-- Concrete `BeamcCore` SSA branching function before `opt.rewrite.remove_unreachable`:
block 0 unboxes `v0` (failing to block 2 on non-i64), compares `v5 == 0`, and
branches to block 1 (returns `10`) or block 2 (returns `15`), with dead unreachable block 3. -/
def branchBeforeFn : ssa.SsaFunction :=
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
          instrs := alloc.vec.Vec.from
            [ .UnboxI64 5#u32 0#u32 2#u32,
              .ConstSmall 1#u32 0#i64,
              .CmpEq 2#u32 5#u32 1#u32 ] (by scalar_tac)
          term := .Branch 2#u32 1#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [.ConstSmall 3#u32 10#i64] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac)) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [.ConstSmall 4#u32 15#i64] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [4#u32] (by scalar_tac)) },
        { id := 3#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .I64, .Bool, .Term, .Term, .I64] (by scalar_tac) }

/-- Output of real `opt.rewrite.remove_unreachable` on `branchBeforeFn`: dead block 3 removed. -/
def branchAfterFn : ssa.SsaFunction :=
  { branchBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .UnboxI64 5#u32 0#u32 2#u32,
              .ConstSmall 1#u32 0#i64,
              .CmpEq 2#u32 5#u32 1#u32 ] (by scalar_tac)
          term := .Branch 2#u32 1#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [.ConstSmall 3#u32 10#i64] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac)) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [.ConstSmall 4#u32 15#i64] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [4#u32] (by scalar_tac)) } ] (by scalar_tac) }

/-- Real Aeneas-extracted `opt.rewrite.remove_unreachable` evaluated inside Lean
via `cbv` on `branchBeforeFn`, deleting dead block 3 and preserving both live
conditional branches. -/
theorem branchRemoveUnreachable_eval :
    opt.rewrite.remove_unreachable branchBeforeFn = ok branchAfterFn := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses
