import BeamcProofs.Opt.FullPassSound.All12.SpecLoopCheckedFactsCbv

namespace BeamcProofs.Opt.FullPassSound.SpecLoopPrepCbv

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram
open BeamcProofs.Opt.FullPassSound.SpecLoopCheckedFactsCbv

/-! # Wave 3.6y Staged Optimizer Evaluation (Part 1: Prep + Round 0)

Defines the exact intermediate `opt.OptRun` states for `m:bump/1` and evaluates
Stage 1 (`opt_begin` through `opt_prepare_rounds`), `scalar_round 0` (`licm_hoisted = 2`),
and `rounds_enabled`. Splitting the heavy `cbv` stages across independent modules
keeps per-file build time and memory low on both local stations and CI. -/

/-- `m:bump/1` after `scalar_round 0` (`licm_hoisted = 2`), before `opt.spec.spec_loops`
and `opt.sink.sink_boxes` fire in `scalar_round 1`. -/
def bumpRound0Fn : ssa.SsaFunction :=
  { bumpBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 2#u32 1#i64,
              .ConstSmall 5#u32 1#i64 ] (by scalar_tac)
          term := .Jump 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .RedsCheck 1#u32,
              .UnboxI64 4#u32 1#u32 4#u32,
              .Add 3#u32 1#u32 2#u32 none,
              .CmpEq 6#u32 4#u32 5#u32 ] (by scalar_tac)
          term := .Branch 6#u32 3#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac)) },
        { id := 3#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Jump 1#u32 (alloc.vec.Vec.from [3#u32] (by scalar_tac)) },
        { id := 4#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [.Add 7#u32 1#u32 2#u32 none] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [7#u32] (by scalar_tac)) } ] (by scalar_tac) }

/-- `m:bump/1` function 0 after `scalar_round 1` (`spec_loops = 1`, `boxes_sunk = 1`,
`gvn_removed = 1`), before `opt_finish` rematerializes constants into `b4`/`b5`/`b6`. -/
def bumpRound1Fn0 : ssa.SsaFunction :=
  { bumpBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 2#u32 1#i64,
              .ConstSmall 5#u32 1#i64,
              .UnboxI64 11#u32 0#u32 6#u32 ] (by scalar_tac)
          term := .Jump 1#u32 (alloc.vec.Vec.from [11#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.from [8#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .BoxI64 1#u32 8#u32,
              .RedsCheck 1#u32,
              .UnboxI64 4#u32 1#u32 4#u32,
              .Add 9#u32 8#u32 5#u32 (some 5#u32),
              .CmpEq 6#u32 4#u32 5#u32 ] (by scalar_tac)
          term := .Branch 6#u32 3#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [.BoxI64 3#u32 9#u32] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac)) },
        { id := 3#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Jump 1#u32 (alloc.vec.Vec.from [9#u32] (by scalar_tac)) },
        { id := 4#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [.Add 7#u32 1#u32 2#u32 none] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [7#u32] (by scalar_tac)) },
        { id := 5#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [.BoxI64 10#u32 8#u32] (by scalar_tac)
          term := .TailCallDirect 1#u32 (alloc.vec.Vec.from [10#u32, 2#u32, 5#u32] (by scalar_tac)) },
        { id := 6#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .TailCallDirect 1#u32 (alloc.vec.Vec.from [0#u32, 2#u32, 5#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from
      [.Term, .Term, .Term, .Term, .I64, .I64, .Bool, .Term,
       .I64, .I64, .Term, .I64, .Term, .I64] (by scalar_tac) }

/-- Intermediate `OptRun` immediately after `opt_prepare_rounds`. -/
def bumpRunAfterPrep : opt.OptRun :=
  { p := bumpBeforeProg
    fx :=
      { vals := alloc.vec.Vec.from
          [alloc.vec.Vec.from
            [.Any, .Any, .SmallInt 1#i64 1#i64, .Any,
             .SmallInt (-576460752303423488)#i64 576460752303423487#i64,
             .SmallInt 1#i64 1#i64, .Boolean, .Any] (by scalar_tac)] (by scalar_tac)
        rets := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any] (by scalar_tac)] (by scalar_tac)
        exec := alloc.vec.Vec.from [{ words := alloc.vec.Vec.from [31#u64] (by scalar_tac) }] (by scalar_tac)
        accepted := { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) } }
    st := { bumpExpectedStats with gvn_removed := 0#u32, licm_hoisted := 0#u32, spec_loops := 0#u32, boxes_sunk := 0#u32 }
    origin := alloc.vec.Vec.from [0#u32] (by scalar_tac)
    input_bad := { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) }
    keys := alloc.vec.Vec.new _
    specs := alloc.vec.Vec.new _
    no_spec := { words := alloc.vec.Vec.from [0#u64, 0#u64] (by scalar_tac) }
    fell_back := false
    empty := false }

/-- Intermediate `OptRun` after `scalar_round 0` (`licm_hoisted = 2`). -/
def bumpRunAfterRound0 : opt.OptRun :=
  { bumpRunAfterPrep with
    p := { bumpBeforeProg with functions := alloc.vec.Vec.from [bumpRound0Fn] (by scalar_tac) }
    st := { bumpExpectedStats with gvn_removed := 0#u32, spec_loops := 0#u32, boxes_sunk := 0#u32 } }

/-- Intermediate `OptRun` after `scalar_round 1` (`spec_loops = 1`, `boxes_sunk = 1`, `gvn_removed = 1`). -/
def bumpRunAfterRound1 : opt.OptRun :=
  { p := { bumpBeforeProg with functions := alloc.vec.Vec.from [bumpRound1Fn0, bumpAfterFn1] (by scalar_tac) }
    fx :=
      { vals := alloc.vec.Vec.from
          [alloc.vec.Vec.from
            [.Any, .Any, .SmallInt 1#i64 1#i64, .Any,
             .SmallInt (-576460752303423488)#i64 576460752303423487#i64,
             .SmallInt 1#i64 1#i64, .Boolean, .Any,
             .Any, .Any, .Any,
             .SmallInt (-576460752303423488)#i64 576460752303423487#i64,
             .SmallInt (-576460752303423488)#i64 576460752303423487#i64,
             .SmallInt 1#i64 1#i64] (by scalar_tac),
           alloc.vec.Vec.from
            [.Any, .Any, .SmallInt 1#i64 1#i64, .Any,
             .SmallInt (-576460752303423488)#i64 576460752303423487#i64,
             .SmallInt 1#i64 1#i64, .Boolean, .Any, .Any] (by scalar_tac)] (by scalar_tac)
        rets := alloc.vec.Vec.from
          [alloc.vec.Vec.from [.Any] (by scalar_tac),
           alloc.vec.Vec.from [.Any] (by scalar_tac)] (by scalar_tac)
        exec := alloc.vec.Vec.from
          [{ words := alloc.vec.Vec.from [31#u64] (by scalar_tac) },
           { words := alloc.vec.Vec.from [31#u64] (by scalar_tac) }] (by scalar_tac)
        accepted := { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) } }
    st := bumpExpectedStats
    origin := alloc.vec.Vec.from [0#u32, 0#u32] (by scalar_tac)
    input_bad := { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) }
    keys := alloc.vec.Vec.new _
    specs := alloc.vec.Vec.new _
    no_spec := { words := alloc.vec.Vec.from [2#u64, 0#u64] (by scalar_tac) }
    fell_back := false
    empty := false }

/-- Intermediate `OptRun` after `scalar_round 2` (`exec` updated to `[127, 31]`). -/
def bumpRunAfterRound2 : opt.OptRun :=
  { bumpRunAfterRound1 with
    fx :=
      { bumpRunAfterRound1.fx with
        exec := alloc.vec.Vec.from
          [{ words := alloc.vec.Vec.from [127#u64] (by scalar_tac) },
           { words := alloc.vec.Vec.from [31#u64] (by scalar_tac) }] (by scalar_tac) } }

section CbvEvals

set_option maxHeartbeats 160000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
  System.Platform.numBits U32.max Usize.max Slice.clone alloc.vec.Vec.extend_from_slice
  Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1 Aeneas.Std.Option.ofResult
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail
  CbvEvalHelpers.sliceClone CbvEvalHelpers.extendFromSlice
  CbvEvalHelpers.pureEq CbvEvalHelpers.bindTcEq CbvEvalHelpers.monadBindOk
  CbvEvalHelpers.usizeMax CbvEvalHelpers.u32Max CbvEvalHelpers.scalarMax CbvEvalHelpers.scalarSize
  CbvEvalHelpers.intMax CbvEvalHelpers.intMin
  CbvEvalHelpers.isizeNumBits CbvEvalHelpers.i64NumBits CbvEvalHelpers.i32NumBits
  CbvEvalHelpers.i16NumBits CbvEvalHelpers.i8NumBits CbvEvalHelpers.i128NumBits
  CbvEvalHelpers.usizeNumBits CbvEvalHelpers.u64NumBits CbvEvalHelpers.u32NumBits
  CbvEvalHelpers.u16NumBits CbvEvalHelpers.u8NumBits CbvEvalHelpers.u128NumBits
  CbvEvalHelpers.iScalarDecEq CbvEvalHelpers.uScalarDecEq
  CbvEvalHelpers.optionOfResultOk CbvEvalHelpers.optionOfResultFail

open Lean Meta in
local cbv_simproc ↓ resolveW6yPrepBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveW6yPrepBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

theorem bumpStage1_eval :
    (do
      let r ← opt.opt_begin bumpBeforeProg emptyProgramWitness
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let val1 ← opt.opt_fold val
        let val2 ← opt.opt_checkpoint val1
        let val3 ← opt.opt_inline_tco val2
        let val4 ← opt.opt_checkpoint val3
        let val5 ← opt.opt_sroa_dualabi val4 emptyProgramWitness
        let val6 ← opt.opt_checkpoint val5
        opt.opt_prepare_rounds val6
      | core.ops.control_flow.ControlFlow.Break _ => fail .panic) = ok bumpRunAfterPrep := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem bumpRound0_eval :
    opt.scalar_round bumpRunAfterPrep 0#u32 = ok bumpRunAfterRound0 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem bumpRoundsEnabled_eval :
    opt.rounds_enabled bumpRunAfterPrep = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end CbvEvals

end BeamcProofs.Opt.FullPassSound.SpecLoopPrepCbv
