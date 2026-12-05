import BeamcProofs.Opt.FullPassSound.All12.SpecLoopPrepCbv

namespace BeamcProofs.Opt.FullPassSound.SpecLoopRound1Cbv

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.SpecLoopCheckedFactsCbv
open BeamcProofs.Opt.FullPassSound.SpecLoopPrepCbv

/-! # Wave 3.6y Staged Optimizer Evaluation (Part 2: `scalar_round 1` — `spec_loops = 1`, `boxes_sunk = 1`, `gvn_removed = 1`) -/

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
local cbv_simproc ↓ resolveW6yR1Bits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveW6yR1BitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

/-- Intermediate `fn 0` right after `opt.scalar_spec` in Round 1 (`spec_loops = 1`),
before `opt.scalar_post` runs `gvn` (`gvn_removed = 1`) and `sink_boxes` (`boxes_sunk = 1`). -/
private def bumpR1Spec0Fn0 : ssa.SsaFunction :=
  { bumpRound1Fn0 with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 2#u32 1#i64,
              .ConstSmall 5#u32 1#i64,
              .UnboxI64 11#u32 0#u32 6#u32,
              .ConstSmall 13#u32 1#i64 ] (by scalar_tac)
          term := .Jump 1#u32 (alloc.vec.Vec.from [11#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.from [8#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .BoxI64 1#u32 8#u32,
              .RedsCheck 1#u32,
              .UnboxI64 4#u32 1#u32 4#u32,
              .Add 9#u32 8#u32 13#u32 (some 5#u32),
              .BoxI64 3#u32 9#u32,
              .CmpEq 6#u32 4#u32 5#u32 ] (by scalar_tac)
          term := .Branch 6#u32 3#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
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
          term := .TailCallDirect 1#u32 (alloc.vec.Vec.from [0#u32, 2#u32, 5#u32] (by scalar_tac)) } ] (by scalar_tac) }

/-- Intermediate `OptRun` right after `opt.scalar_spec` on `fn 0` in Round 1. -/
private def bumpRunR1AfterSpec0 : opt.OptRun :=
  { bumpRunAfterRound1 with
    p := { bumpBeforeProg with functions := alloc.vec.Vec.from [bumpR1Spec0Fn0, bumpAfterFn1] (by scalar_tac) }
    st := { bumpExpectedStats with gvn_removed := 0#u32, boxes_sunk := 0#u32 } }

private theorem bumpR1_pre0 :
    opt.scalar_pre bumpRunAfterRound0.p bumpRunAfterRound0.fx 0#usize bumpRunAfterRound0.st =
      ok (bumpRunAfterRound0.p, bumpRunAfterRound0.fx, bumpRunAfterRound0.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_spec0 :
    opt.scalar_spec bumpRunAfterRound0 0#usize = ok bumpRunR1AfterSpec0 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_post0 :
    opt.scalar_post bumpRunR1AfterSpec0.p bumpRunR1AfterSpec0.fx 0#usize bumpRunR1AfterSpec0.st =
      ok (bumpRunAfterRound1.p, bumpRunAfterRound1.fx, bumpRunAfterRound1.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem bumpR1_pre1 :
    opt.scalar_pre bumpRunAfterRound1.p bumpRunAfterRound1.fx 1#usize bumpRunAfterRound1.st =
      ok (bumpRunAfterRound1.p, bumpRunAfterRound1.fx, bumpRunAfterRound1.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_spec1 :
    opt.scalar_spec bumpRunAfterRound1 1#usize = ok bumpRunAfterRound1 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem bumpR1_post1 :
    opt.scalar_post bumpRunAfterRound1.p bumpRunAfterRound1.fx 1#usize bumpRunAfterRound1.st =
      ok (bumpRunAfterRound1.p, bumpRunAfterRound1.fx, bumpRunAfterRound1.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_end :
    opt.opt_end_round bumpRunAfterRound1 1#u32 = ok bumpRunAfterRound1 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_add0 : 0#usize + 1#usize = ok 1#usize := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_add1 : 1#usize + 1#usize = ok 2#usize := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_len0 : alloc.vec.Vec.len bumpRunAfterRound0.p.functions = 1#usize := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_len1 : alloc.vec.Vec.len bumpRunAfterRound1.p.functions = 2#usize := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_lt01 : (0#usize < 1#usize) := by
  rcases System.Platform.numBits_eq with h | h <;> decide

private theorem bumpR1_lt12 : (1#usize < 2#usize) := by
  rcases System.Platform.numBits_eq with h | h <;> decide

private theorem bumpR1_not_lt22 : ¬ (2#usize < 2#usize) := by
  rcases System.Platform.numBits_eq with h | h <;> decide

/-- `scalar_round 1` on `bumpRunAfterRound0`: fires `opt.spec.spec_loops`
(`spec_loops = 1`, cloning generic `Term` resume worker `fn 1` with overflow deopt
block `b5` and preheader deopt block `b6`), `opt.sink.sink_boxes` (`boxes_sunk = 1`,
sinking `BoxI64 3 9` into exit block `b2`), and `opt.gvn` (`gvn_removed = 1`). -/
theorem bumpRound1_eval :
    opt.scalar_round bumpRunAfterRound0 1#u32 = ok bumpRunAfterRound1 := by
  have hstep0 : opt.scalar_round_loop.body 1#u32 bumpRunAfterRound0 0#usize =
      ok (ControlFlow.cont (bumpRunAfterRound1, 1#usize)) := by
    unfold opt.scalar_round_loop.body
    simp only [bumpR1_len0, bumpR1_lt01, ↓reduceIte, bumpR1_pre0, Aeneas.Std.bind_ok]
    change (do
      let run1 ← opt.scalar_spec bumpRunAfterRound0 0#usize
      let (sp1, f1, os1) ← opt.scalar_post run1.p run1.fx 0#usize run1.st
      let i2 ← 0#usize + 1#usize
      ok (ControlFlow.cont ({ run1 with p := sp1, fx := f1, st := os1 }, i2))) = _
    simp only [bind_tc_eq, bumpR1_spec0, Aeneas.Std.bind_ok, bumpR1_post0, bumpR1_add0]
    rfl
  have hstep1 : opt.scalar_round_loop.body 1#u32 bumpRunAfterRound1 1#usize =
      ok (ControlFlow.cont (bumpRunAfterRound1, 2#usize)) := by
    unfold opt.scalar_round_loop.body
    simp only [bumpR1_len1, bumpR1_lt12, ↓reduceIte, bumpR1_pre1, Aeneas.Std.bind_ok]
    change (do
      let run1 ← opt.scalar_spec bumpRunAfterRound1 1#usize
      let (sp1, f1, os1) ← opt.scalar_post run1.p run1.fx 1#usize run1.st
      let i2 ← 1#usize + 1#usize
      ok (ControlFlow.cont ({ run1 with p := sp1, fx := f1, st := os1 }, i2))) = _
    simp only [bind_tc_eq, bumpR1_spec1, Aeneas.Std.bind_ok, bumpR1_post1, bumpR1_add1]
  have hstep2 : opt.scalar_round_loop.body 1#u32 bumpRunAfterRound1 2#usize =
      ok (ControlFlow.done (bumpRunAfterRound1.p.atom_table, bumpRunAfterRound1.p.functions,
        bumpRunAfterRound1.p.exports, bumpRunAfterRound1.p.literals, bumpRunAfterRound1.p.on_load,
        bumpRunAfterRound1.p.records, bumpRunAfterRound1.fx, bumpRunAfterRound1.st,
        bumpRunAfterRound1.origin, bumpRunAfterRound1.input_bad, bumpRunAfterRound1.keys,
        bumpRunAfterRound1.specs, bumpRunAfterRound1.no_spec, bumpRunAfterRound1.fell_back,
        bumpRunAfterRound1.empty)) := by
    unfold opt.scalar_round_loop.body
    simp only [bumpR1_len1, bumpR1_not_lt22, ↓reduceIte]
  unfold opt.scalar_round opt.scalar_round_loop
  rw [Aeneas.Std.loop.eq_1]
  simp only [hstep0, Aeneas.Std.bind_ok]
  rw [Aeneas.Std.loop.eq_1]
  simp only [hstep1, Aeneas.Std.bind_ok]
  rw [Aeneas.Std.loop.eq_1]
  simp only [hstep2, Aeneas.Std.bind_ok]
  exact bumpR1_end

end CbvEvals

end BeamcProofs.Opt.FullPassSound.SpecLoopRound1Cbv
