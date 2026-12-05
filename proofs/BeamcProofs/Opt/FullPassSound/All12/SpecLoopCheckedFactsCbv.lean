import BeamcProofs.Opt.FullPassSound.All12.CheckedFactsBridge
import BeamcProofs.Opt.FullPassSound.All12.CbvEvalHelpers

namespace BeamcProofs.Opt.FullPassSound.SpecLoopCheckedFactsCbv

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Frontend
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram

/-! # Wave 3.6y Concrete `.beam` / `opt.wf.check_program` / `opt.facts.check` / `opt.spec.spec_loops` + `opt.sink.sink_boxes` / Emitted ISA `cbv` Evaluations

Separates the concrete definitions and `cbv` kernel evaluations for:
- Real 148-byte `.beam` binary `bumpBeamBytes` (`m:bump/1`, using `gc_bif2 '+'`,
  `is_eq_exact`, `call_only`, `return`) decoded via `beam.decode_module`
  (zero `decodeOk` hypotheses).
- Real `opt.wf.check_program bumpBeforeProg = ok (.Ok ())` and non-trivial
  `opt.facts.check bumpBeforeProg bumpFactWitness = ok bumpCheckedFacts`
  (accepting `v2 ∈ SmallInt [1, 1]`), backing the non-vacuous `CheckedFactsBridge`
  instantiation in `SpecLoopAndSinkBoxesWitnesses.lean`.
- Exact target `bumpAfterProg` (2 functions: speculative `I64` loop `fn 0` with
  overflow deopt block `b5`, bignum/non-int entry deopt block `b6`, and sunk
  `BoxI64 3 9` in exit block `b2`; plus cloned generic `Term` resume function
  `fn 1`) and `bumpExpectedStats` (`spec_loops = 1`, `boxes_sunk = 1`,
  `licm_hoisted = 2`, `gvn_removed = 1`, `fell_back = false`).
-/

set_option maxRecDepth 4096

/-- Atom table for the `m:bump/1` `spec_loops` + `sink_boxes` witness. -/
def bumpAtomTable : alloc.vec.Vec String :=
  alloc.vec.Vec.from
    ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
     "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
     "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
     "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
     "m", "bump", "erlang", "+", "load_nif"] (by scalar_tac)

/-- Frontend `Linkage` aligned with `bumpAtomTable` (`m` = 25, `bump` = 26, `erlang` = 27, `+` = 28, `load_nif` = 29). -/
def bumpLinkage : Linkage :=
  { names := bumpAtomTable.val
    builtin := fun _ _ _ => false }

/-- Real 148-byte `.beam` binary for `m:bump/1`:
```erlang
label 1
func_info m bump 1
label 2
gc_bif2 {f, 0} 1 0 {x, 0} {integer, 1} {x, 1}   %% erlang:'+'(x0, 1) -> x1
is_eq_exact {f, 3} {x, 0} {integer, 1}
move {x, 1} {x, 0}
call_only 1 {f, 2}
label 3
move {x, 1} {x, 0}
return
int_code_end
``` -/
def bumpBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x8C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x14#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x01#u8, 0x6D#u8, 0x04#u8, 0x62#u8, 0x75#u8, 0x6D#u8, 0x70#u8, 0x06#u8, 0x65#u8, 0x72#u8, 0x6C#u8, 0x61#u8,
    0x6E#u8, 0x67#u8, 0x01#u8, 0x2B#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x34#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x7D#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8,
    0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8, 0x7D#u8, 0x05#u8, 0x10#u8, 0x00#u8, 0x03#u8, 0x11#u8, 0x13#u8, 0x2B#u8,
    0x35#u8, 0x03#u8, 0x11#u8, 0x40#u8, 0x13#u8, 0x03#u8, 0x06#u8, 0x10#u8, 0x25#u8, 0x01#u8, 0x30#u8, 0x40#u8,
    0x13#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

/-- Decoded `BeamModule` for `bumpBeamBytes`. -/
def bumpBeamModule : beam.BeamModule :=
  { «name» := "m"
    atoms := alloc.vec.Vec.from ["m", "bump", "erlang", "+"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨1#u32, 1#u32, 2#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.from [⟨2#u32, 3#u32, 2#u32⟩] (by scalar_tac)
    funs := alloc.vec.Vec.new _
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    lines := alloc.vec.Vec.from [⟨0#u32, 0#u32⟩] (by scalar_tac)
    type_chunk := alloc.vec.Vec.new _
    code := alloc.vec.Vec.from
      [⟨1#u16, alloc.vec.Vec.from [.Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨125#u16, alloc.vec.Vec.from
         [.Label 0#u32, .Unsigned 1#u64, .Unsigned 0#u64, .XReg 0#u32, .LiteralInt 1#i64, .XReg 1#u32] (by scalar_tac)⟩,
       ⟨43#u16, alloc.vec.Vec.from [.Label 3#u32, .XReg 0#u32, .LiteralInt 1#i64] (by scalar_tac)⟩,
       ⟨64#u16, alloc.vec.Vec.from [.XReg 1#u32, .XReg 0#u32] (by scalar_tac)⟩,
       ⟨6#u16, alloc.vec.Vec.from [.Unsigned 1#u64, .Label 2#u32] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 3#u64] (by scalar_tac)⟩,
       ⟨64#u16, alloc.vec.Vec.from [.XReg 1#u32, .XReg 0#u32] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
    max_opcode := 125#u32
    label_count := 4#u32
    function_count := 1#u32
    locals := alloc.vec.Vec.new _
    strings := alloc.vec.Vec.new _
    line_files := alloc.vec.Vec.from ["m.erl"] (by scalar_tac)
    meta_chunk := alloc.vec.Vec.new _
    attr_chunk := alloc.vec.Vec.new _
    cinf_chunk := alloc.vec.Vec.new _
    on_load := none
    nifs := alloc.vec.Vec.new _
    code_format := 0#u32 }

/-- `m:bump/1` CoreSSA function before `opt.optimize_program_with_stats`:
natural loop `b1(v1)` with preheader `b0(v0)` and `Term` `Add 3 1 2 none`,
fixnum check `UnboxI64 4 1 (fail := b4)`, exit `b2: Return [3]`, backedge
`b3: Jump b1 [3]`, and bignum/non-int fallback `b4: Add 7 1 2; Return [7]`. -/
def bumpBeforeFn : ssa.SsaFunction :=
  { id := 0#u32
    mod_atom := 25#u32
    fun_atom := 26#u32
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
          instrs := alloc.vec.Vec.from
            [ .RedsCheck 1#u32,
              .ConstSmall 2#u32 1#i64,
              .UnboxI64 4#u32 1#u32 4#u32,
              .Add 3#u32 1#u32 2#u32 none,
              .ConstSmall 5#u32 1#i64,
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
          term := .Return (alloc.vec.Vec.from [7#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term, .Term, .I64, .I64, .Bool, .Term] (by scalar_tac) }

/-- `m:bump/1` function 0 after real `opt.optimize_program_with_stats`:
- `opt.licm` hoists constants out of loop header `b1` into `b0` (`licm_hoisted = 2`);
- `opt.spec.spec_loops` specializes `b1` to raw `I64` (`Add 9 8 5 (some 5)` with
  overflow deopt block `b5` and preheader bignum/non-int deopt block `b6`, both
  tail-calling cloned resume worker `fn 1`, `spec_loops = 1`);
- `opt.sink.sink_boxes` sinks `BoxI64 3 9` out of loop header `b1` into exit
  block `b2` (`boxes_sunk = 1`). -/
def bumpAfterFn0 : ssa.SsaFunction :=
  { bumpBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 5#u32 1#i64,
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
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 14#u32 1#i64,
              .Add 7#u32 1#u32 14#u32 none ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [7#u32] (by scalar_tac)) },
        { id := 5#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from
            [ .BoxI64 10#u32 8#u32,
              .ConstSmall 15#u32 1#i64,
              .ConstSmall 16#u32 1#i64 ] (by scalar_tac)
          term := .TailCallDirect 1#u32 (alloc.vec.Vec.from [10#u32, 15#u32, 16#u32] (by scalar_tac)) },
        { id := 6#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 17#u32 1#i64,
              .ConstSmall 18#u32 1#i64 ] (by scalar_tac)
          term := .TailCallDirect 1#u32 (alloc.vec.Vec.from [0#u32, 17#u32, 18#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from
      [.Term, .Term, .Term, .Term, .I64, .I64, .Bool, .Term,
       .I64, .I64, .Term, .I64, .Term, .I64, .Term, .Term, .I64, .Term, .I64] (by scalar_tac) }

/-- Cloned generic `Term` resume worker (`fn 1`, `conv = .UnboxedWorker`) created
by `opt.spec.spec_loops` as the exact overflow / bignum deopt target. -/
def bumpAfterFn1 : ssa.SsaFunction :=
  { id := 1#u32
    mod_atom := 25#u32
    fun_atom := 26#u32
    arity := 3#u16
    conv := .UnboxedWorker
    param_types := alloc.vec.Vec.from [.Term, .Term, .I64] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [8#u32, 2#u32, 5#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Jump 1#u32 (alloc.vec.Vec.from [8#u32] (by scalar_tac)) },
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
          term := .Return (alloc.vec.Vec.from [7#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term, .Term, .I64, .I64, .Bool, .Term, .Term] (by scalar_tac) }

/-- `BeamcCore` SSA program before `opt.optimize_program_with_stats`. -/
def bumpBeforeProg : ssa.SsaProgram :=
  { functions := alloc.vec.Vec.from [bumpBeforeFn] (by scalar_tac)
    atom_table := bumpAtomTable
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    exports := alloc.vec.Vec.from [(25#u32, 26#u32, 1#u32, 0#u32)] (by scalar_tac)
    on_load := alloc.vec.Vec.new _ }

/-- `BeamcCore` SSA program after `opt.optimize_program_with_stats` (`spec_loops` + `sink_boxes`). -/
def bumpAfterProg : ssa.SsaProgram :=
  { bumpBeforeProg with
    functions := alloc.vec.Vec.from [bumpAfterFn0, bumpAfterFn1] (by scalar_tac) }

/-- Exact `OptStats` returned by `opt.optimize_program_with_stats` on
`bumpBeforeProg` + `emptyProgramWitness`: `spec_loops = 1`, `boxes_sunk = 1`,
`licm_hoisted = 2`, `gvn_removed = 1`, `fell_back = false`. -/
def bumpExpectedStats : opt.OptStats :=
  { facts_accepted := 0#u32
    facts_rejected := 0#u32
    inlined := 0#u32
    tco_loops := 0#u32
    sroa_sites := 0#u32
    dual_abi := 0#u32
    gvn_removed := 1#u32
    licm_hoisted := 2#u32
    unboxed := 0#u32
    sroa_phis := 0#u32
    spec_loops := 1#u32
    escape :=
      { stack_alloc := 0#u32
        move_on_send := 0#u32
        inplace_reuse_verified := 0#u32
        rejected := 0#u32 }
    flags_cleared := 0#u32
    bs_starts_hoisted := 0#u32
    spec_returns := 0#u32
    boxes_sunk := 1#u32
    fell_back := false }

/-- Non-trivial `FuncFactsWitness` for `bumpBeforeProg`: certifies
`v2 ∈ SmallInt [1, 1]`. -/
def bumpFactWitness : Slice witness.FuncFactsWitness :=
  Slice.from
    [ { func := 0#u32
        vals := alloc.vec.Vec.from
          [.Any, .Any, .SmallInt 1#i64 1#i64, .Any, .Any, .Any, .Any, .Any] (by scalar_tac)
        rets := alloc.vec.Vec.from [.Any] (by scalar_tac) } ] (by scalar_tac)

/-- Exact checked `opt.facts.Facts` table returned by real `opt.facts.check` on
`bumpBeforeProg` + `bumpFactWitness` (`accepted = {0}`, `exec = {0,1,2,3,4}`,
`v2 ∈ SmallInt [1, 1]`). -/
def bumpCheckedFacts : opt.facts.Facts :=
  { vals := alloc.vec.Vec.from
      [alloc.vec.Vec.from
        [.Any, .Any, .SmallInt 1#i64 1#i64, .Any, .Any, .Any, .Any, .Any] (by scalar_tac)] (by scalar_tac)
    rets := alloc.vec.Vec.from
      [alloc.vec.Vec.from [.Any] (by scalar_tac)] (by scalar_tac)
    exec := alloc.vec.Vec.from
      [{ words := alloc.vec.Vec.from [31#u64] (by scalar_tac) }] (by scalar_tac)
    accepted := { words := alloc.vec.Vec.from [1#u64] (by scalar_tac) } }

theorem bumpAfterProg_ne_bumpBeforeProg : bumpAfterProg ≠ bumpBeforeProg := by
  intro h
  have hlen := congrArg (fun p => p.functions.val.length) h
  simp [bumpAfterProg, bumpBeforeProg] at hlen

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
local cbv_simproc ↓ resolveW6yBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveW6yBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

/-- Zero-`decodeOk` real `.beam` binary decoding via `beam.decode_module` (`cbv`). -/
theorem bumpBeamBytes_decode :
    beam.decode_module bumpBeamBytes = ok (core.result.Result.Ok bumpBeamModule) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `opt.wf.check_program` on `bumpBeforeProg`. -/
theorem bumpWf_eval :
    opt.wf.check_program bumpBeforeProg = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `opt.facts.check` on `bumpBeforeProg` + `bumpFactWitness`,
accepting `v2 ∈ SmallInt [1, 1]` with `accepted = {0}` and `exec = {0,1,2,3,4}`. -/
theorem bumpFactsCheck_eval :
    opt.facts.check bumpBeforeProg bumpFactWitness = ok bumpCheckedFacts := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `ssa.verify.verify_code` on `bumpBeforeFn`. -/
theorem bumpVerifyCode_eval :
    ssa.verify.verify_code bumpBeforeFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end CbvEvals

end BeamcProofs.Opt.FullPassSound.SpecLoopCheckedFactsCbv
