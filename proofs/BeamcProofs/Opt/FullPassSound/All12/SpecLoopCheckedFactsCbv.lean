import BeamcProofs.Opt.FullPassSound.All12.CheckedFactsBridge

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
- Real `encode.aarch64.emit_ops` and `encode.x86_64.emit_ops` on `bumpMachOps`.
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

/-- Real 1-op machine code for `m:bump(1)` (`MovRI 0 3`). -/
def bumpMachOps : Slice mach.MachOp :=
  Slice.from [.MovRI 0#u8 3#u64] (by scalar_tac)

/-- Exact 4-byte AArch64 machine code emitted for `bumpMachOps` (`mov x0, #3`). -/
def bumpA64Bytes : List U8 := [0x60#u8, 0x00#u8, 0x80#u8, 0xD2#u8]

/-- Exact 5-byte x86-64 machine code emitted for `bumpMachOps` (`mov eax, 3`). -/
def bumpX86Bytes : List U8 := [0xB8#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8]

section CbvEvals

set_option maxHeartbeats 160000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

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

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone
  alloc.vec.Vec.extend_from_slice

private def w6yCloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (w6yCloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem w6yCloneList_eq {T : Type} (c : T → Result T) (l : List T) :
    w6yCloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [w6yCloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [w6yCloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem w6ySliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (w6yCloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, w6yCloneList_eq, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]

@[local cbv_eval] private theorem w6yExtendFromSlice {T : Type}
    (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T) :
    alloc.vec.Vec.extend_from_slice inst v s =
      if _h : v.length + s.length ≤ Usize.max then
        Aeneas.Std.bind (w6yCloneList inst.clone s.val) (fun l' =>
          if h' : v.val.length + l'.length ≤ Usize.max then
            ok (alloc.vec.Vec.from (v.val ++ l') (by simpa [List.length_append] using h'))
          else fail .panic)
      else fail .panic := by
  unfold alloc.vec.Vec.extend_from_slice List.clone
  split
  · rename_i h
    rw [bind_tc_eq, w6yCloneList_eq, Aeneas.Std.bind_assoc]
    congr 1; funext l'
    have hlen : v.val.length + l'.val.length ≤ Usize.max := by simpa [l'.property] using h
    simp [Aeneas.Std.bind_ok, hlen]
  · rfl

@[local cbv_eval] private theorem w6yPureEq {α : Type} (x : α) : (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem w6yBindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem w6yMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem w6yUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem w6yU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem w6yScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem w6yScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem w6yIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem w6yIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
@[local cbv_eval] private theorem w6yIsizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6yI64NumBits : IScalarTy.I64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6yI32NumBits : IScalarTy.I32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6yI16NumBits : IScalarTy.I16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6yI8NumBits : IScalarTy.I8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6yI128NumBits : IScalarTy.I128.numBits = 128 := rfl
@[local cbv_eval] private theorem w6yUsizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6yU64NumBits : UScalarTy.U64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6yU32NumBits : UScalarTy.U32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6yU16NumBits : UScalarTy.U16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6yU8NumBits : UScalarTy.U8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6yU128NumBits : UScalarTy.U128.numBits = 128 := rfl
attribute [local cbv_opaque] Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1
@[local cbv_eval] private theorem w6yIScalarDecEq (ty : IScalarTy) (a b : IScalar ty) :
    Aeneas.Std.instDecidableEqIScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
@[local cbv_eval] private theorem w6yUScalarDecEq (ty : UScalarTy) (a b : UScalar ty) :
    Aeneas.Std.instDecidableEqUScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
attribute [local cbv_opaque] Aeneas.Std.Option.ofResult
@[local cbv_eval] private theorem w6yOptionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by simp [Aeneas.Std.Option.ofResult]
@[local cbv_eval] private theorem w6yOptionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by simp [Aeneas.Std.Option.ofResult]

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

/-- Real AArch64 emitted machine-code bytes for `bumpMachOps` (`mov x0, #3`, 4 bytes). -/
theorem bumpA64_emit_eval :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ bumpMachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, bumpA64Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real x86-64 emitted machine-code bytes for `bumpMachOps` (`mov eax, 3`, 5 bytes). -/
theorem bumpX86_emit_eval :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ bumpMachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, bumpX86Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end CbvEvals

end BeamcProofs.Opt.FullPassSound.SpecLoopCheckedFactsCbv
