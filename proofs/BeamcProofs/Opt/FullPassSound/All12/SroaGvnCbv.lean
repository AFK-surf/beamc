import BeamcProofs.Opt.FullPassSound.All12.RealOptimizeProgram

namespace BeamcProofs.Opt.FullPassSound.SroaGvnCbv

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Frontend
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram

/-! # Wave 3.6w Part 1: Concrete `.beam` / `opt.optimize_program_with_stats` (`sroa` + `gvn`) / Emitted ISA `cbv` Evaluations

Separates the concrete definitions and `cbv` kernel evaluations for the
multi-function `opt.sroa` + `opt.gvn` witness (`sroaGvnBeamBytes` →
`sroaBeforeProg` → `sroaAfterProg`, `stats.sroa_sites = 1`,
`stats.gvn_removed = 1`, `stats.fell_back = false`) from the end-to-end
dual-ISA `All12` simulation proofs in `SroaGvnAndDualAbiWitnesses.lean`. -/

set_option maxRecDepth 4096

/-- Atom table for the 2-function `sroa` + `gvn` witness (`m:main/1` calling `m:pair/1`). -/
def sroaAtomTable : alloc.vec.Vec String :=
  alloc.vec.Vec.from
    ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
     "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
     "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
     "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
     "m", "main", "pair", "erlang", "+", "load_nif"] (by scalar_tac)

/-- Frontend `Linkage` aligned with `sroaAtomTable` (`m` = 25, `main` = 26, `pair` = 27). -/
def sroaLinkage : Linkage :=
  { names := sroaAtomTable.val
    builtin := fun _ _ _ => false }

/-- Real 184-byte `.beam` binary for module `m` with two functions:
- `m:main/1` (exported at label 2): calls `m:pair/1`, unpacks `{X, 15}` via
  `get_tuple_element`, computes duplicate `X + 15` twice via `gc_bif2 erlang:'+'/2`,
  and returns `(X + 15) + (X + 15)`.
- `m:pair/1` (local at label 4): constructs `{X, 15}` via `put_tuple2` and returns. -/
def sroaGvnBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB0#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x19#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x05#u8,
    0x01#u8, 0x6D#u8, 0x04#u8, 0x6D#u8, 0x61#u8, 0x69#u8, 0x6E#u8, 0x04#u8, 0x70#u8, 0x61#u8, 0x69#u8, 0x72#u8,
    0x06#u8, 0x65#u8, 0x72#u8, 0x6C#u8, 0x61#u8, 0x6E#u8, 0x67#u8, 0x01#u8, 0x2B#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x4D#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xA4#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x05#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8,
    0x04#u8, 0x10#u8, 0x45#u8, 0x42#u8, 0x03#u8, 0x00#u8, 0x13#u8, 0x42#u8, 0x03#u8, 0x10#u8, 0x23#u8, 0x7D#u8,
    0x05#u8, 0x30#u8, 0x00#u8, 0x13#u8, 0x23#u8, 0x33#u8, 0x7D#u8, 0x05#u8, 0x40#u8, 0x00#u8, 0x13#u8, 0x23#u8,
    0x43#u8, 0x7D#u8, 0x05#u8, 0x50#u8, 0x00#u8, 0x33#u8, 0x43#u8, 0x03#u8, 0x13#u8, 0x01#u8, 0x30#u8, 0x02#u8,
    0x12#u8, 0x32#u8, 0x10#u8, 0x01#u8, 0x40#u8, 0xA4#u8, 0x03#u8, 0x17#u8, 0x20#u8, 0x03#u8, 0xF1#u8, 0x13#u8,
    0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x05#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

/-- Decoded `BeamModule` for `sroaGvnBeamBytes`. -/
def sroaGvnBeamModule : beam.BeamModule :=
  { «name» := "m"
    atoms := alloc.vec.Vec.from ["m", "main", "pair", "erlang", "+"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨1#u32, 1#u32, 2#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.from [⟨3#u32, 4#u32, 2#u32⟩] (by scalar_tac)
    funs := alloc.vec.Vec.new _
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    lines := alloc.vec.Vec.from [⟨0#u32, 0#u32⟩] (by scalar_tac)
    type_chunk := alloc.vec.Vec.new _
    code := alloc.vec.Vec.from
      [⟨1#u16, alloc.vec.Vec.from [.Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨4#u16, alloc.vec.Vec.from [.Unsigned 1#u64, .Label 4#u32] (by scalar_tac)⟩,
       ⟨66#u16, alloc.vec.Vec.from [.XReg 0#u32, .Unsigned 0#u64, .XReg 1#u32] (by scalar_tac)⟩,
       ⟨66#u16, alloc.vec.Vec.from [.XReg 0#u32, .Unsigned 1#u64, .XReg 2#u32] (by scalar_tac)⟩,
       ⟨125#u16, alloc.vec.Vec.from
         [.Label 0#u32, .Unsigned 3#u64, .Unsigned 0#u64, .XReg 1#u32, .XReg 2#u32, .XReg 3#u32] (by scalar_tac)⟩,
       ⟨125#u16, alloc.vec.Vec.from
         [.Label 0#u32, .Unsigned 4#u64, .Unsigned 0#u64, .XReg 1#u32, .XReg 2#u32, .XReg 4#u32] (by scalar_tac)⟩,
       ⟨125#u16, alloc.vec.Vec.from
         [.Label 0#u32, .Unsigned 5#u64, .Unsigned 0#u64, .XReg 3#u32, .XReg 4#u32, .XReg 0#u32] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 3#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 2#u32, .Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 4#u64] (by scalar_tac)⟩,
       ⟨164#u16, alloc.vec.Vec.from
         [.XReg 0#u32, .List (alloc.vec.Vec.from [.XReg 0#u32, .LiteralInt 15#i64] (by scalar_tac))] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
    max_opcode := 164#u32
    label_count := 5#u32
    function_count := 2#u32
    locals := alloc.vec.Vec.new _
    strings := alloc.vec.Vec.new _
    line_files := alloc.vec.Vec.from ["m.erl"] (by scalar_tac)
    meta_chunk := alloc.vec.Vec.new _
    attr_chunk := alloc.vec.Vec.new _
    cinf_chunk := alloc.vec.Vec.new _
    on_load := none
    nifs := alloc.vec.Vec.new _
    code_format := 0#u32 }

/-- Caller function `m:main/1` before `sroa` + `gvn`: calls `m:pair/1`, unpacks
elements `0` and `1` with `TupleGet`, computes duplicate `Add 2 3`, and sums them. -/
def sroaMainBeforeFn : ssa.SsaFunction :=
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
          instrs := alloc.vec.Vec.from
            [ .CallDirect (alloc.vec.Vec.from [1#u32] (by scalar_tac)) 1#u32
                (alloc.vec.Vec.from [0#u32] (by scalar_tac)) none,
              .TupleGet 2#u32 1#u32 0#u32,
              .TupleGet 3#u32 1#u32 1#u32,
              .Add 4#u32 2#u32 3#u32 none,
              .Add 5#u32 2#u32 3#u32 none,
              .Add 6#u32 4#u32 5#u32 none ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [6#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term, .Term, .Term, .Term, .Term] (by scalar_tac) }

/-- Callee function `m:pair/1` before `sroa`: builds 2-tuple `{v0, 15}` and returns it. -/
def sroaPairBeforeFn : ssa.SsaFunction :=
  { id := 1#u32
    mod_atom := 25#u32
    fun_atom := 27#u32
    arity := 1#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 1#u32 15#i64,
              .MakeTuple 2#u32 (alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac)) false ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [2#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term] (by scalar_tac) }

/-- 2-function `BeamcCore` SSA program before real `opt.optimize_program_with_stats`. -/
def sroaBeforeProg : ssa.SsaProgram :=
  { functions := alloc.vec.Vec.from [sroaMainBeforeFn, sroaPairBeforeFn] (by scalar_tac)
    atom_table := sroaAtomTable
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    exports := alloc.vec.Vec.from [(25#u32, 26#u32, 1#u32, 0#u32)] (by scalar_tac)
    on_load := alloc.vec.Vec.new _ }

/-- `ProgramWitness` enabling `opt.sroa` on `m:pair/1` (arity 2 tuple return). -/
def sroaGvnWitness : witness.ProgramWitness :=
  { emptyProgramWitness with
    sroa_returns := alloc.vec.Vec.from [ { func := 1#u32, arity := 2#u32 } ] (by scalar_tac) }

/-- `m:main/1` after real `opt.optimize_program_with_stats`: calls the multi-return
`sroaPairWorkerFn` directly (`[7, 8]`), eliminating tuple allocation and `TupleGet`,
and eliminates the duplicate `Add` via `gvn` (`Add 6 4 4`). -/
def sroaMainAfterFn : ssa.SsaFunction :=
  { sroaMainBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .CallDirect (alloc.vec.Vec.from [7#u32, 8#u32] (by scalar_tac)) 2#u32
                (alloc.vec.Vec.from [0#u32] (by scalar_tac)) none,
              .Add 4#u32 7#u32 8#u32 none,
              .Add 6#u32 4#u32 4#u32 none ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [6#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from
      [.Term, .Term, .Term, .Term, .Term, .Term, .Term, .Term, .Term] (by scalar_tac) }

/-- Boxed wrapper for `m:pair/1` retained after `sroa`. -/
def sroaPairWrapperFn : ssa.SsaFunction :=
  { sroaPairBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .CallDirect (alloc.vec.Vec.from [1#u32, 2#u32] (by scalar_tac)) 2#u32
                (alloc.vec.Vec.from [0#u32] (by scalar_tac)) none,
              .HeapCheck 3#u32,
              .MakeTuple 3#u32 (alloc.vec.Vec.from [1#u32, 2#u32] (by scalar_tac)) false ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term, .Term] (by scalar_tac) }

/-- Multi-return `UnboxedWorker` clone of `m:pair/1` synthesized by `opt.sroa`. -/
def sroaPairWorkerFn : ssa.SsaFunction :=
  { id := 2#u32
    mod_atom := 25#u32
    fun_atom := 27#u32
    arity := 1#u16
    conv := .UnboxedWorker
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from [ .ConstSmall 1#u32 15#i64 ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term] (by scalar_tac) }

/-- 3-function `BeamcCore` SSA program after real `opt.optimize_program_with_stats`. -/
def sroaAfterProg : ssa.SsaProgram :=
  { sroaBeforeProg with
    functions := alloc.vec.Vec.from [sroaMainAfterFn, sroaPairWrapperFn, sroaPairWorkerFn] (by scalar_tac) }

/-- Exact `OptStats` returned by real `opt.optimize_program_with_stats` on
`sroaBeforeProg` + `sroaGvnWitness` (`sroa_sites = 1`, `gvn_removed = 1`, `fell_back = false`). -/
def sroaExpectedStats : opt.OptStats :=
  { facts_accepted := 0#u32
    facts_rejected := 0#u32
    inlined := 0#u32
    tco_loops := 0#u32
    sroa_sites := 1#u32
    dual_abi := 0#u32
    gvn_removed := 1#u32
    licm_hoisted := 0#u32
    unboxed := 0#u32
    sroa_phis := 0#u32
    spec_loops := 0#u32
    escape :=
      { stack_alloc := 0#u32
        move_on_send := 0#u32
        inplace_reuse_verified := 0#u32
        rejected := 0#u32 }
    flags_cleared := 0#u32
    bs_starts_hoisted := 0#u32
    spec_returns := 0#u32
    boxes_sunk := 0#u32
    fell_back := false }

theorem sroaAfterProg_ne_sroaBeforeProg : sroaAfterProg ≠ sroaBeforeProg := by
  intro h
  have hlen := congrArg (fun p => p.functions.val.length) h
  simp [sroaAfterProg, sroaBeforeProg] at hlen

/-- Real 15-op arithmetic machine code computing `(10 + 15) + (10 + 15) = 50`
across 5 3-register groups (`r0, r1, r2`: `0 -> 10 -> 15 -> 25 -> 40 -> 50`),
matching the 5-step optimized `sroaAfterFullSsa` execution on `[.int 10]`. -/
def sroaMachOps : Slice mach.MachOp :=
  Slice.from
    [.MovRI 0#u8 10#u64, .MovRI 1#u8 10#u64, .MovRI 2#u8 10#u64,
     .AluRI .Add 0#u8 5#i32, .AluRI .Add 1#u8 5#i32, .AluRI .Add 2#u8 5#i32,
     .AluRI .Add 0#u8 10#i32, .AluRI .Add 1#u8 10#i32, .AluRI .Add 2#u8 10#i32,
     .AluRI .Add 0#u8 15#i32, .AluRI .Add 1#u8 15#i32, .AluRI .Add 2#u8 15#i32,
     .AluRI .Add 0#u8 10#i32, .AluRI .Add 1#u8 10#i32, .AluRI .Add 2#u8 10#i32] (by scalar_tac)

/-- Exact 60-byte AArch64 machine code emitted for `sroaMachOps`. -/
def sroaA64Bytes : List U8 :=
  [0x40#u8, 0x01#u8, 0x80#u8, 0xD2#u8, 0x41#u8, 0x01#u8, 0x80#u8, 0xD2#u8, 0x42#u8, 0x01#u8, 0x80#u8, 0xD2#u8,
   0x00#u8, 0x14#u8, 0x00#u8, 0xB1#u8, 0x21#u8, 0x14#u8, 0x00#u8, 0xB1#u8, 0x42#u8, 0x14#u8, 0x00#u8, 0xB1#u8,
   0x00#u8, 0x28#u8, 0x00#u8, 0xB1#u8, 0x21#u8, 0x28#u8, 0x00#u8, 0xB1#u8, 0x42#u8, 0x28#u8, 0x00#u8, 0xB1#u8,
   0x00#u8, 0x3C#u8, 0x00#u8, 0xB1#u8, 0x21#u8, 0x3C#u8, 0x00#u8, 0xB1#u8, 0x42#u8, 0x3C#u8, 0x00#u8, 0xB1#u8,
   0x00#u8, 0x28#u8, 0x00#u8, 0xB1#u8, 0x21#u8, 0x28#u8, 0x00#u8, 0xB1#u8, 0x42#u8, 0x28#u8, 0x00#u8, 0xB1#u8]

/-- Exact 63-byte x86-64 machine code emitted for `sroaMachOps`. -/
def sroaX86Bytes : List U8 :=
  [0xB8#u8, 0x0A#u8, 0x00#u8, 0x00#u8, 0x00#u8,
   0xB9#u8, 0x0A#u8, 0x00#u8, 0x00#u8, 0x00#u8,
   0xBA#u8, 0x0A#u8, 0x00#u8, 0x00#u8, 0x00#u8,
   0x48#u8, 0x83#u8, 0xC0#u8, 0x05#u8, 0x48#u8, 0x83#u8, 0xC1#u8, 0x05#u8, 0x48#u8, 0x83#u8, 0xC2#u8, 0x05#u8,
   0x48#u8, 0x83#u8, 0xC0#u8, 0x0A#u8, 0x48#u8, 0x83#u8, 0xC1#u8, 0x0A#u8, 0x48#u8, 0x83#u8, 0xC2#u8, 0x0A#u8,
   0x48#u8, 0x83#u8, 0xC0#u8, 0x0F#u8, 0x48#u8, 0x83#u8, 0xC1#u8, 0x0F#u8, 0x48#u8, 0x83#u8, 0xC2#u8, 0x0F#u8,
   0x48#u8, 0x83#u8, 0xC0#u8, 0x0A#u8, 0x48#u8, 0x83#u8, 0xC1#u8, 0x0A#u8, 0x48#u8, 0x83#u8, 0xC2#u8, 0x0A#u8]

section CbvEvals

set_option maxHeartbeats 160000000
set_option cbv.maxSteps 6000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveSroaBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveSroaBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone
  alloc.vec.Vec.extend_from_slice

private def sroaCloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (sroaCloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem sroaCloneList_eq {T : Type} (c : T → Result T) (l : List T) :
    sroaCloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [sroaCloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [sroaCloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem sroaSliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (sroaCloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, sroaCloneList_eq, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]

@[local cbv_eval] private theorem sroaExtendFromSlice {T : Type}
    (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T) :
    alloc.vec.Vec.extend_from_slice inst v s =
      if _h : v.length + s.length ≤ Usize.max then
        Aeneas.Std.bind (sroaCloneList inst.clone s.val) (fun l' =>
          if h' : v.val.length + l'.length ≤ Usize.max then
            ok (alloc.vec.Vec.from (v.val ++ l') (by simpa [List.length_append] using h'))
          else fail .panic)
      else fail .panic := by
  unfold alloc.vec.Vec.extend_from_slice List.clone
  split
  · rename_i h
    rw [bind_tc_eq, sroaCloneList_eq, Aeneas.Std.bind_assoc]
    congr 1; funext l'
    have hlen : v.val.length + l'.val.length ≤ Usize.max := by simpa [l'.property] using h
    simp [Aeneas.Std.bind_ok, hlen]
  · rfl

@[local cbv_eval] private theorem sroaPureEq {α : Type} (x : α) : (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem sroaBindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem sroaMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem sroaUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem sroaU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem sroaScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem sroaScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem sroaIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem sroaIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
@[local cbv_eval] private theorem sroaScalarRounds : opt.SCALAR_ROUNDS = 3#u32 := by
  unfold opt.SCALAR_ROUNDS; rfl
@[local cbv_eval] private theorem sroaIsizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem sroaI64NumBits : IScalarTy.I64.numBits = 64 := rfl
@[local cbv_eval] private theorem sroaI32NumBits : IScalarTy.I32.numBits = 32 := rfl
@[local cbv_eval] private theorem sroaI16NumBits : IScalarTy.I16.numBits = 16 := rfl
@[local cbv_eval] private theorem sroaI8NumBits : IScalarTy.I8.numBits = 8 := rfl
@[local cbv_eval] private theorem sroaI128NumBits : IScalarTy.I128.numBits = 128 := rfl
@[local cbv_eval] private theorem sroaUsizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem sroaU64NumBits : UScalarTy.U64.numBits = 64 := rfl
@[local cbv_eval] private theorem sroaU32NumBits : UScalarTy.U32.numBits = 32 := rfl
@[local cbv_eval] private theorem sroaU16NumBits : UScalarTy.U16.numBits = 16 := rfl
@[local cbv_eval] private theorem sroaU8NumBits : UScalarTy.U8.numBits = 8 := rfl
@[local cbv_eval] private theorem sroaU128NumBits : UScalarTy.U128.numBits = 128 := rfl
attribute [local cbv_opaque] Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1
@[local cbv_eval] private theorem sroaIScalarDecEq (ty : IScalarTy) (a b : IScalar ty) :
    Aeneas.Std.instDecidableEqIScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
@[local cbv_eval] private theorem sroaUScalarDecEq (ty : UScalarTy) (a b : UScalar ty) :
    Aeneas.Std.instDecidableEqUScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
attribute [local cbv_opaque] Aeneas.Std.Option.ofResult
@[local cbv_eval] private theorem sroaOptionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by simp [Aeneas.Std.Option.ofResult]
@[local cbv_eval] private theorem sroaOptionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by simp [Aeneas.Std.Option.ofResult]

/-- Real Aeneas-extracted `beam.decode_module` evaluated via `cbv` on the
concrete 184-byte 2-function `.beam` binary `sroaGvnBeamBytes`. -/
theorem sroaGvnBeamBytes_decode :
    beam.decode_module sroaGvnBeamBytes = ok (.Ok sroaGvnBeamModule) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted parameter-free `opt.optimize_program_with_stats`
evaluated via `cbv` on `sroaBeforeProg` + `sroaGvnWitness`: triggers both
`opt.sroa` (`sroa_sites = 1`) and `opt.gvn` (`gvn_removed = 1`) with
`fell_back = false`. -/
theorem sroaGvnOpt_withStats_eval :
    opt.optimize_program_with_stats sroaBeforeProg sroaGvnWitness =
      ok (core.result.Result.Ok (sroaAfterProg, sroaExpectedStats)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Corollary for `opt.optimize_program` on `sroaBeforeProg` + `sroaGvnWitness`. -/
theorem sroaGvnOpt_eval :
    opt.optimize_program sroaBeforeProg sroaGvnWitness =
      ok (core.result.Result.Ok sroaAfterProg) :=
  optimize_program_with_stats_ok_implies_optimize_program_ok sroaGvnOpt_withStats_eval

/-- Real Aeneas-extracted `encode.aarch64.emit_ops` evaluated via `cbv` on `sroaMachOps`. -/
theorem sroaA64_emit_eval :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ sroaMachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, sroaA64Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `encode.x86_64.emit_ops` evaluated via `cbv` on `sroaMachOps`. -/
theorem sroaX86_emit_eval :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ sroaMachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, sroaX86Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end CbvEvals

end BeamcProofs.Opt.FullPassSound.SroaGvnCbv
