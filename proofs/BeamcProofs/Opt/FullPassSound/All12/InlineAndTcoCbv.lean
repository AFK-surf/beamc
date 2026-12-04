import BeamcProofs.Opt.FullPassSound.All12.RealOptimizeProgram

namespace BeamcProofs.Opt.FullPassSound.InlineAndTcoCbv

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Frontend
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram

/-! # Wave 3.6v Concrete `.beam` / `opt.optimize_program_with_stats` / Emitted ISA `cbv` Evaluations

Separates the concrete definitions and `cbv` kernel evaluations for:
1. Multi-function `CallDirect` inlining (`inlineBeamBytes` → `inlineBeforeProg` → `inlineAfterProg`, `stats.inlined = 1`)
2. Self-tail-call loop `tco` (`tcoBeamBytes` → `tcoBeforeProg` → `tcoAfterProg`, `stats.tco_loops = 1`)
from the end-to-end dual-ISA `All12` simulation proofs in `InlineAndTcoWitnesses.lean`. -/

/-- Atom table for the 2-function `CallDirect` inlining witness (`m:main/1` calling `m:helper/1`). -/
def inlineAtomTable : alloc.vec.Vec String :=
  alloc.vec.Vec.from
    ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
     "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
     "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
     "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
     "m", "main", "helper", "erlang", "load_nif"] (by scalar_tac)

/-- Frontend `Linkage` aligned with `inlineAtomTable` (`m` = 25, `main` = 26, `helper` = 27). -/
def inlineLinkage : Linkage :=
  { names := inlineAtomTable.val
    builtin := fun _ _ _ => false }

/-- Real 132-byte `.beam` binary for module `m` with two functions:
- `m:main/1` (exported at label 2): `call 1 {f, 4}; return`
- `m:helper/1` (local at label 4): `move {integer, 15} {x, 0}; return` -/
def inlineBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x7C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x12#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8,
    0x01#u8, 0x6D#u8, 0x04#u8, 0x6D#u8, 0x61#u8, 0x69#u8, 0x6E#u8, 0x06#u8, 0x68#u8, 0x65#u8, 0x6C#u8, 0x70#u8,
    0x65#u8, 0x72#u8, 0x00#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x2D#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x40#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x05#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8,
    0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8, 0x04#u8, 0x10#u8, 0x45#u8, 0x13#u8, 0x01#u8, 0x30#u8, 0x02#u8, 0x12#u8,
    0x32#u8, 0x10#u8, 0x01#u8, 0x40#u8, 0x40#u8, 0xF1#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8]
    (by scalar_tac)

/-- Decoded `BeamModule` for `inlineBeamBytes`. -/
def inlineBeamModule : beam.BeamModule :=
  { «name» := "m"
    atoms := alloc.vec.Vec.from ["m", "main", "helper"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨1#u32, 1#u32, 2#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.new _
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
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 3#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 2#u32, .Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 4#u64] (by scalar_tac)⟩,
       ⟨64#u16, alloc.vec.Vec.from [.LiteralInt 15#i64, .XReg 0#u32] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
    max_opcode := 64#u32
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

/-- Caller function `m:main/1` before inlining: `v1 = CallDirect m:helper/1 [v0]; Return [v1]`. -/
def inlineMainBeforeFn : ssa.SsaFunction :=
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
                (alloc.vec.Vec.from [0#u32] (by scalar_tac)) none ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

/-- Callee function `m:helper/1`: `v1 = ConstSmall 15; Return [v1]`. -/
def inlineHelperFn : ssa.SsaFunction :=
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
            [ .ConstSmall 1#u32 15#i64 ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

/-- 2-function `BeamcCore` SSA program before real `opt.optimize_program_with_stats`. -/
def inlineBeforeProg : ssa.SsaProgram :=
  { functions := alloc.vec.Vec.from [inlineMainBeforeFn, inlineHelperFn] (by scalar_tac)
    atom_table := inlineAtomTable
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    exports := alloc.vec.Vec.from [(25#u32, 26#u32, 1#u32, 0#u32)] (by scalar_tac)
    on_load := alloc.vec.Vec.new _ }

/-- `ProgramWitness` instructing `opt.optimize_program_with_stats` to inline
`m:helper/1` into `m:main/1` at `(block := 0, instr_idx := 0)`. -/
def inlineWitness : witness.ProgramWitness :=
  { emptyProgramWitness with
    inline_sites := alloc.vec.Vec.from
      [ { caller := 0#u32, block := 0#u32, instr_idx := 0#u32, callee := 1#u32 } ] (by scalar_tac) }

/-- `m:main/1` after real `opt.optimize_program_with_stats`: `CallDirect` is
inlined and collapsed by `cleanup` into `ConstSmall 3 15; Return [3]`. -/
def inlineMainAfterFn : ssa.SsaFunction :=
  { inlineMainBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 3#u32 15#i64 ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term, .Term] (by scalar_tac) }

/-- 2-function `BeamcCore` SSA program after real `opt.optimize_program_with_stats`. -/
def inlineAfterProg : ssa.SsaProgram :=
  { inlineBeforeProg with
    functions := alloc.vec.Vec.from [inlineMainAfterFn, inlineHelperFn] (by scalar_tac) }

/-- Exact `OptStats` returned by real `opt.optimize_program_with_stats` on
`inlineBeforeProg` + `inlineWitness` (`inlined = 1`, `fell_back = false`). -/
def inlineExpectedStats : opt.OptStats :=
  { facts_accepted := 0#u32
    facts_rejected := 0#u32
    inlined := 1#u32
    tco_loops := 0#u32
    sroa_sites := 0#u32
    dual_abi := 0#u32
    gvn_removed := 0#u32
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

theorem inlineAfterProg_ne_inlineBeforeProg : inlineAfterProg ≠ inlineBeforeProg := by
  intro h
  have hfn := congrArg (fun p => p.functions.val) h
  simp [inlineAfterProg, inlineBeforeProg, inlineMainAfterFn, inlineMainBeforeFn] at hfn
  have hlen := congrArg (fun v => v.val.length) hfn.2
  simp at hlen

/-- Atom table for the self-tail-call `tco` witness (`m:loop/1`). -/
def tcoAtomTable : alloc.vec.Vec String :=
  alloc.vec.Vec.from
    ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
     "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
     "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
     "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
     "m", "loop", "erlang", "load_nif"] (by scalar_tac)

/-- Frontend `Linkage` aligned with `tcoAtomTable` (`m` = 25, `loop` = 26). -/
def tcoLinkage : Linkage :=
  { names := tcoAtomTable.val
    builtin := fun _ _ _ => false }

/-- Real 108-byte `.beam` binary for module `m` exporting `m:loop/1` at label 2
with BEAM self-tail-call `call_only 1 {f, 2}`. -/
def tcoBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x64#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x0B#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x01#u8, 0x6D#u8, 0x04#u8, 0x6C#u8, 0x6F#u8, 0x6F#u8, 0x70#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x20#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x06#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8, 0x06#u8, 0x10#u8, 0x25#u8, 0x03#u8,
    0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8]
    (by scalar_tac)

/-- Decoded `BeamModule` for `tcoBeamBytes`. -/
def tcoBeamModule : beam.BeamModule :=
  { «name» := "m"
    atoms := alloc.vec.Vec.from ["m", "loop"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨1#u32, 1#u32, 2#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.new _
    funs := alloc.vec.Vec.new _
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    lines := alloc.vec.Vec.from [⟨0#u32, 0#u32⟩] (by scalar_tac)
    type_chunk := alloc.vec.Vec.new _
    code := alloc.vec.Vec.from
      [⟨1#u16, alloc.vec.Vec.from [.Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨6#u16, alloc.vec.Vec.from [.Unsigned 1#u64, .Label 2#u32] (by scalar_tac)⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
    max_opcode := 6#u32
    label_count := 3#u32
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

/-- Self-tail-recursive function `m:loop/1` before `tco`: `b0(0): [RedsCheck 1]; TailCallDirect 0 [0]`. -/
def tcoBeforeFn : ssa.SsaFunction :=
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
          instrs := alloc.vec.Vec.from [ .RedsCheck 1#u32 ] (by scalar_tac)
          term := .TailCallDirect 0#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term] (by scalar_tac) }

/-- `m:loop/1` after real `opt.optimize_program_with_stats`: `TailCallDirect 0 [0]`
is rewritten by `opt.tco.tco` into a self-loop `b0(1): Jump 1 []; b1(): [RedsCheck 1]; Jump 1 []`. -/
def tcoAfterFn : ssa.SsaFunction :=
  { tcoBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Jump 1#u32 (alloc.vec.Vec.new _) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [ .RedsCheck 1#u32 ] (by scalar_tac)
          term := .Jump 1#u32 (alloc.vec.Vec.new _) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

/-- `BeamcCore` SSA program before real `opt.optimize_program_with_stats` (`tco`). -/
def tcoBeforeProg : ssa.SsaProgram :=
  { functions := alloc.vec.Vec.from [tcoBeforeFn] (by scalar_tac)
    atom_table := tcoAtomTable
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    exports := alloc.vec.Vec.from [(25#u32, 26#u32, 1#u32, 0#u32)] (by scalar_tac)
    on_load := alloc.vec.Vec.new _ }

/-- `BeamcCore` SSA program after real `opt.optimize_program_with_stats` (`tco`). -/
def tcoAfterProg : ssa.SsaProgram :=
  { tcoBeforeProg with
    functions := alloc.vec.Vec.from [tcoAfterFn] (by scalar_tac) }

/-- Exact `OptStats` returned by real `opt.optimize_program_with_stats` on
`tcoBeforeProg` + `emptyProgramWitness` (`tco_loops = 1`, `fell_back = false`). -/
def tcoExpectedStats : opt.OptStats :=
  { facts_accepted := 0#u32
    facts_rejected := 0#u32
    inlined := 0#u32
    tco_loops := 1#u32
    sroa_sites := 0#u32
    dual_abi := 0#u32
    gvn_removed := 0#u32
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

theorem tcoAfterProg_ne_tcoBeforeProg : tcoAfterProg ≠ tcoBeforeProg := by
  intro h
  have hfn := congrArg (fun p => p.functions.val) h
  simp [tcoAfterProg, tcoBeforeProg, tcoAfterFn, tcoBeforeFn] at hfn
  have hlen := congrArg (fun v => v.val.length) hfn.2
  simp at hlen

/-- Real 1-op machine code for the inlined `m:main/1`: `MovRI 0 15`. -/
def inlineMachOps : Slice mach.MachOp :=
  Slice.from [.MovRI 0#u8 15#u64] (by scalar_tac)

/-- Exact 4-byte AArch64 machine code emitted for `inlineMachOps` (`mov x0, #15`). -/
def inlineA64Bytes : List U8 := [0xE0#u8, 0x01#u8, 0x80#u8, 0xD2#u8]

/-- Exact 5-byte x86-64 machine code emitted for `inlineMachOps` (`mov eax, 15`). -/
def inlineX86Bytes : List U8 := [0xB8#u8, 0x0F#u8, 0x00#u8, 0x00#u8, 0x00#u8]

section CbvEvals

set_option maxHeartbeats 160000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveW6vBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveW6vBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone
  alloc.vec.Vec.extend_from_slice

private def w6vCloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (w6vCloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem w6vCloneList_eq {T : Type} (c : T → Result T) (l : List T) :
    w6vCloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [w6vCloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [w6vCloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem w6vSliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (w6vCloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, w6vCloneList_eq, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]
@[local cbv_eval] private theorem w6vExtendFromSlice {T : Type}
    (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T) :
    alloc.vec.Vec.extend_from_slice inst v s =
      if _h : v.length + s.length ≤ Usize.max then
        Aeneas.Std.bind (w6vCloneList inst.clone s.val) (fun l' =>
          if h' : v.val.length + l'.length ≤ Usize.max then
            ok (alloc.vec.Vec.from (v.val ++ l') (by simpa [List.length_append] using h'))
          else fail .panic)
      else fail .panic := by
  unfold alloc.vec.Vec.extend_from_slice List.clone
  split
  · rename_i h
    rw [bind_tc_eq, w6vCloneList_eq, Aeneas.Std.bind_assoc]
    congr 1; funext l'
    have hlen : v.val.length + l'.val.length ≤ Usize.max := by simpa [l'.property] using h
    simp [Aeneas.Std.bind_ok, hlen]
  · rfl
@[local cbv_eval] private theorem w6vPureEq {α : Type} (x : α) : (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem w6vBindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem w6vMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem w6vUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem w6vU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem w6vScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem w6vScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem w6vIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem w6vIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
@[local cbv_eval] private theorem w6vScalarRounds : opt.SCALAR_ROUNDS = 3#u32 := by
  unfold opt.SCALAR_ROUNDS; rfl
@[local cbv_eval] private theorem w6vIsizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6vI64NumBits : IScalarTy.I64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6vI32NumBits : IScalarTy.I32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6vI16NumBits : IScalarTy.I16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6vI8NumBits : IScalarTy.I8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6vI128NumBits : IScalarTy.I128.numBits = 128 := rfl
@[local cbv_eval] private theorem w6vUsizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6vU64NumBits : UScalarTy.U64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6vU32NumBits : UScalarTy.U32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6vU16NumBits : UScalarTy.U16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6vU8NumBits : UScalarTy.U8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6vU128NumBits : UScalarTy.U128.numBits = 128 := rfl
attribute [local cbv_opaque] Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1
@[local cbv_eval] private theorem w6vIScalarDecEq (ty : IScalarTy) (a b : IScalar ty) :
    Aeneas.Std.instDecidableEqIScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
@[local cbv_eval] private theorem w6vUScalarDecEq (ty : UScalarTy) (a b : UScalar ty) :
    Aeneas.Std.instDecidableEqUScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
attribute [local cbv_opaque] Aeneas.Std.Option.ofResult
@[local cbv_eval] private theorem w6vOptionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by simp [Aeneas.Std.Option.ofResult]
@[local cbv_eval] private theorem w6vOptionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by simp [Aeneas.Std.Option.ofResult]

/-- Real Aeneas-extracted `beam.decode_module` evaluated via `cbv` on the
concrete 132-byte 2-function `.beam` binary `inlineBeamBytes`. -/
theorem inlineBeamBytes_decode :
    beam.decode_module inlineBeamBytes = ok (.Ok inlineBeamModule) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `beam.decode_module` evaluated via `cbv` on the
concrete 108-byte self-tail-call `.beam` binary `tcoBeamBytes`. -/
theorem tcoBeamBytes_decode :
    beam.decode_module tcoBeamBytes = ok (.Ok tcoBeamModule) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted parameter-free `opt.optimize_program_with_stats`
evaluated via `cbv` on the 2-function `inlineBeforeProg` + `inlineWitness`:
inlines `m:helper/1` into `m:main/1` (`inlined = 1`, `fell_back = false`) and
collapses the inlined body into `ConstSmall 3 15; Return [3]`. -/
theorem inlineOpt_withStats_eval :
    opt.optimize_program_with_stats inlineBeforeProg inlineWitness =
      ok (core.result.Result.Ok (inlineAfterProg, inlineExpectedStats)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Corollary for `opt.optimize_program` on `inlineBeforeProg` + `inlineWitness`. -/
theorem inlineOpt_eval :
    opt.optimize_program inlineBeforeProg inlineWitness =
      ok (core.result.Result.Ok inlineAfterProg) :=
  optimize_program_with_stats_ok_implies_optimize_program_ok inlineOpt_withStats_eval

/-- Real Aeneas-extracted parameter-free `opt.optimize_program_with_stats`
evaluated via `cbv` on `tcoBeforeProg` + `emptyProgramWitness`: rewrites
`TailCallDirect 0 [0]` into a self-loop (`tco_loops = 1`, `fell_back = false`)
and eliminates the unused loop phi parameter. -/
theorem tcoOpt_withStats_eval :
    opt.optimize_program_with_stats tcoBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok (tcoAfterProg, tcoExpectedStats)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Corollary for `opt.optimize_program` on `tcoBeforeProg` + `emptyProgramWitness`. -/
theorem tcoOpt_eval :
    opt.optimize_program tcoBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok tcoAfterProg) :=
  optimize_program_with_stats_ok_implies_optimize_program_ok tcoOpt_withStats_eval

/-- Real Aeneas-extracted `encode.aarch64.emit_ops` evaluated via `cbv` on `inlineMachOps`. -/
theorem inlineA64_emit_eval :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ inlineMachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, inlineA64Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `encode.x86_64.emit_ops` evaluated via `cbv` on `inlineMachOps`. -/
theorem inlineX86_emit_eval :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ inlineMachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, inlineX86Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end CbvEvals

end BeamcProofs.Opt.FullPassSound.InlineAndTcoCbv
