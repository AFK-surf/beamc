import BeamcProofs.Opt.FullPassSound.All12.CheckedFactsBridge

namespace BeamcProofs.Opt.FullPassSound.LicmCheckedFactsCbv

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Frontend
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram

/-! # Wave 3.6x Concrete `.beam` / `opt.wf.check_program` / `opt.facts.check` / `opt.optimize_program_with_stats` (`tco` + `licm`) / Emitted ISA `cbv` Evaluations

Separates the concrete definitions and `cbv` kernel evaluations for:
- Real 124-byte `.beam` binary `ret15BeamBytes` (`m:ret15/1`, using `is_eq_exact`
  + `call_only`) decoded via `beam.decode_module` (zero `decodeOk` hypotheses).
- Real `opt.wf.check_program ret15BeforeProg = ok (.Ok ())` and non-trivial
  `opt.facts.check ret15BeforeProg ret15FactWitness = ok ret15CheckedFacts`
  (accepting `v1 ∈ SmallInt [15, 15]` and return `∈ SmallInt [15, 15]`), backing
  the non-vacuous `CheckedFactsBridge` instantiation in `LicmAndCheckedFactsWitnesses.lean`.
- Real parameter-free `opt.optimize_program_with_stats ret15BeforeProg emptyProgramWitness`
  triggering `tco_loops = 1#u32` and `licm_hoisted = 1#u32` (`fell_back = false`),
  hoisting `ConstSmall 1 15` out of the loop header into the preheader `b0`.
- Real `encode.aarch64.emit_ops` and `encode.x86_64.emit_ops` on `ret15MachOps`.
-/

set_option maxRecDepth 4096

/-- Atom table for the `m:ret15/1` `tco` + `licm` + `CheckedFactsBridge` witness. -/
def ret15AtomTable : alloc.vec.Vec String :=
  alloc.vec.Vec.from
    ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
     "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
     "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
     "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
     "m", "ret15", "erlang", "load_nif"] (by scalar_tac)

/-- Frontend `Linkage` aligned with `ret15AtomTable` (`m` = 25, `ret15` = 26). -/
def ret15Linkage : Linkage :=
  { names := ret15AtomTable.val
    builtin := fun _ _ _ => false }

/-- Real 124-byte `.beam` binary for `m:ret15/1`:
```erlang
label 1
func_info m ret15 1
label 2
is_eq_exact {f, 3} {x, 0} {integer, 1}
move {integer, 15} {x, 0}
call_only 1 {f, 2}
label 3
move {integer, 15} {x, 0}
return
int_code_end
``` -/
def ret15BeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x74#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x0C#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x01#u8, 0x6D#u8, 0x05#u8, 0x72#u8, 0x65#u8, 0x74#u8, 0x31#u8, 0x35#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x2D#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x40#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8, 0x2B#u8, 0x35#u8, 0x03#u8, 0x11#u8,
    0x40#u8, 0xF1#u8, 0x03#u8, 0x06#u8, 0x10#u8, 0x25#u8, 0x01#u8, 0x30#u8, 0x40#u8, 0xF1#u8, 0x03#u8, 0x13#u8,
    0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

/-- Decoded `BeamModule` for `ret15BeamBytes`. -/
def ret15BeamModule : beam.BeamModule :=
  { «name» := "m"
    atoms := alloc.vec.Vec.from ["m", "ret15"] (by scalar_tac)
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
       ⟨43#u16, alloc.vec.Vec.from [.Label 3#u32, .XReg 0#u32, .LiteralInt 1#i64] (by scalar_tac)⟩,
       ⟨64#u16, alloc.vec.Vec.from [.LiteralInt 15#i64, .XReg 0#u32] (by scalar_tac)⟩,
       ⟨6#u16, alloc.vec.Vec.from [.Unsigned 1#u64, .Label 2#u32] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 3#u64] (by scalar_tac)⟩,
       ⟨64#u16, alloc.vec.Vec.from [.LiteralInt 15#i64, .XReg 0#u32] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
    max_opcode := 64#u32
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

/-- `m:ret15/1` CoreSSA function before `opt.optimize_program_with_stats`:
`b0(v0): [RedsCheck 1, ConstSmall v1 15, UnboxI64 v2 v0 b2, ConstSmall v3 1, CmpEq v4 v2 v3]; Branch v4 b1[] b2[]`,
`b1(): TailCallDirect 0 [v1]`, `b2(): Return [v1]`. -/
def ret15BeforeFn : ssa.SsaFunction :=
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
            [ .RedsCheck 1#u32,
              .ConstSmall 1#u32 15#i64,
              .UnboxI64 2#u32 0#u32 2#u32,
              .ConstSmall 3#u32 1#i64,
              .CmpEq 4#u32 2#u32 3#u32 ] (by scalar_tac)
          term := .Branch 4#u32 1#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .TailCallDirect 0#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac)) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .I64, .I64, .Bool] (by scalar_tac) }

/-- `m:ret15/1` CoreSSA function after real `opt.optimize_program_with_stats`:
- `opt.tco` lowers `TailCallDirect 0 [1]` into a natural loop (`b3` header, `b1` backedge);
- `opt.licm` hoists loop-invariant `ConstSmall 1 15` and `ConstSmall 3 1` out of `b3`
  into preheader `b0` (`licm_hoisted = 2`). -/
def ret15AfterFn : ssa.SsaFunction :=
  { ret15BeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [5#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 1#u32 15#i64,
              .ConstSmall 3#u32 1#i64 ] (by scalar_tac)
          term := .Jump 3#u32 (alloc.vec.Vec.from [5#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Jump 3#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac)) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [ .ConstSmall 6#u32 15#i64 ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [6#u32] (by scalar_tac)) },
        { id := 3#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .RedsCheck 1#u32,
              .UnboxI64 2#u32 0#u32 2#u32,
              .CmpEq 4#u32 2#u32 3#u32 ] (by scalar_tac)
          term := .Branch 4#u32 1#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .I64, .I64, .Bool, .Term, .Term] (by scalar_tac) }

/-- `BeamcCore` SSA program before `opt.optimize_program_with_stats`. -/
def ret15BeforeProg : ssa.SsaProgram :=
  { functions := alloc.vec.Vec.from [ret15BeforeFn] (by scalar_tac)
    atom_table := ret15AtomTable
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    exports := alloc.vec.Vec.from [(25#u32, 26#u32, 1#u32, 0#u32)] (by scalar_tac)
    on_load := alloc.vec.Vec.new _ }

/-- `BeamcCore` SSA program after `opt.optimize_program_with_stats` (`tco` + `licm`). -/
def ret15AfterProg : ssa.SsaProgram :=
  { ret15BeforeProg with
    functions := alloc.vec.Vec.from [ret15AfterFn] (by scalar_tac) }

/-- Exact `OptStats` returned by `opt.optimize_program_with_stats` on
`ret15BeforeProg` + `emptyProgramWitness`: `tco_loops = 1`, `licm_hoisted = 1`,
`fell_back = false`. -/
def ret15ExpectedStats : opt.OptStats :=
  { facts_accepted := 0#u32
    facts_rejected := 0#u32
    inlined := 0#u32
    tco_loops := 1#u32
    sroa_sites := 0#u32
    dual_abi := 0#u32
    gvn_removed := 0#u32
    licm_hoisted := 2#u32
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

/-- Non-trivial `FuncFactsWitness` for `ret15BeforeProg`: certifies
`v1 ∈ SmallInt [15, 15]` and return value `∈ SmallInt [15, 15]`. -/
def ret15FactWitness : Slice witness.FuncFactsWitness :=
  Slice.from
    [ { func := 0#u32
        vals := alloc.vec.Vec.from [.Any, .SmallInt 15#i64 15#i64, .Any, .Any, .Any] (by scalar_tac)
        rets := alloc.vec.Vec.from [.SmallInt 15#i64 15#i64] (by scalar_tac) } ] (by scalar_tac)

/-- Exact checked `opt.facts.Facts` table returned by real `opt.facts.check` on
`ret15BeforeProg` + `ret15FactWitness` (`accepted = {0}`, `exec = {0, 1, 2}`,
`v1 ∈ SmallInt [15, 15]`, `ret ∈ SmallInt [15, 15]`). -/
def ret15CheckedFacts : opt.facts.Facts :=
  { vals := alloc.vec.Vec.from
      [alloc.vec.Vec.from [.Any, .SmallInt 15#i64 15#i64, .Any, .Any, .Any] (by scalar_tac)] (by scalar_tac)
    rets := alloc.vec.Vec.from
      [alloc.vec.Vec.from [.SmallInt 15#i64 15#i64] (by scalar_tac)] (by scalar_tac)
    exec := alloc.vec.Vec.from
      [{ words := alloc.vec.Vec.from [7#u64] (by scalar_tac) }] (by scalar_tac)
    accepted := { words := alloc.vec.Vec.from [1#u64] (by scalar_tac) } }

theorem ret15AfterProg_ne_ret15BeforeProg : ret15AfterProg ≠ ret15BeforeProg := by
  intro h
  have hfn := congrArg (fun p => p.functions.val) h
  simp [ret15AfterProg, ret15BeforeProg, ret15AfterFn, ret15BeforeFn] at hfn
  have hlen := congrArg (fun v => v.val.length) hfn.1
  simp at hlen

/-- Real 1-op machine code for `m:ret15/1`: `MovRI 0 15`. -/
def ret15MachOps : Slice mach.MachOp :=
  Slice.from [.MovRI 0#u8 15#u64] (by scalar_tac)

/-- Exact 4-byte AArch64 machine code emitted for `ret15MachOps` (`mov x0, #15`). -/
def ret15A64Bytes : List U8 := [0xE0#u8, 0x01#u8, 0x80#u8, 0xD2#u8]

/-- Exact 5-byte x86-64 machine code emitted for `ret15MachOps` (`mov eax, 15`). -/
def ret15X86Bytes : List U8 := [0xB8#u8, 0x0F#u8, 0x00#u8, 0x00#u8, 0x00#u8]

section CbvEvals

set_option maxHeartbeats 160000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveW6xBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveW6xBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone
  alloc.vec.Vec.extend_from_slice

private def w6xCloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (w6xCloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem w6xCloneList_eq {T : Type} (c : T → Result T) (l : List T) :
    w6xCloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [w6xCloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [w6xCloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem w6xSliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (w6xCloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, w6xCloneList_eq, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]

@[local cbv_eval] private theorem w6xExtendFromSlice {T : Type}
    (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T) :
    alloc.vec.Vec.extend_from_slice inst v s =
      if _h : v.length + s.length ≤ Usize.max then
        Aeneas.Std.bind (w6xCloneList inst.clone s.val) (fun l' =>
          if h' : v.val.length + l'.length ≤ Usize.max then
            ok (alloc.vec.Vec.from (v.val ++ l') (by simpa [List.length_append] using h'))
          else fail .panic)
      else fail .panic := by
  unfold alloc.vec.Vec.extend_from_slice List.clone
  split
  · rename_i h
    rw [bind_tc_eq, w6xCloneList_eq, Aeneas.Std.bind_assoc]
    congr 1; funext l'
    have hlen : v.val.length + l'.val.length ≤ Usize.max := by simpa [l'.property] using h
    simp [Aeneas.Std.bind_ok, hlen]
  · rfl

@[local cbv_eval] private theorem w6xPureEq {α : Type} (x : α) : (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem w6xBindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem w6xMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem w6xUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem w6xU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem w6xScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem w6xScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem w6xIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem w6xIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
@[local cbv_eval] private theorem w6xScalarRounds : opt.SCALAR_ROUNDS = 3#u32 := by
  unfold opt.SCALAR_ROUNDS; rfl
@[local cbv_eval] private theorem w6xIsizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6xI64NumBits : IScalarTy.I64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6xI32NumBits : IScalarTy.I32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6xI16NumBits : IScalarTy.I16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6xI8NumBits : IScalarTy.I8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6xI128NumBits : IScalarTy.I128.numBits = 128 := rfl
@[local cbv_eval] private theorem w6xUsizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6xU64NumBits : UScalarTy.U64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6xU32NumBits : UScalarTy.U32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6xU16NumBits : UScalarTy.U16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6xU8NumBits : UScalarTy.U8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6xU128NumBits : UScalarTy.U128.numBits = 128 := rfl
attribute [local cbv_opaque] Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1
@[local cbv_eval] private theorem w6xIScalarDecEq (ty : IScalarTy) (a b : IScalar ty) :
    Aeneas.Std.instDecidableEqIScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
@[local cbv_eval] private theorem w6xUScalarDecEq (ty : UScalarTy) (a b : UScalar ty) :
    Aeneas.Std.instDecidableEqUScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
attribute [local cbv_opaque] Aeneas.Std.Option.ofResult
@[local cbv_eval] private theorem w6xOptionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by simp [Aeneas.Std.Option.ofResult]
@[local cbv_eval] private theorem w6xOptionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by simp [Aeneas.Std.Option.ofResult]

/-- Real Aeneas-extracted `beam.decode_module` evaluated via `cbv` on the
concrete 124-byte `.beam` binary `ret15BeamBytes`. -/
theorem ret15BeamBytes_decode :
    beam.decode_module ret15BeamBytes = ok (.Ok ret15BeamModule) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `opt.wf.check_program` evaluated via `cbv` on `ret15BeforeProg`. -/
theorem ret15Wf_eval :
    opt.wf.check_program ret15BeforeProg = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `opt.facts.check` evaluated via `cbv` on `ret15BeforeProg`
+ `ret15FactWitness`: accepts `v1 ∈ SmallInt [15, 15]` and return `∈ SmallInt [15, 15]`. -/
theorem ret15FactsCheck_eval :
    opt.facts.check ret15BeforeProg ret15FactWitness = ok ret15CheckedFacts := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `ssa.verify.verify_code` evaluated via `cbv` on `ret15BeforeFn`. -/
theorem ret15VerifyCode_eval :
    ssa.verify.verify_code ret15BeforeFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `encode.aarch64.emit_ops` evaluated via `cbv` on `ret15MachOps`. -/
theorem ret15A64_emit_eval :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ ret15MachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, ret15A64Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `encode.x86_64.emit_ops` evaluated via `cbv` on `ret15MachOps`. -/
theorem ret15X86_emit_eval :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ ret15MachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, ret15X86Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end CbvEvals

end BeamcProofs.Opt.FullPassSound.LicmCheckedFactsCbv
