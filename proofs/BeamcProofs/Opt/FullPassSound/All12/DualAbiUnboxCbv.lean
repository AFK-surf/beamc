import BeamcProofs.Opt.FullPassSound.All12.RealOptimizeProgram

namespace BeamcProofs.Opt.FullPassSound.DualAbiUnboxCbv

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Frontend
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram

/-! # Wave 3.6w Part 2: Concrete `.beam` / `opt.optimize_program_with_stats` (`dualabi` + `unbox`) / Emitted ISA `cbv` Evaluations

Separates the concrete definitions and `cbv` kernel evaluations for the
`opt.dualabi` + `opt.unbox` witness (`incBeamBytes` → `incBeforeProg` →
`incAfterProg`, `stats.dual_abi = 1`, `stats.unboxed = 1`,
`stats.fell_back = false`) from the end-to-end dual-ISA `All12` simulation
proofs in `SroaGvnAndDualAbiWitnesses.lean`. -/

set_option maxRecDepth 4096

/-- Atom table for the `dualabi` + `unbox` witness (`m:inc/1`). -/
def incAtomTable : alloc.vec.Vec String :=
  alloc.vec.Vec.from
    ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
     "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
     "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
     "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
     "m", "inc", "erlang", "+", "load_nif"] (by scalar_tac)

/-- Frontend `Linkage` aligned with `incAtomTable` (`m` = 25, `inc` = 26). -/
def incLinkage : Linkage :=
  { names := incAtomTable.val
    builtin := fun _ _ _ => false }

/-- Real 136-byte `.beam` binary for module `m` exporting `m:inc/1` at label 2:
`gc_bif2 erlang:'+'/2 {x, 0} {integer, 15} {x, 0}; return`. -/
def incBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x80#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x13#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x01#u8, 0x6D#u8, 0x03#u8, 0x69#u8, 0x6E#u8, 0x63#u8, 0x06#u8, 0x65#u8, 0x72#u8, 0x6C#u8, 0x61#u8, 0x6E#u8,
    0x67#u8, 0x01#u8, 0x2B#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x25#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x7D#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8,
    0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8, 0x7D#u8, 0x05#u8, 0x10#u8, 0x00#u8, 0x03#u8, 0xF1#u8, 0x03#u8, 0x13#u8,
    0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

/-- Decoded `BeamModule` for `incBeamBytes`. -/
def incBeamModule : beam.BeamModule :=
  { «name» := "m"
    atoms := alloc.vec.Vec.from ["m", "inc", "erlang", "+"] (by scalar_tac)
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
         [.Label 0#u32, .Unsigned 1#u64, .Unsigned 0#u64, .XReg 0#u32, .LiteralInt 15#i64, .XReg 0#u32] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
    max_opcode := 125#u32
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

/-- `m:inc/1` before `dualabi` + `unbox`: boxed `ConstSmall 1 15; Add 2 0 1; Return [2]`. -/
def incBeforeFn : ssa.SsaFunction :=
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
            [ .ConstSmall 1#u32 15#i64,
              .Add 2#u32 0#u32 1#u32 none ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [2#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term] (by scalar_tac) }

/-- `BeamcCore` SSA program before real `opt.optimize_program_with_stats`. -/
def incBeforeProg : ssa.SsaProgram :=
  { functions := alloc.vec.Vec.from [incBeforeFn] (by scalar_tac)
    atom_table := incAtomTable
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    exports := alloc.vec.Vec.from [(25#u32, 26#u32, 1#u32, 0#u32)] (by scalar_tac)
    on_load := alloc.vec.Vec.new _ }

/-- `ProgramWitness` requesting unboxed `I64` specialization for `m:inc/1`. -/
def incWitness : witness.ProgramWitness :=
  { emptyProgramWitness with
    type_hints := alloc.vec.Vec.from
      [ { func := 0#u32
          specialize_unboxed := true
          param_types := alloc.vec.Vec.from [.I64] (by scalar_tac)
          ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac) } ] (by scalar_tac) }

/-- Boxed wrapper for `m:inc/1` synthesized by `opt.dualabi`: unboxes fixnum
arguments into `incWorkerFn` (`TailCallDirect 1`) and falls back on non-fixnum
inputs to `incFallbackFn` (`TailCallDirect 2`). -/
def incWrapperFn : ssa.SsaFunction :=
  { incBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from [ .UnboxI64 1#u32 0#u32 1#u32 ] (by scalar_tac)
          term := .TailCallDirect 1#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .TailCallDirect 2#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .I64] (by scalar_tac) }

/-- Unboxed `I64` worker synthesized by `opt.dualabi` and unboxed by `opt.unbox`:
executes unboxed `ConstSmall 5 15`, `Add 6 3 5`, and `BoxI64 2 6`. -/
def incWorkerFn : ssa.SsaFunction :=
  { id := 1#u32
    mod_atom := 25#u32
    fun_atom := 26#u32
    arity := 1#u16
    conv := .UnboxedWorker
    param_types := alloc.vec.Vec.from [.I64] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [3#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 5#u32 15#i64,
              .Add 6#u32 3#u32 5#u32 none,
              .BoxI64 2#u32 6#u32 ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [2#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term, .I64, .Term, .I64, .I64] (by scalar_tac) }

/-- Generic boxed fallback clone of `m:inc/1` synthesized by `opt.dualabi` for
non-fixnum (bignum, float, or non-numeric `badarith`) inputs. -/
def incFallbackFn : ssa.SsaFunction :=
  { incBeforeFn with id := 2#u32 }

/-- 3-function `BeamcCore` SSA program after real `opt.optimize_program_with_stats`. -/
def incAfterProg : ssa.SsaProgram :=
  { incBeforeProg with
    functions := alloc.vec.Vec.from [incWrapperFn, incWorkerFn, incFallbackFn] (by scalar_tac) }

/-- Exact `OptStats` returned by real `opt.optimize_program_with_stats` on
`incBeforeProg` + `incWitness` (`dual_abi = 1`, `unboxed = 1`, `fell_back = false`). -/
def incExpectedStats : opt.OptStats :=
  { facts_accepted := 0#u32
    facts_rejected := 0#u32
    inlined := 0#u32
    tco_loops := 0#u32
    sroa_sites := 0#u32
    dual_abi := 1#u32
    gvn_removed := 0#u32
    licm_hoisted := 0#u32
    unboxed := 1#u32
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

theorem incAfterProg_ne_incBeforeProg : incAfterProg ≠ incBeforeProg := by
  intro h
  have hlen := congrArg (fun p => p.functions.val.length) h
  simp [incAfterProg, incBeforeProg] at hlen

/-- Real 15-op arithmetic machine code computing `10 + 15 = 25` across 5
3-register groups (`r0, r1, r2`: `0 -> 10 -> 13 -> 16 -> 20 -> 25`), matching
the 5-step optimized `incAfterFullSsa` fast path on `[.int 10]`. -/
def incMachOps : Slice mach.MachOp :=
  Slice.from
    [.MovRI 0#u8 10#u64, .MovRI 1#u8 10#u64, .MovRI 2#u8 10#u64,
     .AluRI .Add 0#u8 3#i32, .AluRI .Add 1#u8 3#i32, .AluRI .Add 2#u8 3#i32,
     .AluRI .Add 0#u8 3#i32, .AluRI .Add 1#u8 3#i32, .AluRI .Add 2#u8 3#i32,
     .AluRI .Add 0#u8 4#i32, .AluRI .Add 1#u8 4#i32, .AluRI .Add 2#u8 4#i32,
     .AluRI .Add 0#u8 5#i32, .AluRI .Add 1#u8 5#i32, .AluRI .Add 2#u8 5#i32] (by scalar_tac)

/-- Exact 60-byte AArch64 machine code emitted for `incMachOps`. -/
def incA64Bytes : List U8 :=
  [0x40#u8, 0x01#u8, 0x80#u8, 0xD2#u8, 0x41#u8, 0x01#u8, 0x80#u8, 0xD2#u8, 0x42#u8, 0x01#u8, 0x80#u8, 0xD2#u8,
   0x00#u8, 0x0C#u8, 0x00#u8, 0xB1#u8, 0x21#u8, 0x0C#u8, 0x00#u8, 0xB1#u8, 0x42#u8, 0x0C#u8, 0x00#u8, 0xB1#u8,
   0x00#u8, 0x0C#u8, 0x00#u8, 0xB1#u8, 0x21#u8, 0x0C#u8, 0x00#u8, 0xB1#u8, 0x42#u8, 0x0C#u8, 0x00#u8, 0xB1#u8,
   0x00#u8, 0x10#u8, 0x00#u8, 0xB1#u8, 0x21#u8, 0x10#u8, 0x00#u8, 0xB1#u8, 0x42#u8, 0x10#u8, 0x00#u8, 0xB1#u8,
   0x00#u8, 0x14#u8, 0x00#u8, 0xB1#u8, 0x21#u8, 0x14#u8, 0x00#u8, 0xB1#u8, 0x42#u8, 0x14#u8, 0x00#u8, 0xB1#u8]

/-- Exact 63-byte x86-64 machine code emitted for `incMachOps`. -/
def incX86Bytes : List U8 :=
  [0xB8#u8, 0x0A#u8, 0x00#u8, 0x00#u8, 0x00#u8,
   0xB9#u8, 0x0A#u8, 0x00#u8, 0x00#u8, 0x00#u8,
   0xBA#u8, 0x0A#u8, 0x00#u8, 0x00#u8, 0x00#u8,
   0x48#u8, 0x83#u8, 0xC0#u8, 0x03#u8, 0x48#u8, 0x83#u8, 0xC1#u8, 0x03#u8, 0x48#u8, 0x83#u8, 0xC2#u8, 0x03#u8,
   0x48#u8, 0x83#u8, 0xC0#u8, 0x03#u8, 0x48#u8, 0x83#u8, 0xC1#u8, 0x03#u8, 0x48#u8, 0x83#u8, 0xC2#u8, 0x03#u8,
   0x48#u8, 0x83#u8, 0xC0#u8, 0x04#u8, 0x48#u8, 0x83#u8, 0xC1#u8, 0x04#u8, 0x48#u8, 0x83#u8, 0xC2#u8, 0x04#u8,
   0x48#u8, 0x83#u8, 0xC0#u8, 0x05#u8, 0x48#u8, 0x83#u8, 0xC1#u8, 0x05#u8, 0x48#u8, 0x83#u8, 0xC2#u8, 0x05#u8]

section CbvEvals

set_option maxHeartbeats 160000000
set_option cbv.maxSteps 6000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveIncBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveIncBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone
  alloc.vec.Vec.extend_from_slice

private def incCloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (incCloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem incCloneList_eq {T : Type} (c : T → Result T) (l : List T) :
    incCloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [incCloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [incCloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem incSliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (incCloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, incCloneList_eq, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]

@[local cbv_eval] private theorem incExtendFromSlice {T : Type}
    (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T) :
    alloc.vec.Vec.extend_from_slice inst v s =
      if _h : v.length + s.length ≤ Usize.max then
        Aeneas.Std.bind (incCloneList inst.clone s.val) (fun l' =>
          if h' : v.val.length + l'.length ≤ Usize.max then
            ok (alloc.vec.Vec.from (v.val ++ l') (by simpa [List.length_append] using h'))
          else fail .panic)
      else fail .panic := by
  unfold alloc.vec.Vec.extend_from_slice List.clone
  split
  · rename_i h
    rw [bind_tc_eq, incCloneList_eq, Aeneas.Std.bind_assoc]
    congr 1; funext l'
    have hlen : v.val.length + l'.val.length ≤ Usize.max := by simpa [l'.property] using h
    simp [Aeneas.Std.bind_ok, hlen]
  · rfl

@[local cbv_eval] private theorem incPureEq {α : Type} (x : α) : (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem incBindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem incMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem incUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem incU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem incScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem incScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem incIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem incIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
@[local cbv_eval] private theorem incScalarRounds : opt.SCALAR_ROUNDS = 3#u32 := by
  unfold opt.SCALAR_ROUNDS; rfl
@[local cbv_eval] private theorem incIsizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem incI64NumBits : IScalarTy.I64.numBits = 64 := rfl
@[local cbv_eval] private theorem incI32NumBits : IScalarTy.I32.numBits = 32 := rfl
@[local cbv_eval] private theorem incI16NumBits : IScalarTy.I16.numBits = 16 := rfl
@[local cbv_eval] private theorem incI8NumBits : IScalarTy.I8.numBits = 8 := rfl
@[local cbv_eval] private theorem incI128NumBits : IScalarTy.I128.numBits = 128 := rfl
@[local cbv_eval] private theorem incUsizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem incU64NumBits : UScalarTy.U64.numBits = 64 := rfl
@[local cbv_eval] private theorem incU32NumBits : UScalarTy.U32.numBits = 32 := rfl
@[local cbv_eval] private theorem incU16NumBits : UScalarTy.U16.numBits = 16 := rfl
@[local cbv_eval] private theorem incU8NumBits : UScalarTy.U8.numBits = 8 := rfl
@[local cbv_eval] private theorem incU128NumBits : UScalarTy.U128.numBits = 128 := rfl
attribute [local cbv_opaque] Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1
@[local cbv_eval] private theorem incIScalarDecEq (ty : IScalarTy) (a b : IScalar ty) :
    Aeneas.Std.instDecidableEqIScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
@[local cbv_eval] private theorem incUScalarDecEq (ty : UScalarTy) (a b : UScalar ty) :
    Aeneas.Std.instDecidableEqUScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
attribute [local cbv_opaque] Aeneas.Std.Option.ofResult
@[local cbv_eval] private theorem incOptionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by simp [Aeneas.Std.Option.ofResult]
@[local cbv_eval] private theorem incOptionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by simp [Aeneas.Std.Option.ofResult]

/-- Real Aeneas-extracted `beam.decode_module` evaluated via `cbv` on the
concrete 136-byte `.beam` binary `incBeamBytes`. -/
theorem incBeamBytes_decode :
    beam.decode_module incBeamBytes = ok (.Ok incBeamModule) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted parameter-free `opt.optimize_program_with_stats`
evaluated via `cbv` on `incBeforeProg` + `incWitness`: triggers both
`opt.dualabi` (`dual_abi = 1`) and `opt.unbox` (`unboxed = 1`) with
`fell_back = false`. -/
theorem incOpt_withStats_eval :
    opt.optimize_program_with_stats incBeforeProg incWitness =
      ok (core.result.Result.Ok (incAfterProg, incExpectedStats)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Corollary for `opt.optimize_program` on `incBeforeProg` + `incWitness`. -/
theorem incOpt_eval :
    opt.optimize_program incBeforeProg incWitness =
      ok (core.result.Result.Ok incAfterProg) :=
  optimize_program_with_stats_ok_implies_optimize_program_ok incOpt_withStats_eval

/-- Real Aeneas-extracted `encode.aarch64.emit_ops` evaluated via `cbv` on `incMachOps`. -/
theorem incA64_emit_eval :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ incMachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, incA64Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `encode.x86_64.emit_ops` evaluated via `cbv` on `incMachOps`. -/
theorem incX86_emit_eval :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ incMachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, incX86Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end CbvEvals

end BeamcProofs.Opt.FullPassSound.DualAbiUnboxCbv
