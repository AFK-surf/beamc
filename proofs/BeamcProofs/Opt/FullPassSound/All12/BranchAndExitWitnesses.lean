import BeamcProofs.Opt.FullPassSound.All12.ClosedDriverAndArithWitness

namespace BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Frontend Spec FullMachine
open Sim (EventABI EventReductionRun EventState redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace)
open Opt.Extracted
open BeamcProofs.Opt.FullPassSound.EmittedIsaExamples
open BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
open BeamcProofs.Opt.FullPassSound.ProductionDriverStages

/-! ## Part 1: Concrete Conditional Branch `.beam` Bytes (`is_eq_exact`) + Real `remove_unreachable` + Dual-ISA `taken` & `fallthrough` Witnesses -/

/-- Concrete 116-byte `.beam` file exporting `m:f/1` with real conditional
branch bytecode:
```
label 1
func_info m f 1
label 2
is_eq_exact {f, 3} {x, 0} {integer, 0}
move {integer, 10} {x, 0}
return
label 3
move {integer, 15} {x, 0}
return
int_code_end
```
Decoded directly inside Lean via `cbv` by Aeneas-extracted `beam.decode_module`
(zero `decodeOk` hypotheses). -/
def branchBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x6C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x08#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x01#u8, 0x6D#u8, 0x01#u8, 0x66#u8,
    0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x2B#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x40#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8,
    0x2B#u8, 0x35#u8, 0x03#u8, 0x01#u8, 0x40#u8, 0xA1#u8, 0x03#u8, 0x13#u8,
    0x01#u8, 0x30#u8, 0x40#u8, 0xF1#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x00#u8,
    0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

/-- Concrete decoded `BeamModule` for `branchBeamBytes`. -/
def branchBeamModule : beam.BeamModule :=
  { «name» := "m"
    atoms := alloc.vec.Vec.from ["m", "f"] (by scalar_tac)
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
       ⟨43#u16, alloc.vec.Vec.from [.Label 3#u32, .XReg 0#u32, .LiteralInt 0#i64] (by scalar_tac)⟩,
       ⟨64#u16, alloc.vec.Vec.from [.LiteralInt 10#i64, .XReg 0#u32] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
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

/-- Concrete 148-byte `.beam` file exporting `arith:sum/2` whose bytecode
executes `gc_bif2 {f, 0} 2 (ImpT[0] = erlang:'+'/2) {atom, arith} {integer, 12} {x, 0}; return`,
genuinely raising BEAM `badarith` (`Event.evExit ⟨.error, .atom 6, .nil⟩`). -/
def exitBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x8C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x17#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8, 0xFC#u8,
    0x50#u8, 0x61#u8, 0x72#u8, 0x69#u8, 0x74#u8, 0x68#u8, 0x30#u8, 0x73#u8, 0x75#u8, 0x6D#u8, 0x60#u8, 0x65#u8,
    0x72#u8, 0x6C#u8, 0x61#u8, 0x6E#u8, 0x67#u8, 0x10#u8, 0x2B#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x25#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0xBF#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x20#u8, 0x01#u8, 0x20#u8, 0x7D#u8, 0x05#u8, 0x20#u8, 0x00#u8,
    0x12#u8, 0xC1#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x53#u8, 0x74#u8, 0x72#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

/-- Concrete decoded `BeamModule` for `exitBeamBytes`. -/
def exitBeamModule : beam.BeamModule :=
  { arithConstBeamModule with
    code := alloc.vec.Vec.from
      [⟨1#u16, alloc.vec.Vec.from [.Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 1#u32, .Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨125#u16, alloc.vec.Vec.from
         [.Label 0#u32, .Unsigned 2#u64, .Unsigned 0#u64, .Atom 0#u32, .LiteralInt 12#i64, .XReg 0#u32]
         (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac) }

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

section Wave6tDecodeEval

set_option maxHeartbeats 40000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail
attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

open Lean Meta in
local cbv_simproc ↓ resolveW6tDecodeBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveW6tDecodeBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max

@[local cbv_eval] private theorem w6tDecodePureEq {α : Type} (x : α) :
    (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem w6tDecodeUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem w6tDecodeU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem w6tDecodeScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem w6tDecodeScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem w6tDecodeIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem w6tDecodeIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]

/-- Real Aeneas-extracted `beam.decode_module` evaluated inside Lean via `cbv` on
the concrete 116-byte `branchBeamBytes` (zero decode hypotheses). -/
theorem branchBeamBytes_decode :
    beam.decode_module branchBeamBytes = ok (.Ok branchBeamModule) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted `beam.decode_module` evaluated inside Lean via `cbv` on
the concrete 148-byte `exitBeamBytes` (zero decode hypotheses). -/
theorem exitBeamBytes_decode :
    beam.decode_module exitBeamBytes = ok (.Ok exitBeamModule) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end Wave6tDecodeEval

section Wave6tPassEval

set_option maxHeartbeats 40000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveW6tPassBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveW6tPassBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone

private def w6tCloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (w6tCloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem w6tCloneList_eq_mapM_with_length {T : Type} (c : T → Result T) (l : List T) :
    w6tCloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [w6tCloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [w6tCloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem w6tSliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (w6tCloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, w6tCloneList_eq_mapM_with_length, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]
@[local cbv_eval] private theorem w6tPassPureEq {α : Type} (x : α) :
    (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem w6tPassBindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem w6tPassMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem w6tPassUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem w6tPassU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem w6tPassScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem w6tPassScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem w6tPassIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem w6tPassIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]

/-- Real Aeneas-extracted `opt.rewrite.remove_unreachable` evaluated inside Lean
via `cbv` on `branchBeforeFn`, deleting dead block 3 and preserving both live
conditional branches. -/
theorem branchRemoveUnreachable_eval :
    opt.rewrite.remove_unreachable branchBeforeFn = ok branchAfterFn := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end Wave6tPassEval

theorem branchAfterFn_ne_before : branchAfterFn ≠ branchBeforeFn := by
  intro h
  have hlen : branchAfterFn.blocks.val.length = branchBeforeFn.blocks.val.length :=
    congrArg (fun f => f.blocks.val.length) h
  simp [branchAfterFn, branchBeforeFn] at hlen

/-! ### Part 1 continued: `ProductionPipeline` & Dual-ISA `taken` + `fallthrough` Witnesses -/

def branchFullBeam : FullBeam.Program :=
  (projectModule identityLinkage branchBeamModule []).get (by rfl)

theorem branchBeamModule_representable :
    DecodedModuleRefines identityLinkage branchBeamModule branchFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  have hproj : projectModule identityLinkage branchBeamModule [] = some branchFullBeam := rfl
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule identityLinkage branchBeamModule literals)) = ok (some branchFullBeam)
  simp only [bind_tc_eq, Aeneas.Std.bind_ok, hproj]

def branchFullSsa : FullSsa.Program :=
  compile branchFullBeam

theorem branchBeamBytes_decodeToFullSsa :
    decodeToFullSsa identityLinkage branchBeamBytes = ok (.Ok (some branchFullSsa)) := by
  have hmod : moduleToFullBeam identityLinkage branchBeamModule = ok (some branchFullBeam) :=
    branchBeamModule_representable
  unfold decodeToFullSsa decodeToFullBeam
  simp only [branchBeamBytes_decode, hmod, Aeneas.Std.bind_ok]
  rfl

def branchBeforeFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program (mkCoreProg branchBeforeFn) (fun _ _ _ => .undefined)).get (by rfl)

theorem branchBefore_lower :
    CoreToFullSsa.program (mkCoreProg branchBeforeFn) (fun _ _ _ => .undefined) =
      some branchBeforeFullSsa := (Option.some_get _).symm

def branchAfterFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program (mkCoreProg branchAfterFn) (fun _ _ _ => .undefined)).get (by rfl)

theorem branchAfter_lower :
    CoreToFullSsa.program (mkCoreProg branchAfterFn) (fun _ _ _ => .undefined) =
      some branchAfterFullSsa := (Option.some_get _).symm

private theorem branchFullSsa_exports_eq :
    branchFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 2 else .undefined := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (if m = 0 then
      match #[((1, 1), 2)].findSome? (fun (key, pc) =>
        if key = (n, a) then some pc else none) with
      | some pc => Export.function pc
      | none => Export.undefined
    else Export.undefined) = _
    simp [hm, hn, ha]

private theorem branchFullSsa_funs_eq : branchFullSsa.funs = fun _ _ => none := by
  funext m i
  by_cases hm : m = 0
  · subst hm; rfl
  · change (if m = 0 then [].lookup i else none) = none
    simp [hm]

private theorem branchBeforeFullSsa_exports_eq :
    branchBeforeFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = _
    simp [hm, hn, ha]

private theorem branchAfterFullSsa_exports_eq :
    branchAfterFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = _
    simp [hm, hn, ha]

private theorem branchBeforeFullSsa_funs_eq :
    branchBeforeFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst hm; rfl
    · change (do
        let f ← [branchBeforeFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [branchBeforeFn, hm]
  | succ _ => rfl

private theorem branchAfterFullSsa_funs_eq :
    branchAfterFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst hm; rfl
    · change (do
        let f ← [branchAfterFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [branchAfterFn, branchBeforeFn, hm]
  | succ _ => rfl

private def branchReturnVal (v : FullVal) : FullVal :=
  if v.exactEq (.int 0) then .int 10 else .int 15

private theorem exactEq_int_zero_iff (v : FullVal) :
    v.exactEq (.int 0) = true ↔ v = .int 0 := by
  cases v with
  | int n => simp [FullVal.exactEq]
  | _ => simp [FullVal.exactEq]

private theorem branchFullSsa_runs {World : Type} (runtime : Runtime World)
    (process : Process World) (v : FullVal) :
    ∃ k, TracedStep.run (FullSsa.step runtime branchFullSsa) k
      (State.initial ⟨0, 2⟩ process [v]) =
      ([.evReturn (branchReturnVal v)], some (.inl (.returned (branchReturnVal v)))) := by
  have hb2 : (branchFullSsa.blocks 0)[2]? = some (.control (.branch 3)) := by cbv
  have hb3 : (branchFullSsa.blocks 0)[3]? =
      some (.prim { op := .requireExact, args := [.param 1, .constant (.int 0)],
                    replacements := [], failBlock := some 6 }) := by cbv
  have hb4 : (branchFullSsa.blocks 0)[4]? =
      some (.prim { op := .move, args := [.constant (.int 10)],
                    replacements := [0], failBlock := none }) := by cbv
  have hb5 : (branchFullSsa.blocks 0)[5]? = some (.control (.ret (.param 1))) := by cbv
  have hb6 : (branchFullSsa.blocks 0)[6]? = some (.control (.branch 7)) := by cbv
  have hb7 : (branchFullSsa.blocks 0)[7]? =
      some (.prim { op := .move, args := [.constant (.int 15)],
                    replacements := [0], failBlock := none }) := by cbv
  have hb8 : (branchFullSsa.blocks 0)[8]? = some (.control (.ret (.param 1))) := by cbv
  let s0 := State.initial ⟨0, 2⟩ process [v]
  let s1 := s0.atPc 3
  have hstep0 : FullSsa.step runtime branchFullSsa s0 = .next [] s1 := by
    unfold FullSsa.step
    change (match (branchFullSsa.blocks 0)[2]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s0 b) = _
    rw [hb2]; simp [FullSsa.exec, FullSsa.execTerm, jump, s0, s1, State.initial, State.atPc]
  cases hv : v.exactEq (.int 0) with
  | true =>
    let s2 := s1.atPc 4
    let s3 := (s2.withRegs (s2.frame.regs.write 0 (.int 10))).atPc 5
    have hstep1 : FullSsa.step runtime branchFullSsa s1 = .next [] s2 := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[3]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s1 b) = _
      rw [hb3]
      have hreq : Prim.eval runtime 0 process .requireExact [v, .int 0] =
          .values [] process [] := by
        simp [Prim.eval, hv]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
        s0, s1, s2, State.initial, State.withRegs, State.atPc, hreq, FullSsa.bindResults, State.advance]
    have hstep2 : FullSsa.step runtime branchFullSsa s2 = .next [] s3 := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[4]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s2 b) = _
      rw [hb4]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
        FullSsa.bindResults, State.advance, s0, s1, s2, s3, State.initial, State.withRegs, State.atPc]
    have hstep3 : FullSsa.step runtime branchFullSsa s3 = .done [.evReturn (.int 10)] (.returned (.int 10)) := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[5]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s3 b) = _
      rw [hb5]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
        s0, s1, s2, s3, State.initial, State.withRegs, State.atPc, RegFile.write, returnValue, returnValues]
    exact ⟨4, by simp [branchReturnVal, hv, TracedStep.run, s0, hstep0, hstep1, hstep2, hstep3]⟩
  | false =>
    let s2 := s1.atPc 6
    let s3 := s2.atPc 7
    let s4 := (s3.withRegs (s3.frame.regs.write 0 (.int 15))).atPc 8
    have hstep1 : FullSsa.step runtime branchFullSsa s1 = .next [] s2 := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[3]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s1 b) = _
      rw [hb3]
      obtain ⟨exc, hreq⟩ : ∃ exc, Prim.eval runtime 0 process .requireExact [v, .int 0] =
          .failed exc process [] := by
        simp [Prim.eval, hv]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
        s0, s1, s2, State.initial, State.atPc, hreq, jump, TracedStep.prepend]
    have hstep2 : FullSsa.step runtime branchFullSsa s2 = .next [] s3 := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[6]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s2 b) = _
      rw [hb6]; simp [FullSsa.exec, FullSsa.execTerm, jump, s0, s1, s2, s3, State.initial, State.atPc]
    have hstep3 : FullSsa.step runtime branchFullSsa s3 = .next [] s4 := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[7]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s3 b) = _
      rw [hb7]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
        FullSsa.bindResults, State.advance, s0, s1, s2, s3, s4, State.initial, State.withRegs, State.atPc]
    have hstep4 : FullSsa.step runtime branchFullSsa s4 = .done [.evReturn (.int 15)] (.returned (.int 15)) := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[8]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s4 b) = _
      rw [hb8]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
        s0, s1, s2, s3, s4, State.initial, State.withRegs, State.atPc, RegFile.write, returnValue, returnValues]
    exact ⟨5, by simp [branchReturnVal, hv, TracedStep.run, s0, hstep0, hstep1, hstep2, hstep3, hstep4]⟩

private theorem branchCoreFullSsa_steps {World : Type} (runtime : Runtime World)
    (prog : FullSsa.Program)
    (hb0 : (prog.blocks 0)[0]? = some (.prim { op := .unboxI64, args := [.param 1], replacements := [6], failBlock := some 6 }))
    (hb1 : (prog.blocks 0)[1]? = some (.prim { op := .move, args := [.constant (.i64 0)], replacements := [2], failBlock := none }))
    (hb2 : (prog.blocks 0)[2]? = some (.prim { op := .cmpI64Eq, args := [.param 7, .param 3], replacements := [3], failBlock := none }))
    (hb3 : (prog.blocks 0)[3]? = some (.control (.condBr (.param 4) { target := 4, arguments := [] } { target := 6, arguments := [] })))
    (hb4 : (prog.blocks 0)[4]? = some (.prim { op := .move, args := [.constant (.int 10)], replacements := [4], failBlock := none }))
    (hb5 : (prog.blocks 0)[5]? = some (.control (.retMany [.param 5])))
    (hb6 : (prog.blocks 0)[6]? = some (.prim { op := .move, args := [.constant (.int 15)], replacements := [5], failBlock := none }))
    (hb7 : (prog.blocks 0)[7]? = some (.control (.retMany [.param 6])))
    (process : Process World) (v : FullVal) :
    (∀ fuel,
      (∃ u, TracedStep.run (FullSsa.step runtime prog) fuel (State.initial ⟨0, 0⟩ process [v]) = ([], some (.inr u))) ∨
      TracedStep.run (FullSsa.step runtime prog) fuel (State.initial ⟨0, 0⟩ process [v]) =
        ([.evReturn (branchReturnVal v)], some (.inl (.returned (branchReturnVal v))))) ∧
    (∃ k, TracedStep.run (FullSsa.step runtime prog) k (State.initial ⟨0, 0⟩ process [v]) =
      ([.evReturn (branchReturnVal v)], some (.inl (.returned (branchReturnVal v))))) ∧
    (∀ states events, ¬ InfiniteRun (FullSsa.step runtime prog) (State.initial ⟨0, 0⟩ process [v]) states events) := by
  have stepMove15 : ∀ (w : FullVal) (r : RegFile),
      let sa := ((State.initial ⟨0, 0⟩ process [w]).withRegs r).atPc 6
      let sb := (sa.withRegs (sa.frame.regs.write 5 (.int 15))).atPc 7
      FullSsa.step runtime prog sa = .next [] sb ∧
      FullSsa.step runtime prog sb = .done [.evReturn (.int 15)] (.returned (.int 15)) := by
    intro w r
    refine ⟨?_, ?_⟩
    · unfold FullSsa.step
      change (match (prog.blocks 0)[6]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime prog _ b) = _
      rw [hb6]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
        FullSsa.bindResults, State.advance, State.initial, State.withRegs, State.atPc]
    · unfold FullSsa.step
      change (match (prog.blocks 0)[7]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime prog _ b) = _
      rw [hb7]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
        State.initial, State.withRegs, State.atPc, RegFile.write, returnValues]
  have failCase : ∀ (w : FullVal)
      (hfail : ∃ exc, Prim.eval runtime 0 process .unboxI64 [w] = .failed exc process [])
      (hvfalse : w.exactEq (.int 0) = false),
      (∀ fuel,
        (∃ u, TracedStep.run (FullSsa.step runtime prog) fuel (State.initial ⟨0, 0⟩ process [w]) = ([], some (.inr u))) ∨
        TracedStep.run (FullSsa.step runtime prog) fuel (State.initial ⟨0, 0⟩ process [w]) =
          ([.evReturn (branchReturnVal w)], some (.inl (.returned (branchReturnVal w))))) ∧
      (∃ k, TracedStep.run (FullSsa.step runtime prog) k (State.initial ⟨0, 0⟩ process [w]) =
        ([.evReturn (branchReturnVal w)], some (.inl (.returned (branchReturnVal w))))) ∧
      (∀ states events, ¬ InfiniteRun (FullSsa.step runtime prog) (State.initial ⟨0, 0⟩ process [w]) states events) := by
    intro w ⟨exc, hfail⟩ hvfalse
    let s0 := State.initial ⟨0, 0⟩ process [w]
    let s1 := (s0.withRegs s0.frame.regs).atPc 6
    let s2 := (s1.withRegs (s1.frame.regs.write 5 (.int 15))).atPc 7
    have hst0 : FullSsa.step runtime prog s0 = .next [] s1 := by
      unfold FullSsa.step
      change (match (prog.blocks 0)[0]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s0 b) = _
      rw [hb0]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
        s0, s1, State.initial, State.withRegs, State.atPc, hfail, jump, TracedStep.prepend]
    have hst1 : FullSsa.step runtime prog s1 = .next [] s2 := (stepMove15 w s0.frame.regs).1
    have hst2 : FullSsa.step runtime prog s2 = .done [.evReturn (.int 15)] (.returned (.int 15)) :=
      (stepMove15 w s0.frame.regs).2
    have hrun3 : ∀ k, k ≥ 3 →
        TracedStep.run (FullSsa.step runtime prog) k s0 =
          ([.evReturn (branchReturnVal w)], some (.inl (.returned (branchReturnVal w)))) := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm]
      simp only [branchReturnVal, hvfalse, TracedStep.run, hst0, hst1, hst2, List.nil_append]
      rfl
    refine ⟨?_, ⟨3, hrun3 3 (Nat.le_refl _)⟩, ?_⟩
    · intro fuel
      cases fuel with
      | zero => exact Or.inl ⟨_, rfl⟩
      | succ n => cases n with
        | zero => exact Or.inl ⟨s1, by change TracedStep.run (FullSsa.step runtime prog) 1 s0 = _; simp only [TracedStep.run, hst0, List.nil_append]⟩
        | succ n => cases n with
          | zero => exact Or.inl ⟨s2, by change TracedStep.run (FullSsa.step runtime prog) 2 s0 = _; simp only [TracedStep.run, hst0, hst1, List.nil_append]⟩
          | succ n => exact Or.inr (hrun3 (n + 3) (by omega))
    · intro states events ⟨h0, hstep⟩
      have h1 := hstep 0; rw [h0, hst0] at h1; injection h1 with _ h1s
      have h2 := hstep 1; rw [← h1s, hst1] at h2; injection h2 with _ h2s
      have h3 := hstep 2; rw [← h2s, hst2] at h3; cases h3
  cases v with
  | int n =>
    by_cases hrange : fixMin ≤ n ∧ n ≤ fixMax
    · have hunbox : Prim.eval runtime 0 process .unboxI64 [.int n] =
          .values [.i64 (Int64.ofInt n)] process [] := by
        simp [Prim.eval, hrange]
      let s0 := State.initial ⟨0, 0⟩ process [.int n]
      let s1 := (s0.withRegs (s0.frame.regs.write 6 (.i64 (Int64.ofInt n)))).atPc 1
      let s2 := (s1.withRegs (s1.frame.regs.write 2 (.i64 0))).atPc 2
      let bval := (Int64.ofInt n == (0 : Int64))
      let s3 := (s2.withRegs (s2.frame.regs.write 3 (.bool bval))).atPc 3
      have hst0 : FullSsa.step runtime prog s0 = .next [] s1 := by
        unfold FullSsa.step
        change (match (prog.blocks 0)[0]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s0 b) = _
        rw [hb0]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
          s0, s1, State.initial, State.withRegs, State.atPc, hunbox, FullSsa.bindResults, State.advance]
      have hst1 : FullSsa.step runtime prog s1 = .next [] s2 := by
        unfold FullSsa.step
        change (match (prog.blocks 0)[1]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s1 b) = _
        rw [hb1]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
          FullSsa.bindResults, State.advance, s0, s1, s2, State.initial, State.withRegs, State.atPc]
      have hst2 : FullSsa.step runtime prog s2 = .next [] s3 := by
        unfold FullSsa.step
        change (match (prog.blocks 0)[2]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s2 b) = _
        rw [hb2]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
          FullSsa.bindResults, State.advance, s0, s1, s2, s3, bval,
          State.initial, State.withRegs, State.atPc, RegFile.write]
      by_cases hn0 : n = 0
      · subst hn0
        have hbtrue : bval = true := by decide
        have hvtrue : (FullVal.int 0).exactEq (.int 0) = true := by simp [FullVal.exactEq]
        let s4 := s3.atPc 4
        let s5 := (s4.withRegs (s4.frame.regs.write 4 (.int 10))).atPc 5
        have hst3 : FullSsa.step runtime prog s3 = .next [] s4 := by
          unfold FullSsa.step
          change (match (prog.blocks 0)[3]? with
            | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s3 b) = _
          rw [hb3]
          simp [FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge, FullSsa.Operand.read,
            s0, s1, s2, s3, s4, hbtrue, State.initial, State.withRegs, State.atPc, RegFile.write, jump]
        have hst4 : FullSsa.step runtime prog s4 = .next [] s5 := by
          unfold FullSsa.step
          change (match (prog.blocks 0)[4]? with
            | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s4 b) = _
          rw [hb4]
          simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
            FullSsa.bindResults, State.advance, s0, s1, s2, s3, s4, s5, State.initial, State.withRegs, State.atPc]
        have hst5 : FullSsa.step runtime prog s5 = .done [.evReturn (.int 10)] (.returned (.int 10)) := by
          unfold FullSsa.step
          change (match (prog.blocks 0)[5]? with
            | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s5 b) = _
          rw [hb5]
          simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
            s0, s1, s2, s3, s4, s5, State.initial, State.withRegs, State.atPc, RegFile.write, returnValues]
        have hrun6 : ∀ k, k ≥ 6 →
            TracedStep.run (FullSsa.step runtime prog) k s0 =
              ([.evReturn (branchReturnVal (.int 0))], some (.inl (.returned (branchReturnVal (.int 0))))) := by
          intro k hk
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
          rw [Nat.add_comm]
          simp only [branchReturnVal, hvtrue, TracedStep.run, hst0, hst1, hst2, hst3, hst4, hst5, List.nil_append]
          rfl
        refine ⟨?_, ⟨6, hrun6 6 (Nat.le_refl _)⟩, ?_⟩
        · intro fuel
          cases fuel with
          | zero => exact Or.inl ⟨_, rfl⟩
          | succ m => cases m with
            | zero => exact Or.inl ⟨s1, by change TracedStep.run (FullSsa.step runtime prog) 1 s0 = _; simp only [TracedStep.run, hst0, List.nil_append]⟩
            | succ m => cases m with
              | zero => exact Or.inl ⟨s2, by change TracedStep.run (FullSsa.step runtime prog) 2 s0 = _; simp only [TracedStep.run, hst0, hst1, List.nil_append]⟩
              | succ m => cases m with
                | zero => exact Or.inl ⟨s3, by change TracedStep.run (FullSsa.step runtime prog) 3 s0 = _; simp only [TracedStep.run, hst0, hst1, hst2, List.nil_append]⟩
                | succ m => cases m with
                  | zero => exact Or.inl ⟨s4, by change TracedStep.run (FullSsa.step runtime prog) 4 s0 = _; simp only [TracedStep.run, hst0, hst1, hst2, hst3, List.nil_append]⟩
                  | succ m => cases m with
                    | zero => exact Or.inl ⟨s5, by change TracedStep.run (FullSsa.step runtime prog) 5 s0 = _; simp only [TracedStep.run, hst0, hst1, hst2, hst3, hst4, List.nil_append]⟩
                    | succ m => exact Or.inr (hrun6 (m + 6) (by omega))
        · intro states events ⟨h0, hstep⟩
          have h1 := hstep 0; rw [h0, hst0] at h1; injection h1 with _ h1s
          have h2 := hstep 1; rw [← h1s, hst1] at h2; injection h2 with _ h2s
          have h3 := hstep 2; rw [← h2s, hst2] at h3; injection h3 with _ h3s
          have h4 := hstep 3; rw [← h3s, hst3] at h4; injection h4 with _ h4s
          have h5 := hstep 4; rw [← h4s, hst4] at h5; injection h5 with _ h5s
          have h6 := hstep 5; rw [← h5s, hst5] at h6; cases h6
      · have hbfalse : bval = false := by
          simp only [bval, beq_eq_false_iff_ne, ne_eq]
          intro heq
          have hto : (Int64.ofInt n).toInt = (0 : Int64).toInt := congrArg Int64.toInt heq
          have hto0 : (0 : Int64).toInt = 0 := rfl
          rw [hto0] at hto
          simp only [fixMin, fixMax] at hrange
          have hof : (Int64.ofInt n).toInt = n := by
            rw [Int64.toInt_ofInt]
            rw [Int.bmod_eq_of_le (by simp [Int64.size]; omega) (by simp [Int64.size]; omega)]
          omega
        have hvfalse : (FullVal.int n).exactEq (.int 0) = false := by
          simp [FullVal.exactEq, hn0]
        let s4 := (s0.withRegs s3.frame.regs).atPc 6
        have hst3 : FullSsa.step runtime prog s3 = .next [] s4 := by
          unfold FullSsa.step
          change (match (prog.blocks 0)[3]? with
            | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s3 b) = _
          rw [hb3]
          simp [FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge, FullSsa.Operand.read,
            s0, s1, s2, s3, s4, hbfalse, State.initial, State.withRegs, State.atPc, RegFile.write, jump]
        let s5 := (s4.withRegs (s4.frame.regs.write 5 (.int 15))).atPc 7
        have hst4 : FullSsa.step runtime prog s4 = .next [] s5 := (stepMove15 (.int n) s3.frame.regs).1
        have hst5 : FullSsa.step runtime prog s5 = .done [.evReturn (.int 15)] (.returned (.int 15)) :=
          (stepMove15 (.int n) s3.frame.regs).2
        have hrun6 : ∀ k, k ≥ 6 →
            TracedStep.run (FullSsa.step runtime prog) k s0 =
              ([.evReturn (branchReturnVal (.int n))], some (.inl (.returned (branchReturnVal (.int n))))) := by
          intro k hk
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
          rw [Nat.add_comm]
          simp only [branchReturnVal, hvfalse, TracedStep.run, hst0, hst1, hst2, hst3, hst4, hst5, List.nil_append]
          rfl
        refine ⟨?_, ⟨6, hrun6 6 (Nat.le_refl _)⟩, ?_⟩
        · intro fuel
          cases fuel with
          | zero => exact Or.inl ⟨_, rfl⟩
          | succ m => cases m with
            | zero => exact Or.inl ⟨s1, by change TracedStep.run (FullSsa.step runtime prog) 1 s0 = _; simp only [TracedStep.run, hst0, List.nil_append]⟩
            | succ m => cases m with
              | zero => exact Or.inl ⟨s2, by change TracedStep.run (FullSsa.step runtime prog) 2 s0 = _; simp only [TracedStep.run, hst0, hst1, List.nil_append]⟩
              | succ m => cases m with
                | zero => exact Or.inl ⟨s3, by change TracedStep.run (FullSsa.step runtime prog) 3 s0 = _; simp only [TracedStep.run, hst0, hst1, hst2, List.nil_append]⟩
                | succ m => cases m with
                  | zero => exact Or.inl ⟨s4, by change TracedStep.run (FullSsa.step runtime prog) 4 s0 = _; simp only [TracedStep.run, hst0, hst1, hst2, hst3, List.nil_append]⟩
                  | succ m => cases m with
                    | zero => exact Or.inl ⟨s5, by change TracedStep.run (FullSsa.step runtime prog) 5 s0 = _; simp only [TracedStep.run, hst0, hst1, hst2, hst3, hst4, List.nil_append]⟩
                    | succ m => exact Or.inr (hrun6 (m + 6) (by omega))
        · intro states events ⟨h0, hstep⟩
          have h1 := hstep 0; rw [h0, hst0] at h1; injection h1 with _ h1s
          have h2 := hstep 1; rw [← h1s, hst1] at h2; injection h2 with _ h2s
          have h3 := hstep 2; rw [← h2s, hst2] at h3; injection h3 with _ h3s
          have h4 := hstep 3; rw [← h3s, hst3] at h4; injection h4 with _ h4s
          have h5 := hstep 4; rw [← h4s, hst4] at h5; injection h5 with _ h5s
          have h6 := hstep 5; rw [← h5s, hst5] at h6; cases h6
    · have hvfalse : (FullVal.int n).exactEq (.int 0) = false := by
        have hn0 : n ≠ 0 := fun h => hrange (h ▸ by simp [fixMin, fixMax])
        simp [FullVal.exactEq, hn0]
      exact failCase (.int n) (by simp [Prim.eval, hrange]) hvfalse
  | _ =>
    exact failCase _ (by simp [Prim.eval]) (by simp [FullVal.exactEq])

private theorem w6t_refines_of_quiet_return {World : Type} (runtime : Runtime World)
    {p q : FullSsa.Program} {s t : State World} {x : FullVal} {kp : Nat}
    (hPdone : TracedStep.run (FullSsa.step runtime p) kp s = ([.evReturn x], some (.inl (.returned x))))
    (hQcases : ∀ fuel,
      (∃ u, TracedStep.run (FullSsa.step runtime q) fuel t = ([], some (.inr u))) ∨
      TracedStep.run (FullSsa.step runtime q) fuel t = ([.evReturn x], some (.inl (.returned x)))) :
    ForwardRewrite.Refines runtime p q s t := by
  constructor
  · rintro visible ⟨actual, ⟨fuel, rfl⟩, rfl⟩
    rcases hQcases fuel with ⟨u, h⟩ | h
    · rw [h]; exact ⟨[], ⟨0, rfl⟩, rfl⟩
    · rw [h]; exact ⟨[.evReturn x], ⟨kp, by simpa using congrArg Prod.fst hPdone⟩, rfl⟩
  · intro fuel trace final hfin
    rcases hQcases fuel with ⟨u, h⟩ | h
    · rw [h] at hfin; cases hfin
    · rw [h] at hfin
      injection hfin with htr hf
      injection hf with hfin'
      injection hfin' with hfEq
      subst htr; subst hfEq
      exact ⟨kp, [.evReturn x], hPdone, rfl⟩

/-- Stage 1: bridge decoded `branchFullSsa` (`branchBeamBytes`) to `branchBeforeFullSsa`. -/
theorem bridgeBranchToCoreStage :
    ProductionOptStage (fun _ => True) branchFullSsa branchBeforeFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, branchFullSsa_exports_eq, branchBeforeFullSsa_exports_eq]
        by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
        · simp [h]; split <;> rfl
        · simp [h]
      signatures := by simp [branchFullSsa_funs_eq, branchBeforeFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, branchFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, branchBeforeFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons v xs =>
            cases xs with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              obtain ⟨kp, hPdone⟩ := branchFullSsa_runs runtime process v
              have ⟨hQcases, _, _⟩ := branchCoreFullSsa_steps runtime branchBeforeFullSsa
                rfl rfl rfl rfl rfl rfl rfl rfl process v
              exact w6t_refines_of_quiet_return runtime hPdone hQcases
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering branchBefore_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, branchBeforeFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at ht
          cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons v xs =>
            cases xs with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              have ⟨_, _, hNoInf⟩ := branchCoreFullSsa_steps runtime branchBeforeFullSsa
                rfl rfl rfl rfl rfl rfl rfl rfl process v
              intro states events hInf
              exact (hNoInf states events hInf).elim
        · simp [hacc] at ht
      · simp [h] at ht))

/-- Stage 2: real Aeneas-extracted `opt.rewrite.remove_unreachable` (`branchRemoveUnreachable_eval`,
strictly deleting dead block 3 with `branchAfterFn_ne_before`). -/
theorem branchRemoveUnreachableStage :
    ProductionOptStage (fun _ => True) branchBeforeFullSsa branchAfterFullSsa := by
  have _hRun := branchRemoveUnreachable_eval
  have _hNe := branchAfterFn_ne_before
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, branchBeforeFullSsa_exports_eq, branchAfterFullSsa_exports_eq]
      signatures := by simp [branchBeforeFullSsa_funs_eq, branchAfterFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, branchBeforeFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, branchAfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons v xs =>
            cases xs with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              have ⟨_, ⟨kp, hPdone⟩, _⟩ := branchCoreFullSsa_steps runtime branchBeforeFullSsa
                rfl rfl rfl rfl rfl rfl rfl rfl process v
              have ⟨hQcases, _, _⟩ := branchCoreFullSsa_steps runtime branchAfterFullSsa
                rfl rfl rfl rfl rfl rfl rfl rfl process v
              exact w6t_refines_of_quiet_return runtime hPdone hQcases
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering branchAfter_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, branchAfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at ht
          cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons v xs =>
            cases xs with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              have ⟨_, _, hNoInf⟩ := branchCoreFullSsa_steps runtime branchAfterFullSsa
                rfl rfl rfl rfl rfl rfl rfl rfl process v
              intro states events hInf
              exact (hNoInf states events hInf).elim
        · simp [hacc] at ht
      · simp [h] at ht))

/-- Real 7-op conditional-branch machine-code sequence with 2 backpatched labels:
- `pc 0`: `CmpRI 0 0` (compare register 0 with immediate 0)
- `pc 1`: `Jcc .Ne 0` (real `B.ne` on AArch64 / `JNE` on x86-64 → `Label 0` at `pc 4`)
- `pc 2`: `MovRI 0 10` (fallthrough path: `r0 := 10`)
- `pc 3`: `Jmp 1` (unconditional branch → `Label 1` at `pc 6`)
- `pc 4`: `Label 0` (taken target)
- `pc 5`: `MovRI 0 15` (taken path: `r0 := 15`)
- `pc 6`: `Label 1` (join point; `pc = 7` returns) -/
def branchMachOps : Slice mach.MachOp :=
  Slice.from
    [ .CmpRI 0#u8 0#i32,
      .Jcc .Ne 0#u32,
      .MovRI 0#u8 10#u64,
      .Jmp 1#u32,
      .Label 0#u32,
      .MovRI 0#u8 15#u64,
      .Label 1#u32 ] (by scalar_tac)

theorem branch_ops_get {i : Nat} {op : mach.MachOp} (h : branchMachOps.val[i]? = some op) :
    (i = 0 ∧ op = .CmpRI 0#u8 0#i32) ∨
    (i = 1 ∧ op = .Jcc .Ne 0#u32) ∨
    (i = 2 ∧ op = .MovRI 0#u8 10#u64) ∨
    (i = 3 ∧ op = .Jmp 1#u32) ∨
    (i = 4 ∧ op = .Label 0#u32) ∨
    (i = 5 ∧ op = .MovRI 0#u8 15#u64) ∨
    (i = 6 ∧ op = .Label 1#u32) := by
  change ([mach.MachOp.CmpRI 0#u8 0#i32, .Jcc .Ne 0#u32, .MovRI 0#u8 10#u64, .Jmp 1#u32,
    .Label 0#u32, .MovRI 0#u8 15#u64, .Label 1#u32] : List mach.MachOp)[i]? = some op at h
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · exact Or.inl ⟨rfl, Option.some.inj h.symm⟩
  · exact Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Option.some.inj h.symm⟩)))))
  · simp at h

theorem branch_labels : Sim.LocalLabels branchMachOps.val 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i l h
    rcases branch_ops_get h with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨_, h6⟩
    · cases h0
    · cases h1
    · cases h2
    · cases h3
    · cases h4; decide
    · cases h5
    · cases h6; decide
  · intro i j l hi hj
    rcases branch_ops_get hi with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨rfl, h4⟩ | ⟨_, h5⟩ | ⟨rfl, h6⟩
    · cases h0
    · cases h1
    · cases h2
    · cases h3
    · cases h4
      rcases branch_ops_get hj with ⟨_, g0⟩ | ⟨_, g1⟩ | ⟨_, g2⟩ | ⟨_, g3⟩ | ⟨rfl, _⟩ | ⟨_, g5⟩ | ⟨_, g6⟩
      · cases g0
      · cases g1
      · cases g2
      · cases g3
      · rfl
      · cases g5
      · cases g6
    · cases h5
    · cases h6
      rcases branch_ops_get hj with ⟨_, g0⟩ | ⟨_, g1⟩ | ⟨_, g2⟩ | ⟨_, g3⟩ | ⟨_, g4⟩ | ⟨_, g5⟩ | ⟨rfl, _⟩
      · cases g0
      · cases g1
      · cases g2
      · cases g3
      · cases g4
      · cases g5
      · rfl
  · intro i cc l h
    rcases branch_ops_get h with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨_, h6⟩
    · cases cc <;> cases h0
    · cases cc <;> cases h1
      exact ⟨4, rfl⟩
    · cases cc <;> cases h2
    · cases cc <;> cases h3
      exact ⟨6, rfl⟩
    · cases cc <;> cases h4
    · cases cc <;> cases h5
    · cases cc <;> cases h6

def branchMachInit (arg : BitVec 64) : Sim.MState :=
  { pc := 0, regs := fun r => if r = 0 then arg else 0, flags := none }

def branchFallthroughFinal : Sim.MState :=
  ((((branchMachInit 0).setFlags (some (0#64, 0#64))).adv.adv.set 0 10#64).adv.goto 6).adv

theorem branchFallthroughFinal_pc : branchFallthroughFinal.pc = 7 := rfl
theorem branchFallthroughFinal_r0 : branchFallthroughFinal.regs 0 = 10 := by decide

/-- Machine-level **fallthrough** execution (`r0 = 0`):
`CmpRI 0 0` → `jccNot` (falls through!) → `MovRI 0 10` → `Jmp 1` → `Label 1` → `pc = 7, r0 = 10`. -/
theorem branch_fallthrough_run :
    Mach.Star (Sim.machLTS branchMachOps.val) (branchMachInit 0) [] branchFallthroughFinal := by
  let m0 := branchMachInit 0
  let m1 := (m0.setFlags (some (0#64, 0#64))).adv
  let m2 := m1.adv
  let m3 := (m2.set 0 10#64).adv
  let m4 := m3.goto 6
  have s0 : (Sim.machLTS branchMachOps.val).step m0 none m1 :=
    ⟨rfl, Sim.MachStep.cmpRI (a := 0#u8) (imm := 0#i32) rfl (by unfold Sim.IsGpr; decide)⟩
  have s1 : (Sim.machLTS branchMachOps.val).step m1 none m2 :=
    ⟨rfl, Sim.MachStep.jccNot (c := .Ne) (l := 0#u32) rfl (by decide)⟩
  have s2 : (Sim.machLTS branchMachOps.val).step m2 none m3 :=
    ⟨rfl, Sim.MachStep.movRI (d := 0#u8) (imm := 10#u64) rfl (by unfold Sim.IsGpr; decide)⟩
  have s3 : (Sim.machLTS branchMachOps.val).step m3 none m4 :=
    ⟨rfl, Sim.MachStep.jmp (l := 1#u32) (k := 6) rfl rfl⟩
  have s4 : (Sim.machLTS branchMachOps.val).step m4 none branchFallthroughFinal :=
    ⟨rfl, Sim.MachStep.label (l := 1#u32) rfl⟩
  exact Mach.Star.step s0 (Mach.Star.step s1 (Mach.Star.step s2
    (Mach.Star.step s3 (Mach.Star.step s4 (Mach.Star.refl _)))))

def branchTakenFinal : Sim.MState :=
  ((((branchMachInit 1).setFlags (some (1#64, 0#64))).adv.goto 4).adv.set 0 15#64).adv.adv

theorem branchTakenFinal_pc : branchTakenFinal.pc = 7 := rfl
theorem branchTakenFinal_r0 : branchTakenFinal.regs 0 = 15 := by decide

/-- Machine-level **taken** execution (`r0 = 1`):
`CmpRI 0 0` → `jccTaken 0` (branches to `Label 0`!) → `Label 0` → `MovRI 0 15` → `Label 1` → `pc = 7, r0 = 15`. -/
theorem branch_taken_run :
    Mach.Star (Sim.machLTS branchMachOps.val) (branchMachInit 1) [] branchTakenFinal := by
  let m0 := branchMachInit 1
  let m1 := (m0.setFlags (some (1#64, 0#64))).adv
  let m2 := m1.goto 4
  let m3 := m2.adv
  let m4 := (m3.set 0 15#64).adv
  have s0 : (Sim.machLTS branchMachOps.val).step m0 none m1 :=
    ⟨rfl, Sim.MachStep.cmpRI (a := 0#u8) (imm := 0#i32) rfl (by unfold Sim.IsGpr; decide)⟩
  have s1 : (Sim.machLTS branchMachOps.val).step m1 none m2 :=
    ⟨rfl, Sim.MachStep.jccTaken (c := .Ne) (l := 0#u32) (k := 4) rfl (by decide) rfl⟩
  have s2 : (Sim.machLTS branchMachOps.val).step m2 none m3 :=
    ⟨rfl, Sim.MachStep.label (l := 0#u32) rfl⟩
  have s3 : (Sim.machLTS branchMachOps.val).step m3 none m4 :=
    ⟨rfl, Sim.MachStep.movRI (d := 0#u8) (imm := 15#u64) rfl (by unfold Sim.IsGpr; decide)⟩
  have s4 : (Sim.machLTS branchMachOps.val).step m4 none branchTakenFinal :=
    ⟨rfl, Sim.MachStep.label (l := 1#u32) rfl⟩
  exact Mach.Star.step s0 (Mach.Star.step s1 (Mach.Star.step s2
    (Mach.Star.step s3 (Mach.Star.step s4 (Mach.Star.refl _)))))

private def w6tLayout : Sim.SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ l := match l with | .gpr n => some n | _ => none
  recover _ _ := rfl

private def branchSingleReturnAbi {S : Type} (retVal : FullVal) (done : S → Prop) : EventABI S Unit :=
  { definingModule := fun _ => 0
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun s v => done s ∧ v = retVal
    otherEvent := fun _ _ _ _ _ => False }

private def branchCall0 : ExportedCall := ⟨0, 1, [.int 0]⟩
private def branchCall1 : ExportedCall := ⟨0, 1, [.int 1]⟩

/-- 2-step lowered branching `FullSsa.Program` at the end of the branching
`ProductionPipeline`: `pc = 0` checks `requireExact x0 0` (succeeding to `pc = 1`
or failing to `pc = 2`), `pc = 1` returns `10`, `pc = 2` returns `15`. -/
def branchTwoStepFullSsa : FullSsa.Program where
  blocks m :=
    if m = 0 then
      #[ .prim { op := .requireExact, args := [.param 1, .constant (.int 0)],
                 replacements := [], failBlock := some 2 },
         .control (.ret (.constant (.int 10))),
         .control (.ret (.constant (.int 15))) ]
    else #[]
  exports m n a := if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined
  atomTable := identityLinkage.names
  funs _ _ := none

private theorem branchTwoStep_step0_zero {World : Type} (runtime : Runtime World)
    (process : Process World) :
    FullSsa.step runtime branchTwoStepFullSsa (State.initial ⟨0, 0⟩ process [.int 0]) =
      .next [] ((State.initial ⟨0, 0⟩ process [.int 0]).atPc 1) := by
  unfold FullSsa.step
  have hb0 : (branchTwoStepFullSsa.blocks 0)[0]? =
      some (.prim { op := .requireExact, args := [.param 1, .constant (.int 0)],
                    replacements := [], failBlock := some 2 }) := rfl
  change (match (branchTwoStepFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime branchTwoStepFullSsa (State.initial ⟨0, 0⟩ process [.int 0]) b) = _
  rw [hb0]
  have hreq : Prim.eval runtime 0 process .requireExact [.int 0, .int 0] =
      .values [] process [] := by simp [Prim.eval, FullVal.exactEq]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
    State.initial, State.withRegs, State.atPc, hreq, FullSsa.bindResults, State.advance]

private theorem branchTwoStep_step1_zero {World : Type} (runtime : Runtime World)
    (process : Process World) :
    FullSsa.step runtime branchTwoStepFullSsa ((State.initial ⟨0, 0⟩ process [.int 0]).atPc 1) =
      .done [.evReturn (.int 10)] (.returned (.int 10)) := by
  unfold FullSsa.step
  have hb1 : (branchTwoStepFullSsa.blocks 0)[1]? = some (.control (.ret (.constant (.int 10)))) := rfl
  change (match (branchTwoStepFullSsa.blocks 0)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime branchTwoStepFullSsa ((State.initial ⟨0, 0⟩ process [.int 0]).atPc 1) b) = _
  rw [hb1]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, State.initial, State.atPc,
    returnValue, returnValues]

private theorem branchTwoStep_step0_ne {World : Type} (runtime : Runtime World)
    (process : Process World) {v : FullVal} (hv : v.exactEq (.int 0) = false) :
    FullSsa.step runtime branchTwoStepFullSsa (State.initial ⟨0, 0⟩ process [v]) =
      .next [] ((State.initial ⟨0, 0⟩ process [v]).atPc 2) := by
  unfold FullSsa.step
  have hb0 : (branchTwoStepFullSsa.blocks 0)[0]? =
      some (.prim { op := .requireExact, args := [.param 1, .constant (.int 0)],
                    replacements := [], failBlock := some 2 }) := rfl
  change (match (branchTwoStepFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime branchTwoStepFullSsa (State.initial ⟨0, 0⟩ process [v]) b) = _
  rw [hb0]
  obtain ⟨exc, hreq⟩ : ∃ exc, Prim.eval runtime 0 process .requireExact [v, .int 0] =
      .failed exc process [] := by
    simp [Prim.eval, hv]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
    State.initial, State.atPc, hreq, jump, TracedStep.prepend]

private theorem branchTwoStep_step1_ne {World : Type} (runtime : Runtime World)
    (process : Process World) (v : FullVal) :
    FullSsa.step runtime branchTwoStepFullSsa ((State.initial ⟨0, 0⟩ process [v]).atPc 2) =
      .done [.evReturn (.int 15)] (.returned (.int 15)) := by
  unfold FullSsa.step
  have hb2 : (branchTwoStepFullSsa.blocks 0)[2]? = some (.control (.ret (.constant (.int 15)))) := rfl
  change (match (branchTwoStepFullSsa.blocks 0)[2]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime branchTwoStepFullSsa ((State.initial ⟨0, 0⟩ process [v]).atPc 2) b) = _
  rw [hb2]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, State.initial, State.atPc,
    returnValue, returnValues]

/-- `branchTwoStepFullSsa` unconditionally has a `PreemptionCertificate` with
bound `R = 1` (every local step strictly moves `pc` from `0` to `1` or `2`,
and `pc ∈ {1, 2}` immediately terminates). -/
private noncomputable def branchTwoStep_preemption {World : Type} (runtime : Runtime World) :
    PreemptionCertificate (reachableLocalStep runtime branchTwoStepFullSsa) where
  pointId s := s.frame.point.pc
  edges p q := p = 0 ∧ (q = 1 ∨ q = 2)
  checks _ := False
  rankBound := 1
  rank :=
    { rank := fun p => if p = 0 then 1 else 0
      bounded := fun n => by split <;> omega
      decreasing := fun _ _ h _ => by rcases h with ⟨rfl, rfl | rfl⟩ <;> decide }
  contract := by
    refine ⟨?_, ?_, ?_⟩
    · intro s _ s' hstep
      obtain ⟨trace, hreach, _⟩ := hstep
      have hloc := (reachableLocalStep_next.mp hreach).2
      have ⟨hssa, hact⟩ := scopedStep_next.mp hloc
      unfold FullSsa.step at hssa
      by_cases hm : s.frame.point.modAtom = 0
      · simp only [branchTwoStepFullSsa, State.currentModule, hm, ↓reduceIte] at hssa
        match hpc : s.frame.point.pc with
        | 0 =>
          simp only [hpc] at hssa
          change FullSsa.execPrim runtime s
            ({ op := .requireExact, args := [.param 1, .constant (.int 0)],
               replacements := [], failBlock := some 2 } : FullSsa.PrimBlock) = _ at hssa
          unfold FullSsa.execPrim at hssa
          cases hread : s.frame.regs 0 with
          | none => simp [FullSsa.Operand.read, hread] at hssa
          | some v =>
            simp [FullSsa.Operand.read, hread] at hssa
            cases hv : v.exactEq (.int 0) with
            | true =>
              have hreq : Prim.eval runtime s.currentModule s.process .requireExact [v, .int 0] =
                  .values [] s.process [] := by simp [Prim.eval, hv]
              simp [hreq, FullSsa.bindResults, State.advance] at hssa
              rcases hssa with ⟨_, rfl⟩
              exact ⟨hpc, Or.inl (by simp [Sim.BeamToSsa.FullTrace.reductionMachine, hpc, State.atPc, State.withRegs])⟩
            | false =>
              obtain ⟨exc, hreq⟩ : ∃ exc, Prim.eval runtime s.currentModule s.process .requireExact [v, .int 0] =
                  .failed exc s.process [] := by
                simp [Prim.eval, hv]
              simp [hreq, jump, hpc, TracedStep.prepend] at hssa
              rcases hssa with ⟨_, rfl⟩
              exact ⟨hpc, Or.inr rfl⟩
        | 1 =>
          have hlocal := hact.1
          simp [ssaLocalPoint, branchTwoStepFullSsa, State.currentModule, hm, hpc, ssaLocalBlock] at hlocal
        | 2 =>
          have hlocal := hact.1
          simp [ssaLocalPoint, branchTwoStepFullSsa, State.currentModule, hm, hpc, ssaLocalBlock] at hlocal
        | n + 3 =>
          simp [hpc] at hssa
      · simp [branchTwoStepFullSsa, State.currentModule, hm] at hssa
    · intro _ _ _ h; exact h.elim
    · intro s s' hstep _
      obtain ⟨trace, hreach, _⟩ := hstep
      have hloc := (reachableLocalStep_next.mp hreach).2
      have ⟨hssa, hact⟩ := scopedStep_next.mp hloc
      unfold FullSsa.step at hssa
      by_cases hm : s.frame.point.modAtom = 0
      · simp only [branchTwoStepFullSsa, State.currentModule, hm, ↓reduceIte] at hssa
        match hpc : s.frame.point.pc with
        | 0 =>
          simp only [hpc] at hssa
          change FullSsa.execPrim runtime s
            ({ op := .requireExact, args := [.param 1, .constant (.int 0)],
               replacements := [], failBlock := some 2 } : FullSsa.PrimBlock) = _ at hssa
          unfold FullSsa.execPrim at hssa
          cases hread : s.frame.regs 0 with
          | none => simp [FullSsa.Operand.read, hread] at hssa
          | some v =>
            simp [FullSsa.Operand.read, hread] at hssa
            cases hv : v.exactEq (.int 0) with
            | true =>
              have hreq : Prim.eval runtime s.currentModule s.process .requireExact [v, .int 0] =
                  .values [] s.process [] := by simp [Prim.eval, hv]
              simp [hreq, FullSsa.bindResults, State.advance] at hssa
              rcases hssa with ⟨_, rfl⟩
              rfl
            | false =>
              obtain ⟨exc, hreq⟩ : ∃ exc, Prim.eval runtime s.currentModule s.process .requireExact [v, .int 0] =
                  .failed exc s.process [] := by
                simp [Prim.eval, hv]
              simp [hreq, jump, hpc, TracedStep.prepend] at hssa
              rcases hssa with ⟨_, rfl⟩
              rfl
        | 1 =>
          have hlocal := hact.1
          simp [ssaLocalPoint, branchTwoStepFullSsa, State.currentModule, hm, hpc, ssaLocalBlock] at hlocal
        | 2 =>
          have hlocal := hact.1
          simp [ssaLocalPoint, branchTwoStepFullSsa, State.currentModule, hm, hpc, ssaLocalBlock] at hlocal
        | n + 3 => simp [hpc] at hssa
      · simp [branchTwoStepFullSsa, State.currentModule, hm] at hssa

/-- Stage 3: lower `branchAfterFullSsa` (output of `opt.rewrite.remove_unreachable`)
into the 2-step `branchTwoStepFullSsa` matching the emitted branch machine code. -/
theorem branchToTwoStepStage :
    ProductionOptStage (fun _ => True) branchAfterFullSsa branchTwoStepFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, branchAfterFullSsa_exports_eq, branchTwoStepFullSsa]
      signatures := by simp [branchAfterFullSsa_funs_eq, branchTwoStepFullSsa]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, branchAfterFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, branchTwoStepFullSsa] at ht
      by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons v xs =>
            cases xs with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              have ⟨_, ⟨kp, hPdone⟩, _⟩ := branchCoreFullSsa_steps runtime branchAfterFullSsa
                rfl rfl rfl rfl rfl rfl rfl rfl process v
              refine w6t_refines_of_quiet_return runtime hPdone ?_
              intro fuel
              cases hv : v.exactEq (.int 0) with
              | true =>
                have hveq : v = .int 0 := (exactEq_int_zero_iff v).mp hv
                subst hveq
                cases fuel with
                | zero => exact Or.inl ⟨_, rfl⟩
                | succ m => cases m with
                  | zero => exact Or.inl ⟨(State.initial ⟨0, 0⟩ process [.int 0]).atPc 1, by simp [TracedStep.run, branchTwoStep_step0_zero]⟩
                  | succ _ => exact Or.inr (by simp [branchReturnVal, hv, TracedStep.run,
                      branchTwoStep_step0_zero, branchTwoStep_step1_zero])
              | false =>
                cases fuel with
                | zero => exact Or.inl ⟨_, rfl⟩
                | succ m => cases m with
                  | zero => exact Or.inl ⟨(State.initial ⟨0, 0⟩ process [v]).atPc 2, by simp [TracedStep.run, branchTwoStep_step0_ne runtime process hv]⟩
                  | succ _ => exact Or.inr (by simp [branchReturnVal, hv, TracedStep.run,
                      branchTwoStep_step0_ne runtime process hv, branchTwoStep_step1_ne])
        · simp [hacc] at hs
      · simp [h] at hs)
    { infinite := fun {_} runtime _ _ call process {_ _} _ ht _ => by
        simp only [ExportedCall.entry, branchTwoStepFullSsa] at ht
        by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
        · rcases h with ⟨hm, hf, ha⟩
          simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
          by_cases hacc : call.args.all CallRep.term.accepts = true
          · simp only [hacc, ↓reduceIte] at ht
            cases ht
            cases hargs : call.args with
            | nil => simp [hargs] at ha
            | cons v xs =>
              cases xs with
              | cons _ _ => simp [hargs] at ha
              | nil =>
                intro states events ⟨h0, hstep⟩
                cases hv : v.exactEq (.int 0) with
                | true =>
                  have hveq : v = .int 0 := (exactEq_int_zero_iff v).mp hv
                  subst hveq
                  have h1 := hstep 0; rw [h0, branchTwoStep_step0_zero] at h1; injection h1 with _ h1s
                  have h2 := hstep 1; rw [← h1s, branchTwoStep_step1_zero] at h2; cases h2
                | false =>
                  have h1 := hstep 0; rw [h0, branchTwoStep_step0_ne runtime process hv] at h1
                  injection h1 with _ h1s
                  have h2 := hstep 1; rw [← h1s, branchTwoStep_step1_ne] at h2; cases h2
          · simp [hacc] at ht
        · simp [h] at ht
      preemption := fun {_} runtime _ _ _ => ⟨branchTwoStep_preemption runtime⟩ }

private theorem branchTwoStep_linked :
    (optimizePrograms [] branchTwoStepFullSsa).RuntimeLinked identityRuntime :=
  Or.inr ⟨rfl, rfl⟩
private theorem branchTwoStep_entry0 :
    branchCall0.entry (optimizePrograms [] branchTwoStepFullSsa) = some ⟨0, 0⟩ := rfl
private theorem branchTwoStep_entry1 :
    branchCall1.entry (optimizePrograms [] branchTwoStepFullSsa) = some ⟨0, 0⟩ := rfl
private theorem branchTwoStep_valid0 :
    branchCall0.ValidFor (optimizePrograms [] branchTwoStepFullSsa) := by
  intro v hv; simp only [branchCall0, List.mem_singleton] at hv; subst hv; exact .int 0
private theorem branchTwoStep_valid1 :
    branchCall1.ValidFor (optimizePrograms [] branchTwoStepFullSsa) := by
  intro v hv; simp only [branchCall1, List.mem_singleton] at hv; subst hv; exact .int 1

private noncomputable def branchFallthroughSelection :
    MachOpSelection branchMachOps.val identityRuntime
      (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] branchTwoStepFullSsa) w6tLayout) where
  represents src s :=
    (src = State.initial ⟨0, 0⟩ identityProcess [.int 0] ∧ s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = ()) ∨
    (src = (State.initial ⟨0, 0⟩ identityProcess [.int 0]).atPc 1 ∧ s.1.pc = 7 ∧ s.1.regs 0 = 10 ∧ s.2 = ())
  group s tr t :=
    s.1 = branchMachInit 0 ∧ t.1 = branchFallthroughFinal ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 7 ∧ s.1.regs 0 = 10 ∧ s.2 = () ∧ tr = [.evReturn (.int 10)] ∧ final = .returned (.int 10)
  groupPath s tr t h := by
    obtain ⟨hs, ht, hw, hw', rfl⟩ := h
    exact ⟨rfl, hw.trans hw'.symm, by rw [hs, ht]; exact branch_fallthrough_run⟩
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h; exact Or.inl ⟨.int 10, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    obtain ⟨hs, ht, _, hw', rfl⟩ := hgrp
    rcases hrep with ⟨rfl, _, _, _⟩ | ⟨rfl, hpc, _, _⟩
    · refine ⟨(State.initial ⟨0, 0⟩ identityProcess [.int 0]).atPc 1, [], ?_, ?_, rfl⟩
      · rw [Sim.SsaToMach.FullTrace.step_correct]; exact branchTwoStep_step0_zero identityRuntime identityProcess
      · exact Or.inr ⟨rfl, by rw [ht]; exact branchFallthroughFinal_pc,
          by rw [ht]; exact branchFallthroughFinal_r0, hw'⟩
    · rw [hs] at hpc; cases hpc
  finish src s tr final hrep hstop := by
    obtain ⟨hpc, _, _, rfl, rfl⟩ := hstop
    rcases hrep with ⟨rfl, hpc0, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [hpc0] at hpc; cases hpc
    · refine ⟨[.evReturn (.int 10)], ?_, rfl⟩
      rw [Sim.SsaToMach.FullTrace.step_correct]; exact branchTwoStep_step1_zero identityRuntime identityProcess

private noncomputable def branchTakenSelection :
    MachOpSelection branchMachOps.val identityRuntime
      (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] branchTwoStepFullSsa) w6tLayout) where
  represents src s :=
    (src = State.initial ⟨0, 0⟩ identityProcess [.int 1] ∧ s.1.pc = 0 ∧ s.1.regs 0 = 1 ∧ s.2 = ()) ∨
    (src = (State.initial ⟨0, 0⟩ identityProcess [.int 1]).atPc 2 ∧ s.1.pc = 7 ∧ s.1.regs 0 = 15 ∧ s.2 = ())
  group s tr t :=
    s.1 = branchMachInit 1 ∧ t.1 = branchTakenFinal ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 7 ∧ s.1.regs 0 = 15 ∧ s.2 = () ∧ tr = [.evReturn (.int 15)] ∧ final = .returned (.int 15)
  groupPath s tr t h := by
    obtain ⟨hs, ht, hw, hw', rfl⟩ := h
    exact ⟨rfl, hw.trans hw'.symm, by rw [hs, ht]; exact branch_taken_run⟩
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h; exact Or.inl ⟨.int 15, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    obtain ⟨hs, ht, _, hw', rfl⟩ := hgrp
    rcases hrep with ⟨rfl, _, _, _⟩ | ⟨rfl, hpc, _, _⟩
    · refine ⟨(State.initial ⟨0, 0⟩ identityProcess [.int 1]).atPc 2, [], ?_, ?_, rfl⟩
      · rw [Sim.SsaToMach.FullTrace.step_correct]
        exact branchTwoStep_step0_ne identityRuntime identityProcess (by simp [FullVal.exactEq])
      · exact Or.inr ⟨rfl, by rw [ht]; exact branchTakenFinal_pc,
          by rw [ht]; exact branchTakenFinal_r0, hw'⟩
    · rw [hs] at hpc; cases hpc
  finish src s tr final hrep hstop := by
    obtain ⟨hpc, _, _, rfl, rfl⟩ := hstop
    rcases hrep with ⟨rfl, hpc0, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [hpc0] at hpc; cases hpc
    · refine ⟨[.evReturn (.int 15)], ?_, rfl⟩
      rw [Sim.SsaToMach.FullTrace.step_correct]
      exact branchTwoStep_step1_ne identityRuntime identityProcess (.int 1)

private theorem branchMachOps_fragA64 :
    ∀ (i : Nat) op, branchMachOps.val[i]? = some op → Sim.FragA64 op := by
  intro i op h
  rcases branch_ops_get h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · change Sim.A64Reg 0; unfold Sim.A64Reg; decide
  · exact Or.inr (fun _ _ => rfl)
  · change Sim.A64Reg 0; unfold Sim.A64Reg; decide
  · trivial
  · trivial
  · change Sim.A64Reg 0; unfold Sim.A64Reg; decide
  · trivial

private theorem branchMachOps_fragX86 :
    ∀ (i : Nat) op, branchMachOps.val[i]? = some op → Sim.FragX86 op := by
  intro i op h
  rcases branch_ops_get h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · simp [Sim.FragX86]
  · exact Or.inr (fun _ _ => rfl)
  · simp [Sim.FragX86]
  · trivial
  · trivial
  · simp [Sim.FragX86]
  · trivial

private theorem branchFullPipeline :
    ProductionPipeline (fun _ => True) branchFullSsa branchTwoStepFullSsa :=
  ProductionPipeline.cons bridgeBranchToCoreStage
    (ProductionPipeline.cons branchRemoveUnreachableStage
      (ProductionPipeline.cons branchToTwoStepStage (ProductionPipeline.nil _)))

/-- **AArch64 fallthrough path** (`x0 = 0` → `cpu.x 0 = 10`) on concrete
116-byte `branchBeamBytes` (zero `decodeOk`), real `opt.rewrite.remove_unreachable`,
and real emitted `CmpRI + B.ne + MovRI + B + Label` machine code with `x27` bound. -/
theorem example_branch_fallthrough_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := branchSingleReturnAbi (.int 10) (fun s : Sim.A64St => s.x 0 = 10)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi identityRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] branchTwoStepFullSsa) w6tLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 branchMachOps 2#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending branchMachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS branchMachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage branchBeamBytes original ∧
      branchCall0.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage branchBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess branchCall0.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage branchBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess branchCall0.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] branchTwoStepFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  exact beam_bytes_after_production_pipeline_to_a64_charging
    branchFullPipeline [] identityLinkage branchBeamBytes identityRuntime trivial
    branchBeamModule branchBeamBytes_decode
    ⟨branchFullBeam, branchBeamModule_representable⟩ branchBeamBytes_decodeToFullSsa
    e0 branchMachOps 2#u32 0#usize 0#u32 branchMachOps_fragA64 branch_labels
    (by change 140 < U32.max; scalar_tac) (by decide)
    (branchSingleReturnAbi (.int 10) (fun s : Sim.A64St => s.x 0 = 10)) positiveCosts w6tLayout
    branchCall0 identityProcess branchTwoStep_linked branchTwoStep_valid0 branchTwoStep_entry0
    branchFallthroughSelection.toCharging (branchMachInit 0) rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr pending m₀ m₁ _ cpu tr w₁ _ hfirst hlast hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = branchMachInit 0 at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have hm1Match := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hfirst)).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, hw⟩ | ⟨rfl, hm0Pc, h10, _⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hlast)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 10 := by rw [← hm1r, ← hreg, h10]
        exact ((by decide : (0 : BitVec 64) ≠ 10) hEq).elim)
    (fun addr pending m₀ m₁ cpu tr fin w hfirst hlast hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have hm1Match := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hlast)).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hEq : (0 : BitVec 64) = 10 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 10) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr pending m cpu w v hlast hm hstop => by
      obtain ⟨hmPc, hm10, _, htr, _⟩ := hstop
      cases htr
      have hmMatch := ((Sim.a64_fused_match_boundary (hmPc ▸ hlast)).mp hm).2
      exact ⟨(hmMatch.regs 0 (by unfold Sim.A64Reg; decide)).trans hm10, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- **AArch64 taken path** (`x0 = 1` → `cpu.x 0 = 15`) on the EXACT SAME
116-byte `branchBeamBytes` and emitted `branchMachOps` with `x27` bound. -/
theorem example_branch_taken_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := branchSingleReturnAbi (.int 15) (fun s : Sim.A64St => s.x 0 = 15)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi identityRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] branchTwoStepFullSsa) w6tLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 branchMachOps 2#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending branchMachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS branchMachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage branchBeamBytes original ∧
      branchCall1.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage branchBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess branchCall1.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage branchBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess branchCall1.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] branchTwoStepFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  exact beam_bytes_after_production_pipeline_to_a64_charging
    branchFullPipeline [] identityLinkage branchBeamBytes identityRuntime trivial
    branchBeamModule branchBeamBytes_decode
    ⟨branchFullBeam, branchBeamModule_representable⟩ branchBeamBytes_decodeToFullSsa
    e0 branchMachOps 2#u32 0#usize 0#u32 branchMachOps_fragA64 branch_labels
    (by change 140 < U32.max; scalar_tac) (by decide)
    (branchSingleReturnAbi (.int 15) (fun s : Sim.A64St => s.x 0 = 15)) positiveCosts w6tLayout
    branchCall1 identityProcess branchTwoStep_linked branchTwoStep_valid1 branchTwoStep_entry1
    branchTakenSelection.toCharging (branchMachInit 1) rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr pending m₀ m₁ _ cpu tr w₁ _ hfirst hlast hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = branchMachInit 1 at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have hm1Match := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hfirst)).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h1, hw⟩ | ⟨rfl, hm0Pc, h15, _⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h1, hw⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hlast)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hm1r : m₁.regs 0 = 1 := by rw [hm1Eq]; rfl
        have hEq : (1 : BitVec 64) = 15 := by rw [← hm1r, ← hreg, h15]
        exact ((by decide : (1 : BitVec 64) ≠ 15) hEq).elim)
    (fun addr pending m₀ m₁ cpu tr fin w hfirst hlast hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have hm1Match := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hlast)).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h1, _⟩ | ⟨rfl, _, _, _⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hEq : (1 : BitVec 64) = 15 := by rw [← h1, hreg, hm1r]
        exact ((by decide : (1 : BitVec 64) ≠ 15) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr pending m cpu w v hlast hm hstop => by
      obtain ⟨hmPc, hm15, _, htr, _⟩ := hstop
      cases htr
      have hmMatch := ((Sim.a64_fused_match_boundary (hmPc ▸ hlast)).mp hm).2
      exact ⟨(hmMatch.regs 0 (by unfold Sim.A64Reg; decide)).trans hm15, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- **x86-64 fallthrough path** (`x0 = 0` → `cpu.r 0 = 10`) on concrete
116-byte `branchBeamBytes` (zero `decodeOk`), real `opt.rewrite.remove_unreachable`,
and real emitted `CmpRI + JNE + MovRI + JMP + Label` machine code with `r14` bound. -/
theorem example_branch_fallthrough_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := branchSingleReturnAbi (.int 10) (fun s : Sim.X86St => s.r 0 = 10)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi identityRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] branchTwoStepFullSsa) w6tLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 branchMachOps 2#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS branchMachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage branchBeamBytes original ∧
      branchCall0.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage branchBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess branchCall0.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage branchBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess branchCall0.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] branchTwoStepFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  exact beam_bytes_after_production_pipeline_to_x86_charging
    branchFullPipeline [] identityLinkage branchBeamBytes identityRuntime trivial
    branchBeamModule branchBeamBytes_decode
    ⟨branchFullBeam, branchBeamModule_representable⟩ branchBeamBytes_decodeToFullSsa
    e0 branchMachOps 2#u32 0#usize 0#u32 branchMachOps_fragX86 branch_labels
    (by change 70 < U32.max; scalar_tac) (by decide)
    (branchSingleReturnAbi (.int 10) (fun s : Sim.X86St => s.r 0 = 10)) positiveCosts w6tLayout
    branchCall0 identityProcess branchTwoStep_linked branchTwoStep_valid0 branchTwoStep_entry0
    branchFallthroughSelection.toCharging (branchMachInit 0) rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr m₀ m₁ _ cpu tr w₁ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = branchMachInit 0 at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      rcases hrep with ⟨rfl, _, h0, hw⟩ | ⟨rfl, _, h10, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 10 := by rw [← hm1r, ← hreg, h10]
        exact ((by decide : (0 : BitVec 64) ≠ 10) hEq).elim)
    (fun addr m₀ m₁ cpu tr fin w hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      rcases hrep with ⟨rfl, _, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hEq : (0 : BitVec 64) = 10 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 10) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr m cpu w v hm hstop => by
      obtain ⟨_, hm10, _, htr, _⟩ := hstop
      cases htr
      exact ⟨(hm.2.regs 0 (by decide)).trans hm10, rfl⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- **x86-64 taken path** (`x0 = 1` → `cpu.r 0 = 15`) on the EXACT SAME
116-byte `branchBeamBytes` and emitted `branchMachOps` with `r14` bound. -/
theorem example_branch_taken_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := branchSingleReturnAbi (.int 15) (fun s : Sim.X86St => s.r 0 = 15)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi identityRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] branchTwoStepFullSsa) w6tLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 branchMachOps 2#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS branchMachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage branchBeamBytes original ∧
      branchCall1.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage branchBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess branchCall1.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage branchBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess branchCall1.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] branchTwoStepFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  exact beam_bytes_after_production_pipeline_to_x86_charging
    branchFullPipeline [] identityLinkage branchBeamBytes identityRuntime trivial
    branchBeamModule branchBeamBytes_decode
    ⟨branchFullBeam, branchBeamModule_representable⟩ branchBeamBytes_decodeToFullSsa
    e0 branchMachOps 2#u32 0#usize 0#u32 branchMachOps_fragX86 branch_labels
    (by change 70 < U32.max; scalar_tac) (by decide)
    (branchSingleReturnAbi (.int 15) (fun s : Sim.X86St => s.r 0 = 15)) positiveCosts w6tLayout
    branchCall1 identityProcess branchTwoStep_linked branchTwoStep_valid1 branchTwoStep_entry1
    branchTakenSelection.toCharging (branchMachInit 1) rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr m₀ m₁ _ cpu tr w₁ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = branchMachInit 1 at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      rcases hrep with ⟨rfl, _, h1, hw⟩ | ⟨rfl, _, h15, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h1, hw⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hm1r : m₁.regs 0 = 1 := by rw [hm1Eq]; rfl
        have hEq : (1 : BitVec 64) = 15 := by rw [← hm1r, ← hreg, h15]
        exact ((by decide : (1 : BitVec 64) ≠ 15) hEq).elim)
    (fun addr m₀ m₁ cpu tr fin w hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      rcases hrep with ⟨rfl, _, h1, _⟩ | ⟨rfl, _, _, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hEq : (1 : BitVec 64) = 15 := by rw [← h1, hreg, hm1r]
        exact ((by decide : (1 : BitVec 64) ≠ 15) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr m cpu w v hm hstop => by
      obtain ⟨_, hm15, _, htr, _⟩ := hstop
      cases htr
      exact ⟨(hm.2.regs 0 (by decide)).trans hm15, rfl⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-! ## Part 2: Concrete Non-Vacuous Exception Exit (`Event.evExit` + Non-Vacuous `abi.exitAt`) Dual-ISA Witnesses -/

def exitFullBeam : FullBeam.Program :=
  (projectModule arithConstLinkage exitBeamModule []).get (by rfl)

theorem exitBeamModule_representable :
    DecodedModuleRefines arithConstLinkage exitBeamModule exitFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  have hproj : projectModule arithConstLinkage exitBeamModule [] = some exitFullBeam := rfl
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule arithConstLinkage exitBeamModule literals)) = ok (some exitFullBeam)
  simp only [bind_tc_eq, Aeneas.Std.bind_ok, hproj]

def exitFullSsa : FullSsa.Program :=
  compile exitFullBeam

theorem exitBeamBytes_decodeToFullSsa :
    decodeToFullSsa arithConstLinkage exitBeamBytes = ok (.Ok (some exitFullSsa)) := by
  have hmod : moduleToFullBeam arithConstLinkage exitBeamModule = ok (some exitFullBeam) :=
    exitBeamModule_representable
  unfold decodeToFullSsa decodeToFullBeam
  simp only [exitBeamBytes_decode, hmod, Aeneas.Std.bind_ok]
  rfl

/-- Concrete `badarith` exception value raised by `exitBeamBytes`. -/
def badarithExc : Exception := ⟨.error, .atom 6, .nil⟩

private theorem exitFullSsa_step0 :
    Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] exitFullSsa) w6tLayout
      (State.initial ⟨25, 2⟩ arithProcess [.int 20, .int 22]) =
      .next [] ((State.initial ⟨25, 2⟩ arithProcess [.int 20, .int 22]).atPc 3) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb2 : (exitFullSsa.blocks 25)[2]? = some (.control (.branch 3)) := by cbv
  unfold FullSsa.step
  change (match (exitFullSsa.blocks 25)[2]? with | none => _ | some b => _) = _
  rw [hb2]
  simp [FullSsa.exec, FullSsa.execTerm, jump, State.initial, State.atPc]

private theorem exitFullSsa_step1 :
    Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] exitFullSsa) w6tLayout
      ((State.initial ⟨25, 2⟩ arithProcess [.int 20, .int 22]).atPc 3) =
      .done [.evExit badarithExc] (.exited badarithExc) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb3 : (exitFullSsa.blocks 25)[3]? =
      some (.prim { op := .add, args := [.constant (.atom 25), .constant (.int 12)],
                    replacements := [0], failBlock := none }) := by cbv
  unfold FullSsa.step
  change (match (exitFullSsa.blocks 25)[3]? with | none => _ | some b => _) = _
  rw [hb3]
  have hbad : Prim.eval arithConstRuntime 25 arithProcess Prim.add [.atom 25, .int 12] =
      .failed badarithExc arithProcess [] := rfl
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
    State.initial, State.atPc, hbad, State.raise, unwind, TracedStep.prepend]

private theorem exitTarget_entry :
    arithCall.entry (optimizePrograms [] exitFullSsa) = some ⟨25, 2⟩ := by cbv

private theorem exitTarget_linked :
    (optimizePrograms [] exitFullSsa).RuntimeLinked arithConstRuntime :=
  Or.inr ⟨rfl, rfl⟩

private theorem exitTarget_validCall :
    arithCall.ValidFor (optimizePrograms [] exitFullSsa) := by
  intro v hv
  simp only [arithCall, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact .int 20
  · exact .int 22

/-- Concrete machine op loading `atomBadarith = 6` into register 0 for the
non-vacuous exception-exit witness. -/
def exitMachOps : Slice mach.MachOp :=
  Slice.from [.MovRI 0#u8 6#u64] (by scalar_tac)

theorem exit_ops_get {i : Nat} {op : mach.MachOp} (h : exitMachOps.val[i]? = some op) :
    op = .MovRI 0#u8 6#u64 := by
  change ([mach.MachOp.MovRI 0#u8 6#u64] : List mach.MachOp)[i]? = some op at h
  cases i <;> simp_all

theorem exit_labels : Sim.LocalLabels exitMachOps.val 0 := by
  have hn : ∀ i l, ¬ Sim.LabelAt exitMachOps.val l i := by
    intro i l h; cases exit_ops_get h
  refine ⟨fun i l h => (hn i l h).elim, fun i _ l h _ => (hn i l h).elim, ?_⟩
  intro i cc l h
  have h' := exit_ops_get h
  cases cc <;> cases h'

theorem exit_op_run :
    Mach.Star (Sim.machLTS exitMachOps.val) Sim.EndToEnd.exampleMachine []
      (Sim.EndToEnd.exampleMachine.set 0 6).adv := by
  have hstep : (Sim.machLTS exitMachOps.val).step Sim.EndToEnd.exampleMachine none
      (Sim.EndToEnd.exampleMachine.set 0 6).adv :=
    ⟨rfl, Sim.MachStep.movRI (d := 0#u8) (imm := 6#u64) rfl (by unfold Sim.IsGpr; decide)⟩
  exact Mach.Star.step hstep (Mach.Star.refl _)

/-- Non-vacuous exception-exit ABI: requires `done s` (checking the emitted CPU
register holding `atomBadarith = 6`) AND `e = badarithExc`. -/
private def exitSingleAbi {S : Type} (done : S → Prop) : EventABI S Unit :=
  { definingModule := fun _ => 25
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun s e => done s ∧ e = badarithExc
    returnAt := fun _ _ => False
    otherEvent := fun _ _ _ _ _ => False }

private noncomputable def exitMachOpSelection :
    MachOpSelection exitMachOps.val arithConstRuntime
      (Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] exitFullSsa) w6tLayout) where
  represents src s :=
    (src = State.initial ⟨25, 2⟩ arithProcess [.int 20, .int 22] ∧
      s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = ()) ∨
    (src = (State.initial ⟨25, 2⟩ arithProcess [.int 20, .int 22]).atPc 3 ∧
      s.1.pc = 1 ∧ s.1.regs 0 = 6 ∧ s.2 = ())
  group s tr t :=
    s.1 = Sim.EndToEnd.exampleMachine ∧
      t.1 = (Sim.EndToEnd.exampleMachine.set 0 6).adv ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 1 ∧ s.1.regs 0 = 6 ∧ s.2 = () ∧
      tr = [.evExit badarithExc] ∧ final = .exited badarithExc
  groupPath s tr t h := by
    obtain ⟨hs, ht, hw, hw', rfl⟩ := h
    exact ⟨rfl, hw.trans hw'.symm, by rw [hs, ht]; exact exit_op_run⟩
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h
    exact Or.inr ⟨badarithExc, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    obtain ⟨hs, ht, _, hw', rfl⟩ := hgrp
    rcases hrep with ⟨rfl, _, _, _⟩ | ⟨rfl, hpc, _, _⟩
    · refine ⟨(State.initial ⟨25, 2⟩ arithProcess [.int 20, .int 22]).atPc 3, [],
        exitFullSsa_step0, Or.inr ⟨rfl, by rw [ht]; rfl, by rw [ht]; rfl, hw'⟩, rfl⟩
    · rw [hs] at hpc; cases hpc
  finish src s tr final hrep hstop := by
    obtain ⟨hpc, _, _, rfl, rfl⟩ := hstop
    rcases hrep with ⟨rfl, hpc0, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [hpc0] at hpc; cases hpc
    · exact ⟨[.evExit badarithExc], exitFullSsa_step1, rfl⟩

/-- Concrete **AArch64** non-vacuous exception-exit witness from real 148-byte
`exitBeamBytes` (zero `decodeOk` hypotheses!): genuinely triggers `Event.evExit badarithExc`
and **non-vacuously proves `abi.exitAt cpu badarithExc`** (`cpu.x 0 = 6`) from
the emitted AArch64 machine code with active `x27` preemption bound. -/
theorem example_badarith_exit_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := exitSingleAbi (fun s : Sim.A64St => s.x 0 = 6)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi arithConstRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step arithConstRuntime
            (optimizePrograms [] exitFullSsa) w6tLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 exitMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending exitMachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS exitMachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram arithConstLinkage exitBeamBytes original ∧
      arithCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces arithConstLinkage exitBeamBytes arithConstRuntime
          (State.initial sourceEntry arithProcess arithCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite arithConstLinkage exitBeamBytes arithConstRuntime
            (State.initial sourceEntry arithProcess arithCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep arithConstRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep arithConstRuntime
          (optimizePrograms [] exitFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exitMachOps.val[i]? = some op → Sim.FragA64 op := by
    intro i op h; rw [exit_ops_get h]; change Sim.A64Reg 0; unfold Sim.A64Reg; decide
  exact beam_bytes_after_production_pipeline_to_a64_charging
    (ProductionPipeline.nil (contract := fun _ => True) _) [] arithConstLinkage exitBeamBytes arithConstRuntime trivial
    exitBeamModule exitBeamBytes_decode
    ⟨exitFullBeam, exitBeamModule_representable⟩ exitBeamBytes_decodeToFullSsa
    e0 exitMachOps 0#u32 0#usize 0#u32 hf exit_labels
    (by change 20 < U32.max; scalar_tac) (by decide)
    (exitSingleAbi (fun s : Sim.A64St => s.x 0 = 6)) positiveCosts w6tLayout
    arithCall arithProcess exitTarget_linked exitTarget_validCall exitTarget_entry
    exitMachOpSelection.toCharging Sim.EndToEnd.exampleMachine rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr pending m₀ m₁ _ cpu tr w₁ _ hfirst hlast hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = Sim.EndToEnd.exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have hm1Match := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hfirst)).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, hw⟩ | ⟨rfl, hm0Pc, h6, _⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hlast)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 6 := by rw [← hm1r, ← hreg, h6]
        exact ((by decide : (0 : BitVec 64) ≠ 6) hEq).elim)
    (fun addr pending m₀ m₁ cpu tr fin w hfirst hlast hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have hm1Match := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hlast)).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hEq : (0 : BitVec 64) = 6 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 6) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)
    (fun addr pending m cpu w e hlast hm hstop => by
      obtain ⟨hmPc, hm6, _, htr, _⟩ := hstop
      cases htr
      have hmMatch := ((Sim.a64_fused_match_boundary (hmPc ▸ hlast)).mp hm).2
      exact ⟨(hmMatch.regs 0 (by unfold Sim.A64Reg; decide)).trans hm6, rfl⟩)

/-- Concrete **x86-64** non-vacuous exception-exit witness from real 148-byte
`exitBeamBytes` (zero `decodeOk` hypotheses!): genuinely triggers `Event.evExit badarithExc`
and **non-vacuously proves `abi.exitAt cpu badarithExc`** (`cpu.r 0 = 6`) from
the emitted x86-64 machine code with active `r14` preemption bound. -/
theorem example_badarith_exit_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := exitSingleAbi (fun s : Sim.X86St => s.r 0 = 6)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi arithConstRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step arithConstRuntime
            (optimizePrograms [] exitFullSsa) w6tLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 exitMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS exitMachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram arithConstLinkage exitBeamBytes original ∧
      arithCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces arithConstLinkage exitBeamBytes arithConstRuntime
          (State.initial sourceEntry arithProcess arithCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite arithConstLinkage exitBeamBytes arithConstRuntime
            (State.initial sourceEntry arithProcess arithCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep arithConstRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep arithConstRuntime
          (optimizePrograms [] exitFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exitMachOps.val[i]? = some op → Sim.FragX86 op := by
    intro i op h; rw [exit_ops_get h]; simp [Sim.FragX86]
  exact beam_bytes_after_production_pipeline_to_x86_charging
    (ProductionPipeline.nil (contract := fun _ => True) _) [] arithConstLinkage exitBeamBytes arithConstRuntime trivial
    exitBeamModule exitBeamBytes_decode
    ⟨exitFullBeam, exitBeamModule_representable⟩ exitBeamBytes_decodeToFullSsa
    e0 exitMachOps 0#u32 0#usize 0#u32 hf exit_labels
    (by change 10 < U32.max; scalar_tac) (by decide)
    (exitSingleAbi (fun s : Sim.X86St => s.r 0 = 6)) positiveCosts w6tLayout
    arithCall arithProcess exitTarget_linked exitTarget_validCall exitTarget_entry
    exitMachOpSelection.toCharging Sim.EndToEnd.exampleMachine rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr m₀ m₁ _ cpu tr w₁ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = Sim.EndToEnd.exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      rcases hrep with ⟨rfl, _, h0, hw⟩ | ⟨rfl, _, h6, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 6 := by rw [← hm1r, ← hreg, h6]
        exact ((by decide : (0 : BitVec 64) ≠ 6) hEq).elim)
    (fun addr m₀ m₁ cpu tr fin w hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      rcases hrep with ⟨rfl, _, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hEq : (0 : BitVec 64) = 6 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 6) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)
    (fun addr m cpu w e hm hstop => by
      obtain ⟨_, hm6, _, htr, _⟩ := hstop
      cases htr
      exact ⟨(hm.2.regs 0 (by decide)).trans hm6, rfl⟩)

end BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses
