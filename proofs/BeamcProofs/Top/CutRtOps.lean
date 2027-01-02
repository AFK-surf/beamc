import BeamcProofs.Top.CertifiedRtCalls
import BeamcProofs.Top.CutProg
import BeamcProofs.Top.LiftErlangAtom
import BeamcProofs.Top.ThunkReturnLive

/-!
# The runtime entries a finished encoding calls (MAKEFUN-CALL-RUN's guard; LV, x86-64)

The certified encoder refuses an object that relocates against a runtime thunk whose row is not admitted, so every
`CallRt` of the program is `Yield`, `GcAlloc`, `Raise`, `GrowStack`, `BifCmp`, `MakeFun`, `ApplyFun`, `ApplyMfa`, `Prim`, `BifAdd`, `BifSub` or `Send`
(`rt_op_of_layout`). What this gives on a followed run is `RouteB/Checker/StepsOwed.lean`'s `RtOps`: the only runtime entries owed at a `.rtcall` step
are `MakeFun`, `ApplyFun`, `ApplyMfa`, `Prim`, `BifAdd`, `BifSub` and `Send` (`RtOps.rt_owed`; `Yield` and `GcAlloc` are the walk's collection points and `BifCmp`'s call is a `.plain`
step), and the guard's condition holds at every `CallRt` (`RtOps.rtPre_of`; the rows of `BifCmp`, `MakeFun`, `ApplyFun`, `ApplyMfa`, `Prim`, `BifAdd`, `BifSub` and `Send` have one).

This holds of every image the certified build finishes today. A row admitted later changes
`certifiedRtName_fourteen` and so breaks `rt_op_of_layout`: the step at its call is owed then.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.CutRtOps

open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type}

open BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.EncodeVerify.Relocs
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.VerifyLocalX86 (rt_u32_add rt_u32_sub thunk_first_func_id)
open BeamcProofs.Top.CutCtxOf (CutEnv)
open BeamcProofs.Top.LiftErlangAtom (strText_of_bytes)
open BeamcProofs.Top.ThunkReturnLive (strText_toStr nt_of_yieldSym nt_of_applySym yieldSym applySym)

/-! ## The runtime callees' symbols -/

/-- A `str` literal's bytes are its UTF-8 bytes. -/
theorem toStr_val (s : String) (h : s.toByteArray.size ≤ U32.max) :
    (toStr s h).val = beamc_core.utf8Bytes s := by
  unfold toStr beamc_core.utf8Bytes
  rw [Slice.from_val]
  refine List.map_congr_left fun x _ => ?_
  first | rfl | (apply UScalar.eq_of_val_eq; simp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Every native thunk's id names a symbol. -/
theorem symbol_of_nt (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g) :
    ∃ (s : String) (h : s.toByteArray.size ≤ U32.max),
      abi_names.native_thunk.NativeThunk.func_symbol g = ok (some (toStr s h)) := by
  cases nt <;>
    (unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     generalize hx : abi_names.native_thunk.NativeThunk.func_symbol _ = x
     unfold abi_names.native_thunk.NativeThunk.func_symbol at hx
     rw [thunk_first_func_id] at hx
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption] at hx
     subst hx
     exact ⟨_, _, rfl⟩)

/-- A symbol's text, from the id's name. -/
theorem symbol_text {g : Std.U32} {v : Str} {s : String}
    (h : abi_names.native_thunk.NativeThunk.func_symbol g = ok (some v)) (hv : v.val = beamc_core.utf8Bytes s) :
    abi_names.native_thunk.thunk_symbol g = ok (some s) := by
  unfold abi_names.native_thunk.thunk_symbol
  rw [h]
  simp only [bind_ok, alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  rw [strText_of_bytes hv]

/-- The symbols of `Raise`, `GcAlloc`, `CallBifDirect`, `GrowStack`, `BifCmp`, `MakeFun`, `Prim`, `ApplyMfa`, `BifAdd`, `BifSub` and `Send`. -/
def raiseSym : String := "beamrt_raise_thunk"
@[inherit_doc raiseSym] def gcAllocSym : String := "beamrt_gc_alloc_thunk"
@[inherit_doc raiseSym] def bifSym : String := "beamrt_call_bif_direct"
@[inherit_doc raiseSym] def growSym : String := "beamrt_grow_stack_thunk"
@[inherit_doc raiseSym] def bifCmpSym : String := "beamrt_bif_cmp_thunk"
@[inherit_doc raiseSym] def makeFunSym : String := "beamrt_make_fun_thunk"
@[inherit_doc raiseSym] def applyFunSym : String := "beamrt_apply_fun_thunk"
@[inherit_doc raiseSym] def primSym : String := "beamrt_prim_thunk"
@[inherit_doc raiseSym] def applyMfaSym : String := "beamrt_apply_mfa_thunk"
@[inherit_doc raiseSym] def bifAddSym : String := "beamrt_bif_add_thunk"
@[inherit_doc raiseSym] def bifSubSym : String := "beamrt_bif_sub_thunk"
@[inherit_doc raiseSym] def bifMulSym : String := "beamrt_bif_mul_thunk"
@[inherit_doc raiseSym] def bsStartMatchSym : String := "beamrt_bs_start_match_thunk"
@[inherit_doc raiseSym] def bsMatchSym : String := "beamrt_bs_match_thunk"
@[inherit_doc raiseSym] def sendSym : String := "beamrt_send_thunk"

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- The fourteen certified thunks' symbols. -/
theorem fourteen_symbol {nt : abi_names.native_thunk.NativeThunk} {g : Std.U32} {s : String}
    (h0 : nt ∈ [abi_names.native_thunk.NativeThunk.Yield, abi_names.native_thunk.NativeThunk.GcAlloc,
      abi_names.native_thunk.NativeThunk.Raise, abi_names.native_thunk.NativeThunk.CallBifDirect,
      abi_names.native_thunk.NativeThunk.ApplyMfaPacked, abi_names.native_thunk.NativeThunk.GrowStack,
      abi_names.native_thunk.NativeThunk.BifCmp, abi_names.native_thunk.NativeThunk.MakeFun,
      abi_names.native_thunk.NativeThunk.ApplyFun, abi_names.native_thunk.NativeThunk.Prim,
      abi_names.native_thunk.NativeThunk.ApplyMfa, abi_names.native_thunk.NativeThunk.BifAdd,
      abi_names.native_thunk.NativeThunk.BifSub, abi_names.native_thunk.NativeThunk.BifMul,
      abi_names.native_thunk.NativeThunk.BsStartMatch, abi_names.native_thunk.NativeThunk.BsMatch,
      abi_names.native_thunk.NativeThunk.Send])
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some s)) :
    (nt = .Yield ∧ s = yieldSym) ∨ (nt = .GcAlloc ∧ s = gcAllocSym) ∨ (nt = .Raise ∧ s = raiseSym) ∨
      (nt = .CallBifDirect ∧ s = bifSym) ∨ (nt = .ApplyMfaPacked ∧ s = applySym) ∨ (nt = .GrowStack ∧ s = growSym) ∨
      (nt = .BifCmp ∧ s = bifCmpSym) ∨ (nt = .MakeFun ∧ s = makeFunSym) ∨ (nt = .ApplyFun ∧ s = applyFunSym) ∨
      (nt = .Prim ∧ s = primSym) ∨ (nt = .ApplyMfa ∧ s = applyMfaSym) ∨
      (nt = .BifAdd ∧ s = bifAddSym) ∨ (nt = .BifSub ∧ s = bifSubSym) ∨
      (nt = .BifMul ∧ s = bifMulSym) ∨ (nt = .BsStartMatch ∧ s = bsStartMatchSym) ∨
      (nt = .BsMatch ∧ s = bsMatchSym) ∨ (nt = .Send ∧ s = sendSym) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
  rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, strText_toStr] at h2
     subst h2
     simp [yieldSym, gcAllocSym, raiseSym, bifSym, applySym, growSym, bifCmpSym, makeFunSym,
       applyFunSym, primSym, applyMfaSym, bifAddSym, bifSubSym, bifMulSym, bsStartMatchSym, bsMatchSym, sendSym])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `Raise`'s id names `raiseSym`. -/
theorem nt_of_raiseSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some raiseSym)) : nt = .Raise := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, raiseSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `CallBifDirect`'s id names `bifSym`. -/
theorem nt_of_bifSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some bifSym)) : nt = .CallBifDirect := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, bifSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `GcAlloc`'s id names `gcAllocSym`. -/
theorem nt_of_gcAllocSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some gcAllocSym)) : nt = .GcAlloc := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, gcAllocSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `GrowStack`'s id names `growSym`. -/
theorem nt_of_growSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some growSym)) : nt = .GrowStack := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, growSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `BifCmp`'s id names `bifCmpSym`. -/
theorem nt_of_bifCmpSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some bifCmpSym)) : nt = .BifCmp := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, bifCmpSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `MakeFun`'s id names `makeFunSym`. -/
theorem nt_of_makeFunSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some makeFunSym)) : nt = .MakeFun := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, makeFunSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `Prim`'s id names `primSym`. -/
theorem nt_of_primSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some primSym)) : nt = .Prim := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, primSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `ApplyMfa`'s id names `applyMfaSym`. -/
theorem nt_of_applyMfaSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some applyMfaSym)) : nt = .ApplyMfa := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, applyMfaSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `BifAdd`'s id names `bifAddSym`. -/
theorem nt_of_bifAddSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some bifAddSym)) : nt = .BifAdd := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, bifAddSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `BifSub`'s id names `bifSubSym`. -/
theorem nt_of_bifSubSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some bifSubSym)) : nt = .BifSub := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, bifSubSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `BifMul`'s id names `bifMulSym`. -/
theorem nt_of_bifMulSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some bifMulSym)) : nt = .BifMul := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, bifMulSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `BsStartMatch`'s id names `bsStartMatchSym`. -/
theorem nt_of_bsStartMatchSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some bsStartMatchSym)) : nt = .BsStartMatch := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, bsStartMatchSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `BsMatch`'s id names `bsMatchSym`. -/
theorem nt_of_bsMatchSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some bsMatchSym)) : nt = .BsMatch := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, bsMatchSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `Send`'s id names `sendSym`. -/
theorem nt_of_sendSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some sendSym)) : nt = .Send := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, sendSym, strText_toStr] at h2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `ApplyFun`'s id names `applyFunSym`. -/
theorem nt_of_applyFunSym (nt : abi_names.native_thunk.NativeThunk) {g : Std.U32}
    (h1 : abi_names.native_thunk.NativeThunk.func_id nt = ok g)
    (h2 : abi_names.native_thunk.thunk_symbol g = ok (some applyFunSym)) : nt = .ApplyFun := by
  cases nt <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.NativeThunk.func_id at h1
     rw [thunk_first_func_id] at h1
     simp (config := { decide := true }) [abi_names.native_thunk.NativeThunk.read_discriminant,
       rt_u32_add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
       Result.ofOption, lift, IScalar.hcast_val_eq] at h1
     subst h1
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol at h2
     rw [thunk_first_func_id] at h2
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, applyFunSym, strText_toStr] at h2)

/-! ## The program's `CallRt`s -/

/-- **Every `CallRt` of a program whose x86-64 encoding the certified validator accepts is `Yield`, `GcAlloc`,
`Raise`, `GrowStack`, `BifCmp`, `MakeFun`, `ApplyMfa`, `Prim`, `BifAdd`, `BifSub`, `Send` or `ApplyFun`**: the runtime entries whose rows are admitted. -/
theorem rt_op_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram} {w : encode.EncodeWitness}
    {sites steps rets} (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hv : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (sites, steps, rets))) {g k : Nat}
    (hg : g < prog.functions.val.length) {s : beamc_core.mach.RtSym} {sp : Std.U32}
    (hop : (BeamcProofs.Sim.fnOps prog g)[k]? = some (.CallRt s sp)) :
    s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
      s = .ApplyMfa ∨ s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨
      s = .BsStartMatch ∨ s = .BsMatch ∨ s = .Send ∨ s = .ApplyFun := by
  obtain ⟨g', S, call, sym, -, ⟨r, hr, -, hrs, -, -⟩, -⟩ := EncInX86.layout_rtCall_certified ht hv g hg k s sp hop
  unfold encode.thunk_calls.runtime_call encode.thunk_calls.thunk_call at call
  obtain ⟨nt, hnt, call⟩ := (bind_eq_ok _ _ _).mp call
  obtain ⟨id, hid, call⟩ := (bind_eq_ok _ _ _).mp call
  have e := Result.ok_injective call
  simp only [beamc_core.mach.MachOp.CallFunc.injEq] at e
  obtain ⟨eg, -⟩ := e
  rw [← eg] at sym
  obtain ⟨S0, hsize, fs⟩ := symbol_of_nt nt hid
  have eS : S = S0 :=
    Option.some.inj (Result.ok_injective (sym.symm.trans (symbol_text fs (toStr_val S0 hsize))))
  rw [eS] at sym hrs
  have hlen : (beamc_core.utf8Bytes r.symbol).length ≤ Usize.max := by
    rw [hrs, ← toStr_val S0 hsize]
    exact (toStr S0 hsize).property
  let nm : Str := Slice.from (beamc_core.utf8Bytes r.symbol) hlen
  have hnm : alloc.string.String.as_str r.symbol = ok nm := by
    unfold alloc.string.String.as_str alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
    rw [dite_cond_eq_true (eq_true hlen)]
  have nmVal : nm.val = beamc_core.utf8Bytes S0 := by
    show (Slice.from _ hlen).val = _
    rw [Slice.from_val, hrs]
  have same : ∃ nt' ∈ [abi_names.native_thunk.NativeThunk.Yield, abi_names.native_thunk.NativeThunk.GcAlloc,
      abi_names.native_thunk.NativeThunk.Raise, abi_names.native_thunk.NativeThunk.CallBifDirect,
      abi_names.native_thunk.NativeThunk.ApplyMfaPacked, abi_names.native_thunk.NativeThunk.GrowStack,
      abi_names.native_thunk.NativeThunk.BifCmp, abi_names.native_thunk.NativeThunk.MakeFun,
      abi_names.native_thunk.NativeThunk.ApplyFun, abi_names.native_thunk.NativeThunk.Prim,
      abi_names.native_thunk.NativeThunk.ApplyMfa, abi_names.native_thunk.NativeThunk.BifAdd,
      abi_names.native_thunk.NativeThunk.BifSub, abi_names.native_thunk.NativeThunk.BifMul,
      abi_names.native_thunk.NativeThunk.BsStartMatch, abi_names.native_thunk.NativeThunk.BsMatch,
      abi_names.native_thunk.NativeThunk.Send], nt = nt' := by
    rcases verify_certified_relocs prog out w _ hv r (List.mem_append_left _ hr) nm hnm with ⟨d, hd, n, hn, hnv⟩ | cert
    · exact (verify_certified_noThunkNames prog out w _ hv d hd n hn id _ fs (by rw [toStr_val, hnv, nmVal])).elim
    obtain ⟨nt', hm, id', v, hid', hv', hval⟩ := certifiedRtName_fourteen cert
    refine ⟨nt', hm, ?_⟩
    rcases fourteen_symbol hm hid' (symbol_text hv' (hval.trans nmVal)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact nt_of_yieldSym nt hid sym
    · exact nt_of_gcAllocSym nt hid sym
    · exact nt_of_raiseSym nt hid sym
    · exact nt_of_bifSym nt hid sym
    · exact nt_of_applySym nt hid sym
    · exact nt_of_growSym nt hid sym
    · exact nt_of_bifCmpSym nt hid sym
    · exact nt_of_makeFunSym nt hid sym
    · exact nt_of_applyFunSym nt hid sym
    · exact nt_of_primSym nt hid sym
    · exact nt_of_applyMfaSym nt hid sym
    · exact nt_of_bifAddSym nt hid sym
    · exact nt_of_bifSubSym nt hid sym
    · exact nt_of_bifMulSym nt hid sym
    · exact nt_of_bsStartMatchSym nt hid sym
    · exact nt_of_bsMatchSym nt hid sym
    · exact nt_of_sendSym nt hid sym
  obtain ⟨nt', hm, rfl⟩ := same
  unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
  cases s <;> (have e := Result.ok_injective hnt; subst e; simp at hm ⊢)

/-- The same at the instance's program. -/
theorem rt_op_of_linked {E : CutEnv World} {mach' : mach.PhysMachProgram} (L : CutProg.LinkedX86 E mach')
    {out : encode.CompiledProgram} {w : encode.EncodeWitness} {sites steps rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hv : encode.verify.verify_encoded_layout_certified mach' out w = ok (.Ok (sites, steps, rets))) :
    ∀ g pc s sp, E.prog.opAt g pc = some (.CallRt s sp) →
      s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
      s = .ApplyMfa ∨ s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨
      s = .BsStartMatch ∨ s = .BsMatch ∨ s = .Send ∨ s = .ApplyFun := by
  intro g pc s sp hop
  have hop' : (E.prog.funcs[g]?).bind (·[pc]?) = some (.CallRt s sp) := hop
  rw [L.funcs] at hop'
  obtain ⟨ops, hops, hk⟩ := Option.bind_eq_some_iff.mp hop'
  have hg : g < mach'.functions.val.length := by
    have := (List.getElem?_eq_some_iff.mp hops).1
    simpa using this
  refine rt_op_of_layout ht hv hg (k := pc) (sp := sp) ?_
  unfold BeamcProofs.Sim.fnOps
  rw [hops]
  exact hk

end BeamcProofs.Top.CutRtOps
