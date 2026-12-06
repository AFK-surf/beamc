import BeamcProofs.Mach.SelectProgram
import BeamcProofs.Mach.SelectArith
import BeamcProofs.Mach.SelectBranch
import BeamcProofs.Mach.SelectBlock
import BeamcProofs.Mach.SelectEdges
import BeamcProofs.Mach.SelectBitwise
import BeamcProofs.Mach.SelectCfg
import BeamcProofs.Mach.SelectConvert
import BeamcProofs.Mach.SelectFragments
import BeamcProofs.Mach.SelectHeap

import BeamcProofs.Mach.SelectCalls
import BeamcProofs.Mach.SelectChecks
import BeamcProofs.Mach.SelectFinal
import BeamcProofs.Mach.SelectPostprocess
import BeamcProofs.Mach.SelectSwitch
import BeamcProofs.Mach.SelectCompare
import BeamcProofs.Mach.SelectTuple

/-!
The `BeamcProofs.+` glob in `lakefile.toml` builds these selector proofs. `scripts/audit.sh`
also imports this entry point and audits both its proof dependencies and the four
production selector definitions.
-/

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private def block : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.ConstSmall 0#u32 42#i64] (by scalar_tac),
    .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac))⟩

private def func : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 1#u32, 0#u16, .Boxed, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.Term] (by scalar_tac),
    alloc.vec.Vec.from [block] (by scalar_tac),
    alloc.vec.Vec.from [.Term] (by scalar_tac)⟩

/-- A boxed function whose only instruction computes the small integer 42. -/
def answerProgram : lower_rt.LowProgram :=
  ⟨alloc.vec.Vec.from ["m", "answer"] (by scalar_tac),
    alloc.vec.Vec.from [⟨func, alloc.vec.Vec.new _⟩] (by scalar_tac),
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

/-- The fixture places the live result in the x86-64 return register. -/
def answerAssignment : witness.FuncRegAllocWitness :=
  ⟨0#u32, 0#u32, alloc.vec.Vec.from [(0#u32, .Reg 0#u8)] (by scalar_tac)⟩

-- Keep the computation portable across hosts. The local rules below use proven
-- equations to evaluate extracted loops and collection operations.
set_option cbv.maxSteps 2000000
attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveHostBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveHostBitsProjection ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone
  alloc.vec.Vec.extend_from_slice

private def cloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (cloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem cloneList_eq {T : Type} (c : T → Result T) (l : List T) :
    cloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [cloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [cloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem evalSliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (cloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, cloneList_eq, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]

@[local cbv_eval] private theorem evalExtendFromSlice {T : Type}
    (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T) :
    alloc.vec.Vec.extend_from_slice inst v s =
      if _h : v.length + s.length ≤ Usize.max then
        Aeneas.Std.bind (cloneList inst.clone s.val) (fun l' =>
          if h' : v.val.length + l'.length ≤ Usize.max then
            ok (alloc.vec.Vec.from (v.val ++ l') (by simpa [List.length_append] using h'))
          else fail .panic)
      else fail .panic := by
  unfold alloc.vec.Vec.extend_from_slice List.clone
  split
  · rename_i h
    rw [bind_tc_eq, cloneList_eq, Aeneas.Std.bind_assoc]
    congr 1; funext l'
    have hlen : v.val.length + l'.val.length ≤ Usize.max := by simpa [l'.property] using h
    simp [Aeneas.Std.bind_ok, hlen]
  · rfl

@[local cbv_eval] private theorem evalPure {α : Type} (x : α) : (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem evalBind {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem evalMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem evalUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem evalU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem evalScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem evalScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem evalIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem evalIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
@[local cbv_eval] private theorem evalIsizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem evalI64NumBits : IScalarTy.I64.numBits = 64 := rfl
@[local cbv_eval] private theorem evalI32NumBits : IScalarTy.I32.numBits = 32 := rfl
@[local cbv_eval] private theorem evalI16NumBits : IScalarTy.I16.numBits = 16 := rfl
@[local cbv_eval] private theorem evalI8NumBits : IScalarTy.I8.numBits = 8 := rfl
@[local cbv_eval] private theorem evalI128NumBits : IScalarTy.I128.numBits = 128 := rfl
@[local cbv_eval] private theorem evalUsizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem evalU64NumBits : UScalarTy.U64.numBits = 64 := rfl
@[local cbv_eval] private theorem evalU32NumBits : UScalarTy.U32.numBits = 32 := rfl
@[local cbv_eval] private theorem evalU16NumBits : UScalarTy.U16.numBits = 16 := rfl
@[local cbv_eval] private theorem evalU8NumBits : UScalarTy.U8.numBits = 8 := rfl
@[local cbv_eval] private theorem evalU128NumBits : UScalarTy.U128.numBits = 128 := rfl
attribute [local cbv_opaque] Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1
@[local cbv_eval] private theorem evalIScalarDecEq (ty : IScalarTy) (a b : IScalar ty) :
    Aeneas.Std.instDecidableEqIScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
@[local cbv_eval] private theorem evalUScalarDecEq (ty : UScalarTy) (a b : UScalar ty) :
    Aeneas.Std.instDecidableEqUScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
attribute [local cbv_opaque] Aeneas.Std.Option.ofResult
@[local cbv_eval] private theorem evalOptionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by simp [Aeneas.Std.Option.ofResult]
@[local cbv_eval] private theorem evalOptionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by simp [Aeneas.Std.Option.ofResult]

-- The validator allocates 2,113 stamp slots. Prove the first read and write
-- directly so the evaluation need not expand the entire vector.
private def zeroMarks : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from (List.replicate 2113 0#u32) (by simp; scalar_tac)

private def markFirst (v : U32) : alloc.vec.Vec U32 := zeroMarks.set 0#usize v

private theorem resizeMarks :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) 2113#usize 0#u32 =
      ok zeroMarks := by
  obtain ⟨out, h, eq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32) 2113#usize 0#u32 rfl)
  have same : out = zeroMarks := by
    apply alloc.vec.Vec.ext
    have n : (2113#usize : Usize).val = 2113 := by scalar_tac
    simpa only [zeroMarks, alloc.vec.Vec.from_val, List.resize, alloc.vec.Vec.new,
      List.length_nil, Nat.sub_zero, List.take_nil, List.nil_append, Nat.zero_le, ite_true, n] using eq
  exact same ▸ h

private theorem readMark :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) zeroMarks 0#usize =
      ok 0#u32 := by
  apply BeamcProofs.Sim.vec_index_at
  calc
    zeroMarks.val[(0#usize : Usize).val]? =
        (List.replicate 2113 (0#u32 : U32))[(0#usize : Usize).val]? :=
      congrArg (fun xs : List U32 => xs[(0#usize : Usize).val]?) (alloc.vec.Vec.from_val _ _)
    _ = some 0#u32 :=
      List.getElem?_replicate_of_lt (show (0#usize : Usize).val < 2113 by scalar_tac)

private theorem writeMark :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) zeroMarks 0#usize =
      ok (0#u32, markFirst) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize
  have h := readMark
  rw [alloc.vec.Vec.index_slice_index] at h
  rw [h]
  change Std.bind (ok (0#u32 : U32)) _ = _
  rw [bind_ok]
  rfl

attribute [local cbv_opaque] zeroMarks markFirst

private def locations : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [some (.Reg 0#u8)] (by scalar_tac)

private def emptyLocations : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [none] (by scalar_tac)

private def live : lower_rt.Liveness :=
  ⟨alloc.vec.Vec.from [0#u32, 0#u32] (by scalar_tac), alloc.vec.Vec.new _⟩

private def webs : lower_rt.BsWebs :=
  ⟨alloc.vec.Vec.new _, 0#u32⟩

private def oneValue : Slice ssa.ValId := Slice.from [0#u32] (by scalar_tac)

private theorem stampOneStep :
    mach.stamp_vals_loop.body locations oneValue ⟨zeroMarks, 2#u32⟩ true 0#usize =
      ok (cont (⟨markFirst 2#u32, 2#u32⟩, true, 1#usize)) := by
  have atValue : Slice.index_usize oneValue 0#usize = ok 0#u32 :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have atLoc : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option witness.PhysLoc))
      locations (UScalar.cast .Usize (0#u32 : U32)) = ok (some (.Reg 0#u8)) :=
    BeamcProofs.Sim.vec_index_at _ _ _ (by rw [BeamcProofs.Ssa.cast_usize]; rfl)
  have atId : mach.loc_id (.Reg 0#u8) = ok 0#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have bound : (0#usize : Usize) < Slice.len oneValue := by
    change (0#usize : Usize) < 1#usize
    scalar_tac
  have distinct : (0#u32 : U32) ≠ 2#u32 := by decide
  have incr : (0#usize : Usize) + 1#usize = ok 1#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.stamp_vals_loop.body, bound, ite_true, atValue, bind_ok, lift, atLoc,
    atId, readMark, distinct, ite_false, writeMark, incr]
  change Std.bind (ok ((⟨markFirst 2#u32, 2#u32⟩ : mach.Stamp), true)) _ = _
  rw [bind_ok]
  rfl

@[local cbv_eval] private theorem stampOne :
    mach.stamp_vals ⟨zeroMarks, 2#u32⟩ locations oneValue =
      ok (true, ⟨markFirst 2#u32, 2#u32⟩) := by
  unfold mach.stamp_vals mach.stamp_vals_loop
  rw [loop.eq_1]
  change Std.bind (mach.stamp_vals_loop.body _ _ _ _ _) _ = _
  rw [stampOneStep, bind_ok]
  change loop _ ((⟨markFirst 2#u32, 2#u32⟩ : mach.Stamp), true, (1#usize : Usize)) = _
  rw [loop.eq_1]
  have stop : ¬ (1#usize : Usize) < Slice.len oneValue := by
    change ¬ (1#usize : Usize) < 1#usize
    scalar_tac
  simp only [mach.stamp_vals_loop.body, stop, ite_false, bind_ok]

open Lean Meta in
local cbv_simproc ↓ stampWitness (mach.stamp_vals _ _ _) := fun e => do
  let proof := mkConst ``stampOne
  let some (_, lhs, rhs) := (← inferType proof).eq? | return .rfl
  if ← withTransparency .all (isDefEq e lhs) then return .step rhs proof
  return .rfl

private theorem liveRun : lower_rt.compute_liveness func = ok live := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem websRun : lower_rt.bs_webs_lv func live = ok webs := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem locRun : mach.validate_regalloc_w_loop0 func.val_types answerAssignment.frame_size
    answerAssignment.assignments mach.X86_REGS.alloc mach.X86_REGS.falloc func.val_types.len
    emptyLocations (-1)#i64 true false 0#usize = ok (locations, true, false) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem defsRun :
    mach.validate_regalloc_w_loop1 func.blocks locations true 0#usize = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv)

private theorem interfRun : mach.validate_regalloc_w_loop2 func.id func.mod_atom func.fun_atom
    func.arity func.conv func.param_types func.ret_types func.blocks func.val_types
    live webs locations true 0#usize ⟨zeroMarks, 0#u32⟩ = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv)

private theorem validateFixture :
    mach.validate_regalloc_w func live webs .LinuxX86_64 answerAssignment = ok (.Ok locations) := by
  have hfunc : core.cmp.PartialEq.ne.trait_default ssa.FuncId.Insts.CoreCmpPartialEqFuncId
      answerAssignment.func func.id = ok false := by
    conv_lhs => cbv
  have hframe : answerAssignment.frame_size % 8#u32 = ok 0#u32 := by rfl
  have hsize : ¬ answerAssignment.frame_size > mach.MAX_SPILL_BYTES := by
    unfold answerAssignment mach.MAX_SPILL_BYTES
    scalar_tac
  have hloc : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      BeamcCore.Mach.witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new (Option witness.PhysLoc))
      func.val_types.len none = ok emptyLocations := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have div : (UScalar.cast .Usize mach.MAX_SPILL_BYTES) / 8#usize = ok 2048#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have add0 : (64#usize : Usize) + 2048#usize = ok 2112#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have add1 : (2112#usize : Usize) + 1#usize = ok 2113#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have same : ((0#u32 : U32) != 0#u32) = false := by decide
  simp only [mach.validate_regalloc_w, mach.reg_info, hfunc, hframe, same, hsize, bind_ok,
    Bool.false_eq_true, ite_false, hloc, locRun, lift, div, add0, add1,
    resizeMarks]
  change Std.bind (mach.validate_regalloc_w_loop1 func.blocks locations true 0#usize) _ = _
  rw [defsRun, bind_ok]
  change Std.bind (mach.validate_regalloc_w_loop2 func.id func.mod_atom func.fun_atom
    func.arity func.conv func.param_types func.ret_types func.blocks func.val_types
    live webs locations true 0#usize ⟨zeroMarks, 0#u32⟩) _ = _
  rw [interfRun, bind_ok]
  rfl

def answerWitnesses : Slice witness.FuncRegAllocWitness :=
  Slice.from [answerAssignment] (by scalar_tac)

private theorem chosenFixture :
    mach.select_regalloc func live webs .LinuxX86_64 answerWitnesses =
      ok (.Ok (answerAssignment, locations, .Witness)) := by
  have found : mach.find_witness answerWitnesses func.id = ok (some 0#usize) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have atZero : Slice.index_usize answerWitnesses 0#usize = ok answerAssignment :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have compact :
      mach.compact_witness_spills func live webs .LinuxX86_64 answerAssignment locations =
        ok (answerAssignment, locations) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.select_regalloc, found, bind_ok, atZero, validateFixture, compact]
  rfl

attribute [local cbv_opaque] alloc.vec.from_elem_global

@[local cbv_eval] private theorem replicateVec {T : Type} (inst : core.clone.Clone T)
    (x : T) (n : Usize) :
    alloc.vec.from_elem_global inst x n =
      Std.bind (cloneList inst.clone (List.replicate n.val x)) (fun l =>
        if h : l.length ≤ Usize.max then ok (alloc.vec.Vec.from l h) else fail .panic) := by
  unfold alloc.vec.from_elem_global alloc.vec.from_elem List.clone
  rw [bind_tc_eq, cloneList_eq, Aeneas.Std.bind_assoc]
  congr 1
  funext l
  have bounded : l.val.length ≤ Usize.max := by
    rw [l.property, List.length_replicate, evalUsizeMax]
    have h := n.hmax
    change n.val < 2 ^ System.Platform.numBits at h
    omega
  simp [bind_ok, bounded]

attribute [local cbv_opaque] Array.clone

@[local cbv_eval] private theorem evalArrayClone {T : Type} {n : Usize}
    (c : T → Result T) (a : Std.Array T n) :
    Array.clone c a =
      Std.bind (cloneList c a.val) (fun l =>
        if h : l.length = n.val then ok (Array.from l h) else fail .panic) := by
  unfold Array.clone List.clone
  rw [bind_tc_eq, cloneList_eq, Aeneas.Std.bind_assoc]
  congr 1
  funext l
  have h : l.val.length = n.val := l.property.trans a.property
  simp [bind_ok, h]

attribute [local cbv_opaque] core.slice.Slice.fill

@[local cbv_eval] private theorem evalSliceFill {T : Type} (inst : core.clone.Clone T)
    (s : Slice T) (x : T) :
    core.slice.Slice.fill inst s x =
      Std.bind (cloneList (fun _ => inst.clone x) s.val) (fun l =>
        if h : l.length ≤ Usize.max then ok (Slice.from l h) else fail .panic) := by
  unfold core.slice.Slice.fill
  rw [bind_tc_eq, cloneList_eq, Aeneas.Std.bind_assoc]
  congr 1
  funext l
  have bounded : l.val.length ≤ Usize.max := by
    rw [l.property]
    exact s.property
  simp [bind_ok, bounded]

/-- The selected function after spill forwarding, peephole cleanup, and x86 barriers. -/
def answerMach : mach.PhysMachFunction :=
  { id := 0#u32, mod_atom := 0#u32, fun_atom := 1#u32, arity := 0#u16
    nparams := 0#u32, nrets := 1#u32, frame_size := 8#u32, num_labels := 4#u32
    ops := alloc.vec.Vec.from
      [.FrameEnter 8#u32, .MovRI 0#u8 687#u64, .FrameExit 8#u32, .Ret, .Trap] (by scalar_tac)
    jump_tables := alloc.vec.Vec.new _, safepoints := alloc.vec.Vec.new _
    regalloc := answerAssignment, regalloc_source := .Witness, prims := alloc.vec.Vec.new _ }

/-- The production selector returns the exact physical function, including its checked allocation. -/
theorem select_answer : mach.select_function answerProgram 0#usize .LinuxX86_64 answerWitnesses
    (Slice.from [true] (by scalar_tac)) true = ok (.Ok answerMach) := by
  have atFn : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
      answerProgram.functions 0#usize = ok ⟨func, alloc.vec.Vec.new _⟩ :=
    BeamcProofs.Sim.vec_index_at _ _ _ rfl
  simp only [mach.select_function, atFn, bind_ok, liveRun, websRun, chosenFixture,
    core.result.Result.Insts.CoreOpsTry.branch]
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

/-- The selected immediate is the production encoding of 42. -/
theorem answer_small_encoding :
    beamc_core.abi.encode_small 42#i64 = ok (some 687#u64) := by
  conv_lhs => cbv
  rfl

/-- At the emitted immediate instruction the Mach step writes the encoded result to r0. -/
theorem answer_return_write (m : BeamcProofs.Sim.MState) (atMove : m.pc = 1) :
    BeamcProofs.Sim.MachStep answerMach.ops.val m
      (m.set 0 (687#u64 : U64).bv).adv := by
  apply BeamcProofs.Sim.MachStep.movRI (d := 0#u8) (imm := 687#u64)
  · rw [atMove]
    rfl
  · change (0 : Nat) < 32
    decide

-- State at the start of the answer block, after the frame entry and block label.
private def answerBlockSel : mach.Sel :=
  { prog := answerProgram, f := func, ri := mach.X86_REGS
    nothrow := Slice.from [true] (by scalar_tac)
    target := .LinuxX86_64, locs := locations
    plan := {
      consts := alloc.vec.Vec.from [some 687#u64] (by scalar_tac)
      skip_def := alloc.vec.Vec.from [false] (by scalar_tac)
      small := alloc.vec.Vec.from [true] (by scalar_tac)
      bs_raw_into := alloc.vec.Vec.from [core.num.U32.MAX] (by scalar_tac)
      unbox_noop := alloc.vec.Vec.from [false] (by scalar_tac)
      raw_pos := alloc.vec.Vec.from [false] (by scalar_tac)
      fused := alloc.vec.Vec.from [core.num.Usize.MAX] (by scalar_tac)
      npred := alloc.vec.Vec.from [0#u32] (by scalar_tac)
      last_pred := alloc.vec.Vec.from [core.num.Usize.MAX] (by scalar_tac) }
    use_counts := alloc.vec.Vec.new _
    ops := alloc.vec.Vec.from [.FrameEnter 8#u32, .Label 0#u32] (by scalar_tac)
    cold := alloc.vec.Vec.new _, in_cold := false, next_label := 1#u32
    frame := 8#u32, stack_base := 0#u32, stack_cursor := 0#u32
    propagate := 0#u32, propagate_used := false, sp_next := 0#u32
    skipped_safepoints := alloc.vec.Vec.new _, save_off := alloc.vec.Vec.new _
    det := ⟨0#usize, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
      alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
    cur_b := 0#usize, cur_k := 0#usize, next_block := core.num.U32.MAX
    prims := alloc.vec.Vec.new _, jump_tables := alloc.vec.Vec.new _, webs
    web_base := 0#u32, web_loc := alloc.vec.Vec.new _, bs_bound := none, heap_context := none
    leaf_skip := core.num.U32.MAX, elide_leaf := false, rejoin := alloc.vec.Vec.new _
    compact_cold := true }

private def answerBlockCode : List mach.MachOp :=
  [.FrameEnter 8#u32, .Label 0#u32, .MovRI 0#u8 687#u64, .FrameExit 8#u32, .Ret]

private def answerBlockEntry : mach.SelectionState :=
  (Aeneas.Std.Option.ofResult (mach.Sel.into_state answerBlockSel)).get (by rfl)

private def answerBlockBody : mach.SelectionState :=
  { answerBlockEntry with
    ops := alloc.vec.Vec.from
      [.FrameEnter 8#u32, .Label 0#u32, .MovRI 0#u8 687#u64] (by scalar_tac) }

private def answerBlockExit : mach.SelectionState :=
  { answerBlockBody with
    cur_k := 1#usize
    ops := alloc.vec.Vec.from answerBlockCode (by simp [answerBlockCode]; scalar_tac) }

private theorem answerBlockEntryParts :
    mach.Sel.into_parts answerBlockSel =
      ok (⟨answerProgram, func, mach.X86_REGS, answerBlockSel.nothrow⟩, answerBlockEntry) := rfl

private theorem answerBlockOrdinary :
    mach.select_instruction_with_state answerProgram func answerBlockSel.nothrow
      answerBlockEntry block.instrs.deref 0#usize = ok (answerBlockBody, .Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem answerBlockSelected :
    mach.select_block answerBlockSel 0#usize block = ok (answerBlockExit, .Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

open BeamcProofs.Sim (MState MachStep machLTS)
open BeamcProofs.Spec.Mach (Star)

/-- The production selector lowers the nonempty answer block, and its emitted
    immediate executes before the return sequence. -/
theorem answer_block_refines (m : MState) (atMove : m.pc = 2) :
    ∃ out last, block.instrs.val = [.ConstSmall 0#u32 42#i64] ∧
      mach.select_block answerBlockSel 0#usize block = ok (out, .Ok ()) ∧
      Star (machLTS out.ops.val) m [] last ∧
      out.ops.val[last.pc]? = some (.FrameExit 8#u32) ∧
      out.ops.val[last.pc + 1]? = some .Ret ∧
      last.regs 0 = (687#u64 : U64).bv := by
  let wrote := (m.set 0 (687#u64 : U64).bv).adv
  let R := fun (s : mach.SelectionState) (k : Usize) (st : MState) =>
    (k = 0#usize ∧ s = answerBlockEntry ∧ st = m) ∨
      (k = 1#usize ∧ s = answerBlockBody ∧ st = wrote)
  let exitRel := fun (s : mach.SelectionState) (st : MState) =>
    s.ops.val[st.pc]? = some (.FrameExit 8#u32) ∧
      s.ops.val[st.pc + 1]? = some .Ret ∧ st.regs 0 = (687#u64 : U64).bv
  have readFused : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize)
      answerBlockSel.plan.fused 0#usize = ok core.num.Usize.MAX :=
    BeamcProofs.Sim.vec_index_at _ _ _ rfl
  have boundRun : mach.entry_bs_bound answerBlockSel 0#usize = ok none := by
    rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv
  have ordinary : ((0#usize : Usize) != core.num.Usize.MAX) = true := by
    rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv
  have advance : (0#usize : Usize) + 1#usize = ok 1#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have withinZero : (0#usize : Usize) < block.instrs.deref.len := by
    change (0#usize : Usize) < 1#usize
    scalar_tac
  have pastOne : ¬ (1#usize : Usize) < block.instrs.deref.len :=
    lt_irrefl (1#usize : Usize)
  have move : MachStep answerBlockExit.ops.val m wrote := by
    apply MachStep.movRI (d := 0#u8) (imm := 687#u64)
    · rw [atMove]
      rfl
    · change (0 : Nat) < 32
      decide
  have exit : exitRel answerBlockExit wrote := by
    have pc : wrote.pc = 3 := by simp [wrote, MState.adv, MState.set, atMove]
    constructor
    · rw [pc]
      rfl
    · constructor
      · rw [pc]
        rfl
      · simp [wrote, MState.adv, MState.set]
  obtain ⟨last, trace, atExit, atRet, value⟩ :=
    sel_block_refines (initial := m) (code := answerBlockExit.ops.val) R exitRel (by
      intro fk bound prelude inputs entry hf hb hp parts
      rw [readFused] at hf
      cases Result.ok_injective hf
      change mach.entry_bs_bound answerBlockSel 0#usize = ok bound at hb
      rw [boundRun] at hb
      cases Result.ok_injective hb
      change prelude = answerBlockSel at hp
      subst prelude
      rw [answerBlockEntryParts] at parts
      cases Result.ok_injective parts
      refine ⟨⟨m, .refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_, ?_, ?_⟩
      · rintro state next k k' st (⟨rfl, rfl, rfl⟩ | ⟨rfl, _, _⟩) within _ step selected
        · rw [advance] at step
          cases Result.ok_injective step
          change mach.select_instruction_with_state answerProgram func answerBlockSel.nothrow
            answerBlockEntry block.instrs.deref 0#usize = ok (next, .Ok ()) at selected
          rw [answerBlockOrdinary] at selected
          cases Result.ok_injective selected
          exact ⟨wrote, .single (e := none) ⟨rfl, move⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
        · exact (pastOne within).elim
      · rintro state k k' st (⟨rfl, _, _⟩ | ⟨rfl, _, _⟩) within skip _
        · exact (skip ordinary).elim
        · exact (pastOne within).elim
      · rintro mid termIn termOut k st (⟨rfl, _, _⟩ | ⟨rfl, _, rfl⟩) done _ _ _
        · exact (done withinZero).elim
        · exact ⟨wrote, .refl _, exit⟩)
      answerBlockSelected
  exact ⟨answerBlockExit, last, rfl, answerBlockSelected, trace, atExit, atRet, value⟩

-- This fixture uses three physical registers. Keep the unused stamp cells opaque
-- so the validator reduces only the cells that it accesses.
private def padding : List U32 := List.replicate 2110 0#u32

private def regMarks (a b c : U32) : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from (a :: b :: c :: padding) (by simp [padding]; scalar_tac)

private theorem clearRegMarks : zeroMarks = regMarks 0#u32 0#u32 0#u32 := by
  apply alloc.vec.Vec.ext
  simp only [zeroMarks, regMarks, alloc.vec.Vec.from_val, padding]
  rw [show 2113 = 2110 + 1 + 1 + 1 from rfl, List.replicate_succ,
    List.replicate_succ, List.replicate_succ]

private theorem readRegMark {a b c : U32} {i : Usize} {x : U32}
    (atReg : ([a, b, c] : List U32)[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) i = ok x := by
  apply BeamcProofs.Sim.vec_index_at
  calc
    (regMarks a b c).val[i.val]? = ([a, b, c] ++ padding)[i.val]? :=
      congrArg (fun xs : List U32 => xs[i.val]?) (alloc.vec.Vec.from_val _ _)
    _ = some x := by rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp atReg).choose), atReg]

@[local cbv_eval] private theorem readRegMark0 (a b c : U32) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 0#usize = ok a :=
  readRegMark (i := 0#usize) rfl
@[local cbv_eval] private theorem readRegMark1 (a b c : U32) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 1#usize = ok b :=
  readRegMark (i := 1#usize) rfl
@[local cbv_eval] private theorem readRegMark2 (a b c : U32) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 2#usize = ok c :=
  readRegMark (i := 2#usize) rfl

private theorem updateRegMark {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
    (atReg : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = ok x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v i =
      ok (x, fun y => v.set i y) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize
  rw [alloc.vec.Vec.index_slice_index] at atReg
  rw [atReg]
  change Std.bind (ok x) _ = _
  rw [bind_ok]

@[local cbv_eval] private theorem writeRegMark0 (a b c : U32) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 0#usize =
      ok (a, fun v => regMarks v b c) := by
  rw [updateRegMark (readRegMark0 a b c)]
  apply congrArg (fun set : U32 → alloc.vec.Vec U32 => ok (a, set))
  funext v
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set, regMarks, alloc.vec.Vec.from_val]
  change (a :: b :: c :: padding).set 0 v = v :: b :: c :: padding
  rw [List.set_cons_zero]

@[local cbv_eval] private theorem writeRegMark1 (a b c : U32) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 1#usize =
      ok (b, fun v => regMarks a v c) := by
  rw [updateRegMark (readRegMark1 a b c)]
  apply congrArg (fun set : U32 → alloc.vec.Vec U32 => ok (b, set))
  funext v
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set, regMarks, alloc.vec.Vec.from_val]
  change (a :: b :: c :: padding).set (0 + 1) v = a :: v :: c :: padding
  rw [List.set_cons_succ, List.set_cons_zero]

@[local cbv_eval] private theorem writeRegMark2 (a b c : U32) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 2#usize =
      ok (c, fun v => regMarks a b v) := by
  rw [updateRegMark (readRegMark2 a b c)]
  apply congrArg (fun set : U32 → alloc.vec.Vec U32 => ok (c, set))
  funext v
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set, regMarks, alloc.vec.Vec.from_val]
  change (a :: b :: c :: padding).set ((0 + 1) + 1) v = a :: b :: v :: padding
  rw [List.set_cons_succ, List.set_cons_succ, List.set_cons_zero]

attribute [local cbv_opaque] regMarks
private def markLocation (s : mach.Stamp) (valid : Bool) (l : witness.PhysLoc) :
    Result (mach.Stamp × Bool) := do
  let id ← mach.loc_id l
  let old ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.marks id
  let good ← if old = s.cur then ok false else ok valid
  let (_, set) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) s.marks id
  ok ({ s with marks := set s.cur }, good)

attribute [local cbv_opaque] markLocation

@[local cbv_eval] private theorem markRegister (a b c tick : U32) (valid : Bool)
    (l : witness.PhysLoc) :
    markLocation ⟨regMarks a b c, tick⟩ valid l = (do
      let id ← mach.loc_id l
      if id = 0#usize then ok (⟨regMarks tick b c, tick⟩, if a = tick then false else valid)
      else if id = 1#usize then ok (⟨regMarks a tick c, tick⟩, if b = tick then false else valid)
      else if id = 2#usize then ok (⟨regMarks a b tick, tick⟩, if c = tick then false else valid)
      else do
        let old ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) id
        let good ← if old = tick then ok false else ok valid
        let (_, set) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) id
        ok (⟨set tick, tick⟩, good)) := by
  unfold markLocation
  apply congrArg (Std.bind (mach.loc_id l))
  funext id
  dsimp only
  split
  · rename_i index
    subst id
    simp only [readRegMark0, writeRegMark0, bind_ok]
    split <;> simp only [bind_ok] <;> rfl
  · split
    · rename_i index
      subst id
      simp only [readRegMark1, writeRegMark1, bind_ok]
      split <;> simp only [bind_ok] <;> rfl
    · split
      · rename_i index
        subst id
        simp only [readRegMark2, writeRegMark2, bind_ok]
        split <;> simp only [bind_ok] <;> rfl
      · rfl

attribute [local cbv_opaque] mach.stamp_vals_loop.body mach.stamp_set_loop0.body

@[local cbv_eval] private theorem evalStampValsBody (locs : alloc.vec.Vec (Option witness.PhysLoc))
    (vals : Slice ssa.ValId) (s : mach.Stamp) (valid : Bool) (i : Usize) :
    mach.stamp_vals_loop.body locs vals s valid i = (do
      if i < vals.len then
        let v ← vals.index_usize i
        let loc ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option witness.PhysLoc))
          locs (UScalar.cast .Usize v)
        let (next, good) ← match loc with
          | none => ok (s, false)
          | some l => markLocation s valid l
        let j ← i + 1#usize
        ok (cont (next, good, j))
      else ok (done (valid, s))) := by
  unfold mach.stamp_vals_loop.body markLocation
  simp only [lift, bind_ok]
  rfl

@[local cbv_eval] private theorem evalStampSetBody (locs : alloc.vec.Vec (Option witness.PhysLoc))
    (vals skip : Slice ssa.ValId) (s : mach.Stamp) (valid : Bool) (i : Usize) :
    mach.stamp_set_loop0.body locs vals skip s valid i = (do
      if i < vals.len then
        let v ← vals.index_usize i
        let skipped ← mach.stamp_set_loop0_loop0 skip v false 0#usize
        let (next, good) ← if skipped then ok (s, valid) else do
          let loc ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option witness.PhysLoc))
            locs (UScalar.cast .Usize v)
          match loc with
          | none => ok (s, false)
          | some l => markLocation s valid l
        let j ← i + 1#usize
        ok (cont (next, good, j))
      else ok (done (valid, s))) := by
  unfold mach.stamp_set_loop0.body markLocation
  simp only [lift, bind_ok]
  rfl

private def subtractEntry : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.from [0#u32, 1#u32, 2#u32] (by scalar_tac), alloc.vec.Vec.new _,
    .Branch 0#u32 1#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _)⟩

private def subtractYes : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.Sub 3#u32 1#u32 2#u32 none] (by scalar_tac),
    .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac))⟩

private def subtractNo : ssa.SsaBlock :=
  ⟨2#u32, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac))⟩

private def subtractFunc : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 1#u32, 3#u16, .UnboxedWorker,
    alloc.vec.Vec.from [.Bool, .I64, .I64] (by scalar_tac),
    alloc.vec.Vec.from [.I64] (by scalar_tac),
    alloc.vec.Vec.from [subtractEntry, subtractYes, subtractNo] (by scalar_tac),
    alloc.vec.Vec.from [.Bool, .I64, .I64, .I64] (by scalar_tac)⟩

def subtractProgram : lower_rt.LowProgram :=
  ⟨alloc.vec.Vec.from ["m", "subtract_if"] (by scalar_tac),
    alloc.vec.Vec.from [⟨subtractFunc, alloc.vec.Vec.new _⟩] (by scalar_tac),
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

def subtractAssignment : witness.FuncRegAllocWitness :=
  ⟨0#u32, 0#u32, alloc.vec.Vec.from
    [(0#u32, .Reg 1#u8), (1#u32, .Reg 0#u8), (2#u32, .Reg 2#u8), (3#u32, .Reg 1#u8)]
    (by scalar_tac)⟩

def subtractWitnesses : Slice witness.FuncRegAllocWitness :=
  Slice.from [subtractAssignment] (by scalar_tac)

private def subtractLive : lower_rt.Liveness :=
  ⟨alloc.vec.Vec.from [0#u32, 0#u32, 2#u32, 3#u32] (by scalar_tac),
    alloc.vec.Vec.from [1#u32, 2#u32, 1#u32] (by scalar_tac)⟩

private def subtractLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [some (.Reg 1#u8), some (.Reg 0#u8), some (.Reg 2#u8), some (.Reg 1#u8)]
    (by scalar_tac)

private theorem subtractLiveRun : lower_rt.compute_liveness subtractFunc = ok subtractLive := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem subtractWebsRun : lower_rt.bs_webs_lv subtractFunc subtractLive = ok webs := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem subtractInterference : mach.validate_regalloc_w_loop2 subtractFunc.id subtractFunc.mod_atom subtractFunc.fun_atom
    subtractFunc.arity subtractFunc.conv subtractFunc.param_types subtractFunc.ret_types subtractFunc.blocks
    subtractFunc.val_types subtractLive webs subtractLocs true 0#usize
    ⟨regMarks 0#u32 0#u32 0#u32, 0#u32⟩ = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def subtractEmptyLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [none, none, none, none] (by scalar_tac)

private theorem validateSubtract :
    mach.validate_regalloc_w subtractFunc subtractLive webs .LinuxX86_64 subtractAssignment =
      ok (.Ok subtractLocs) := by
  have idCheck : core.cmp.PartialEq.ne.trait_default ssa.FuncId.Insts.CoreCmpPartialEqFuncId
      subtractAssignment.func subtractFunc.id = ok false := by conv_lhs => cbv
  have frameAligned : subtractAssignment.frame_size % 8#u32 = ok 0#u32 := by rfl
  have frameFits : ¬ subtractAssignment.frame_size > mach.MAX_SPILL_BYTES := by
    unfold subtractAssignment mach.MAX_SPILL_BYTES
    scalar_tac
  have init : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      BeamcCore.Mach.witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new (Option witness.PhysLoc))
      subtractFunc.val_types.len none = ok subtractEmptyLocs := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have divided : (UScalar.cast .Usize mach.MAX_SPILL_BYTES) / 8#usize = ok 2048#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have covered : (64#usize : Usize) + 2048#usize = ok 2112#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sized : (2112#usize : Usize) + 1#usize = ok 2113#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sorted : mach.validate_regalloc_w_loop0 subtractFunc.val_types subtractAssignment.frame_size
      subtractAssignment.assignments mach.X86_REGS.alloc mach.X86_REGS.falloc subtractFunc.val_types.len
      subtractEmptyLocs (-1)#i64 true false 0#usize = ok (subtractLocs, true, false) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have defs : mach.validate_regalloc_w_loop1 subtractFunc.blocks subtractLocs true 0#usize =
      ok true := by
    rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv
  have zero : ((0#u32 : U32) != 0#u32) = false := by decide
  simp only [mach.validate_regalloc_w, mach.reg_info, idCheck, frameAligned, zero, frameFits, bind_ok,
    Bool.false_eq_true, ite_false, init, sorted, lift, divided, covered, sized, resizeMarks]
  change Std.bind (mach.validate_regalloc_w_loop1 subtractFunc.blocks subtractLocs true 0#usize) _ = _
  rw [defs, bind_ok]
  change Std.bind (mach.validate_regalloc_w_loop2 subtractFunc.id subtractFunc.mod_atom subtractFunc.fun_atom
    subtractFunc.arity subtractFunc.conv subtractFunc.param_types subtractFunc.ret_types subtractFunc.blocks
    subtractFunc.val_types subtractLive webs subtractLocs true 0#usize ⟨zeroMarks, 0#u32⟩) _ = _
  rw [clearRegMarks, subtractInterference, bind_ok]
  rfl

private theorem allocateSubtract :
    mach.select_regalloc subtractFunc subtractLive webs .LinuxX86_64 subtractWitnesses =
      ok (.Ok (subtractAssignment, subtractLocs, .Witness)) := by
  have found : mach.find_witness subtractWitnesses subtractFunc.id = ok (some 0#usize) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have read : Slice.index_usize subtractWitnesses 0#usize = ok subtractAssignment :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have compact :
      mach.compact_witness_spills subtractFunc subtractLive webs .LinuxX86_64 subtractAssignment subtractLocs =
        ok (subtractAssignment, subtractLocs) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.select_regalloc, found, bind_ok, read, validateSubtract, compact]
  rfl

private def subtractFinal : witness.FuncRegAllocWitness :=
  ⟨0#u32, 0#u32, alloc.vec.Vec.from
    [(0#u32, .Reg 1#u8), (1#u32, .Reg 0#u8), (2#u32, .Reg 2#u8), (3#u32, .Reg 0#u8)]
    (by scalar_tac)⟩

private def subtractFinalLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [some (.Reg 1#u8), some (.Reg 0#u8), some (.Reg 2#u8), some (.Reg 0#u8)]
    (by scalar_tac)

private theorem subtractFinalInterference : mach.validate_regalloc_w_loop2 subtractFunc.id subtractFunc.mod_atom subtractFunc.fun_atom
    subtractFunc.arity subtractFunc.conv subtractFunc.param_types subtractFunc.ret_types subtractFunc.blocks
    subtractFunc.val_types subtractLive webs subtractFinalLocs true 0#usize
    ⟨regMarks 0#u32 0#u32 0#u32, 0#u32⟩ = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private theorem validateFinal :
    mach.validate_regalloc_w subtractFunc subtractLive webs .LinuxX86_64 subtractFinal =
      ok (.Ok subtractFinalLocs) := by
  have idCheck : core.cmp.PartialEq.ne.trait_default ssa.FuncId.Insts.CoreCmpPartialEqFuncId
      subtractFinal.func subtractFunc.id = ok false := by conv_lhs => cbv
  have frameAligned : subtractFinal.frame_size % 8#u32 = ok 0#u32 := by rfl
  have frameFits : ¬ subtractFinal.frame_size > mach.MAX_SPILL_BYTES := by
    unfold subtractFinal mach.MAX_SPILL_BYTES
    scalar_tac
  have init : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      BeamcCore.Mach.witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new (Option witness.PhysLoc))
      subtractFunc.val_types.len none = ok subtractEmptyLocs := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have divided : (UScalar.cast .Usize mach.MAX_SPILL_BYTES) / 8#usize = ok 2048#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have covered : (64#usize : Usize) + 2048#usize = ok 2112#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sized : (2112#usize : Usize) + 1#usize = ok 2113#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sorted : mach.validate_regalloc_w_loop0 subtractFunc.val_types subtractFinal.frame_size
      subtractFinal.assignments mach.X86_REGS.alloc mach.X86_REGS.falloc subtractFunc.val_types.len
      subtractEmptyLocs (-1)#i64 true false 0#usize = ok (subtractFinalLocs, true, false) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have defs : mach.validate_regalloc_w_loop1 subtractFunc.blocks subtractFinalLocs true 0#usize =
      ok true := by
    rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv
  have zero : ((0#u32 : U32) != 0#u32) = false := by decide
  simp only [mach.validate_regalloc_w, mach.reg_info, idCheck, frameAligned, zero, frameFits, bind_ok,
    Bool.false_eq_true, ite_false, init, sorted, lift, divided, covered, sized, resizeMarks]
  change Std.bind (mach.validate_regalloc_w_loop1 subtractFunc.blocks subtractFinalLocs true 0#usize) _ = _
  rw [defs, bind_ok]
  change Std.bind (mach.validate_regalloc_w_loop2 subtractFunc.id subtractFunc.mod_atom subtractFunc.fun_atom
    subtractFunc.arity subtractFunc.conv subtractFunc.param_types subtractFunc.ret_types subtractFunc.blocks
    subtractFunc.val_types subtractLive webs subtractFinalLocs true 0#usize ⟨zeroMarks, 0#u32⟩) _ = _
  rw [clearRegMarks, subtractFinalInterference, bind_ok]
  rfl

attribute [local cbv_opaque] mach.try_recolor

private theorem trySubtractFinal (ri : mach.RegInfo) (phantom : Slice Bool)
    (value : ssa.ValId) (reg : U8) (tries : Usize) :
    mach.try_recolor subtractFunc subtractLive webs .LinuxX86_64 ri subtractFinalLocs phantom
      value reg 0#u32 tries = ok (some (subtractFinal, subtractFinalLocs), tries) := by
  have witnessRun : mach.witness_of subtractFunc 0#u32 subtractFinalLocs = ok subtractFinal := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.try_recolor, witnessRun, bind_ok, validateFinal]

section

-- The only recoloring candidate for this fixture puts the subtraction result
-- in r0. The kernel checks the applied equality against the original call.
open Lean Meta in
local cbv_simproc ↓ trySubtractRecolor (mach.try_recolor _ _ _ _ _ _ _ _ _ _ _) := fun e => do
  let args := e.getAppArgs
  let proof := mkAppN (mkConst ``trySubtractFinal) #[args[4]!, args[6]!, args[7]!, args[8]!, args[10]!]
  let some (_, _, rhs) := (← inferType proof).eq? | return .rfl
  return .step rhs proof

private theorem recolorSubtract (phantom : Slice Bool) :
    mach.recolor subtractFunc subtractLive webs .LinuxX86_64 subtractAssignment subtractLocs phantom =
      ok (subtractFinal, subtractFinalLocs) := by
  rcases System.Platform.numBits_eq with h | h
  all_goals
    (conv_lhs => cbv)
    (conv_lhs => cbv)
    rfl

end

def subtractMach : mach.PhysMachFunction :=
  { id := 0#u32, mod_atom := 0#u32, fun_atom := 1#u32, arity := 3#u16
    nparams := 3#u32, nrets := 1#u32, frame_size := 8#u32, num_labels := 6#u32
    ops := alloc.vec.Vec.from
      [.FrameEnter 8#u32, .MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8, .CmpRI 1#u8 0#i32,
        .Jcc .Ne 1#u32, .FrameExit 8#u32, .Ret, .Trap, .Label 1#u32,
        .AluRR .Sub 0#u8 2#u8, .FrameExit 8#u32, .Ret, .Trap]
      (by scalar_tac)
    jump_tables := alloc.vec.Vec.new _, safepoints := alloc.vec.Vec.new _
    regalloc := subtractFinal, regalloc_source := .Witness, prims := alloc.vec.Vec.new _ }

section

attribute [local cbv_opaque] mach.recolor

open Lean Meta in
local cbv_simproc ↓ recolorSubtractFixture (mach.recolor _ _ _ _ _ _ _) := fun e => do
  let proof := mkApp (mkConst ``recolorSubtract) e.getAppArgs[6]!
  let some (_, _, rhs) := (← inferType proof).eq? | return .rfl
  return .step rhs proof

/-- The extracted selector from Rust at 20609717 emits both arms and the
    validated allocation after register targeting and peephole cleanup. -/
theorem select_subtract_if :
    mach.select_function subtractProgram 0#usize .LinuxX86_64 subtractWitnesses
      (Slice.from [true] (by scalar_tac)) false = ok (.Ok subtractMach) := by
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
      subtractProgram.functions 0#usize = ok ⟨subtractFunc, alloc.vec.Vec.new _⟩ :=
    BeamcProofs.Sim.vec_index_at _ _ _ rfl
  simp only [mach.select_function, read, bind_ok, subtractLiveRun, subtractWebsRun, allocateSubtract,
    core.result.Result.Insts.CoreOpsTry.branch]
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl



open BeamcProofs.Sim (MState MachStep LabelAt machLTS cmpCond aluVal aluFlags)
open BeamcProofs.Spec.Mach (Star)

private theorem stepQuiet {code : List mach.MachOp} {m next last : MState}
    (step : MachStep code m next) (rest : Star (machLTS code) next [] last) :
    Star (machLTS code) m [] last :=
  Star.step (e := none) ⟨rfl, step⟩ rest

/-- From the first instruction after frame entry, both emitted paths reach a
    frame exit followed by Ret. Register 7 is the Boolean argument, and
    registers 6 and 2 hold the left and right I64 arguments. -/
theorem subtract_if_returns (m : MState) (entry : m.pc = 1) :
    ∃ last, Star (machLTS subtractMach.ops.val) m [] last ∧
      subtractMach.ops.val[last.pc]? = some (.FrameExit 8#u32) ∧
      subtractMach.ops.val[last.pc + 1]? = some .Ret ∧
      last.regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2 := by
  let a := (m.set 1 (m.regs 7)).adv
  let b := (a.set 0 (a.regs 6)).adv
  let tested := (b.setFlags (some (b.regs 1, 0))).adv
  have enter0 : MachStep subtractMach.ops.val m a := by
    apply MachStep.movRR (d := 1#u8) (s := 7#u8)
    · rw [entry]
      rfl
    · unfold BeamcProofs.Sim.IsGpr
      decide
    · unfold BeamcProofs.Sim.IsGpr
      decide
  have enter1 : MachStep subtractMach.ops.val a b := by
    apply MachStep.movRR (d := 0#u8) (s := 6#u8)
    · show subtractMach.ops.val[m.pc + 1]? = _
      rw [entry]
      rfl
    · unfold BeamcProofs.Sim.IsGpr
      decide
    · unfold BeamcProofs.Sim.IsGpr
      decide
  have compare : MachStep subtractMach.ops.val b tested := by
    apply MachStep.cmpRI (a := 1#u8) (imm := 0#i32)
    · show subtractMach.ops.val[m.pc + 1 + 1]? = _
      rw [entry]
      rfl
    · unfold BeamcProofs.Sim.IsGpr
      decide
  have atJcc : subtractMach.ops.val[tested.pc]? = some (.Jcc .Ne 1#u32) := by
    show subtractMach.ops.val[m.pc + 1 + 1 + 1]? = _
    rw [entry]
    rfl
  have flags : tested.condition .Ne = some (decide (m.regs 7 ≠ 0#64)) := by
    simp [tested, b, a, MState.condition, MState.set, MState.setFlags, MState.adv, cmpCond]
  by_cases zero : m.regs 7 = 0#64
  · let last := tested.adv
    have pass : MachStep subtractMach.ops.val tested last :=
      MachStep.jccNot atJcc (by simp [flags, zero])
    refine ⟨last, stepQuiet enter0 (stepQuiet enter1 (stepQuiet compare (stepQuiet pass
      (.refl _)))), ?_, ?_, ?_⟩
    · show subtractMach.ops.val[m.pc + 1 + 1 + 1 + 1]? = _
      rw [entry]
      rfl
    · show subtractMach.ops.val[m.pc + 1 + 1 + 1 + 1 + 1]? = _
      rw [entry]
      rfl
    · simp [last, tested, b, a, MState.set, MState.adv, MState.setFlags, zero]
  · let label := tested.goto 8
    let body := label.adv
    let last := ((body.set 0 (body.regs 0 - body.regs 2)).setFlags
      (some (body.regs 0, body.regs 2))).adv
    have found : LabelAt subtractMach.ops.val 1#u32 8 := rfl
    have jump : MachStep subtractMach.ops.val tested label :=
      MachStep.jccTaken atJcc (by simp [flags, zero]) found
    have enterLabel : MachStep subtractMach.ops.val label body := MachStep.label
      (show subtractMach.ops.val[8]? = some (.Label 1#u32) by rfl)
    have sub : MachStep subtractMach.ops.val body last := by
      apply MachStep.aluRR (op := .Sub) (d := 0#u8) (s := 2#u8)
      · rfl
      · unfold BeamcProofs.Sim.IsGpr
        decide
      · unfold BeamcProofs.Sim.IsGpr
        decide
    refine ⟨last, stepQuiet enter0 (stepQuiet enter1 (stepQuiet compare (stepQuiet jump
      (stepQuiet enterLabel (stepQuiet sub (.refl _)))))), rfl, rfl, ?_⟩
    simp [last, body, label, tested, b, a, MState.set, MState.adv, MState.setFlags,
      MState.goto, zero]

/-- End-to-end witness using the actual selected Mach program. -/
theorem subtract_if_selected_returns (m : MState) (entry : m.pc = 1) :
    ∃ (out : mach.PhysMachFunction) (last : MState),
      mach.select_function subtractProgram 0#usize .LinuxX86_64 subtractWitnesses
        (Slice.from [true] (by scalar_tac)) false = ok (.Ok out) ∧
      Star (machLTS out.ops.val) m [] last ∧
      out.ops.val[last.pc]? = some (.FrameExit 8#u32) ∧ out.ops.val[last.pc + 1]? = some .Ret ∧
      last.regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2 := by
  obtain ⟨last, trace, exitAt, retAt, value⟩ := subtract_if_returns m entry
  exact ⟨subtractMach, last, select_subtract_if, trace, exitAt, retAt, value⟩

private theorem subtractPlanSucceeds :
    (Aeneas.Std.Option.ofResult (mach.make_plan subtractFunc webs subtractFinalLocs .LinuxX86_64)).isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def subtractPlan : mach.Plan :=
  (Aeneas.Std.Option.ofResult (mach.make_plan subtractFunc webs subtractFinalLocs .LinuxX86_64)).get
    subtractPlanSucceeds

private def subtractBlockStart : mach.Sel :=
  { answerBlockSel with
    prog := subtractProgram, f := subtractFunc, locs := subtractFinalLocs, plan := subtractPlan
    ops := alloc.vec.Vec.from [.FrameEnter 8#u32, .MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8]
      (by scalar_tac)
    next_label := 3#u32, compact_cold := false }

private def subtractSafepointRows : Slice U32 :=
  Slice.from [0#u32, 0#u32, 0#u32, 0#u32] (by scalar_tac)

private def subtractRawOrder : List Usize := [0#usize, 2#usize, 1#usize]

private def subtractBlockCode : List mach.MachOp :=
  [.FrameEnter 8#u32, .MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8, .Label 0#u32,
    .CmpRI 1#u8 0#i32, .Jcc .Ne 1#u32,
    .Label 2#u32, .FrameExit 8#u32, .Ret, .Label 1#u32,
    .AluRR .Sub 0#u8 2#u8, .FrameExit 8#u32, .Ret]

private def subtractBlockRun : Result (core.result.Result mach.Sel BeamcCore.Opt.CompileError) :=
  mach.select_function_blocks subtractBlockStart subtractLive subtractSafepointRows 0#usize

private theorem subtractBlockCodeRun :
    (do
      let selected ← subtractBlockRun
      match selected with
      | .Ok out => ok (some out.ops.val)
      | .Err _ => ok none) = ok (some subtractBlockCode) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private def subtractOrder : Slice Usize :=
  Slice.from subtractRawOrder (by simp [subtractRawOrder]; scalar_tac)

private def subtractEmit (state : mach.SelectionState) (b : Usize) (next : U32) :=
  mach.emit_selection_block subtractProgram subtractFunc subtractBlockStart.nothrow
    state subtractLive b next 0#u32 0#u32

private def subtractState0 : mach.SelectionState :=
  (Aeneas.Std.Option.ofResult (mach.Sel.into_state subtractBlockStart)).get (by rfl)

private theorem subtractEntryEmits :
    (Aeneas.Std.Option.ofResult (subtractEmit subtractState0 0#usize 2#u32)).isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def subtractState1 : mach.SelectionState :=
  ((Aeneas.Std.Option.ofResult (subtractEmit subtractState0 0#usize 2#u32)).get
    subtractEntryEmits).1

private theorem subtractFalseEmits :
    (Aeneas.Std.Option.ofResult (subtractEmit subtractState1 2#usize 1#u32)).isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def subtractState2 : mach.SelectionState :=
  ((Aeneas.Std.Option.ofResult (subtractEmit subtractState1 2#usize 1#u32)).get
    subtractFalseEmits).1

private theorem subtractTrueEmits :
    (Aeneas.Std.Option.ofResult
      (subtractEmit subtractState2 1#usize core.num.U32.MAX)).isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def subtractState3 : mach.SelectionState :=
  ((Aeneas.Std.Option.ofResult (subtractEmit subtractState2 1#usize core.num.U32.MAX)).get
    subtractTrueEmits).1

private theorem subtractEmit0 :
    subtractEmit subtractState0 0#usize 2#u32 = ok (subtractState1, .Ok true) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractEmit1 :
    subtractEmit subtractState1 2#usize 1#u32 = ok (subtractState2, .Ok true) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractEmit2 :
    subtractEmit subtractState2 1#usize core.num.U32.MAX = ok (subtractState3, .Ok true) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractState1Rows : subtractState1.in_cold = false ∧
    subtractState1.ops.val = subtractState0.ops.val ++
      [.Label 0#u32, .CmpRI 1#u8 0#i32, .Jcc .Ne 1#u32] := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem subtractState2Rows : subtractState2.in_cold = false ∧
    subtractState2.ops.val = subtractState1.ops.val ++
      [.Label 2#u32, .FrameExit 8#u32, .Ret] := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem subtractState3Rows : subtractState3.in_cold = false ∧
    subtractState3.ops.val = subtractState2.ops.val ++
      [.Label 1#u32, .AluRR .Sub 0#u8 2#u8, .FrameExit 8#u32, .Ret] := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private def subtractBlockInvariant (s : mach.SelectionState) (i : Usize) : Prop :=
  i = 0#usize ∧ s = subtractState0 ∨ i = 1#usize ∧ s = subtractState1 ∨
    i = 2#usize ∧ s = subtractState2 ∨ i = 3#usize ∧ s = subtractState3

private theorem subtractCast0 : UScalar.cast .U32 (0#usize : Usize) = 0#u32 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rfl

private theorem subtractCast1 : UScalar.cast .U32 (1#usize : Usize) = 1#u32 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rfl

private theorem subtractCast2 : UScalar.cast .U32 (2#usize : Usize) = 2#u32 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rfl

private theorem subtractIndexAdd (i j : Usize) (val : j.val = i.val + 1) (_inRange : i.val < 3 := by decide) :
    i + 1#usize = ok j := by
  have spec := UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  cases added : (i + 1#usize : Result Usize) with
  | ret x =>
    rw [added] at spec
    have out := (WP.spec_ok x).mp spec
    exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  | vis e f => rw [added] at spec; exact ((WP.spec_vis e f).mp spec).elim
  | div => rw [added] at spec; exact (WP.spec_div.mp spec).elim

private theorem subtractNext0 : mach.next_layout_block subtractOrder 0#usize = ok 2#u32 := by
  have inside : (1 : Nat) < subtractOrder.val.length := by decide
  have index := BeamcProofs.Sim.slice_index_ok' subtractOrder 1#usize 2#usize rfl
  simp [mach.next_layout_block, subtractIndexAdd 0#usize 1#usize rfl, bind_ok,
    inside, index, subtractCast2]

private theorem subtractNext1 : mach.next_layout_block subtractOrder 1#usize = ok 1#u32 := by
  have inside : (2 : Nat) < subtractOrder.val.length := by decide
  have index := BeamcProofs.Sim.slice_index_ok' subtractOrder 2#usize 1#usize rfl
  simp [mach.next_layout_block, subtractIndexAdd 1#usize 2#usize rfl, bind_ok,
    inside, index, subtractCast1]

private theorem subtractNext2 : mach.next_layout_block subtractOrder 2#usize = ok core.num.U32.MAX := by
  have stop : ¬ (3 : Nat) < subtractOrder.val.length := by decide
  simp [mach.next_layout_block, subtractIndexAdd 2#usize 3#usize rfl, bind_ok,
    stop]

private theorem subtractOrderedStep :
    OrderedBlockStep subtractProgram subtractFunc subtractBlockStart.nothrow subtractLive
      subtractOrder subtractSafepointRows subtractBlockInvariant := by
  intro state next i i' b nextBlock first last success inv within atIndex layout atFirst atLast run advance
  have consume : ∀ {priorState expectedState : mach.SelectionState} {j j' block nextIndex : Usize} {nextLabel : U32},
      Slice.index_usize subtractOrder j = ok block →
      mach.next_layout_block subtractOrder j = ok nextLabel →
      (j + 1#usize : Result Usize) = ok j' →
      (block + 1#usize : Result Usize) = ok nextIndex →
      Slice.index_usize subtractSafepointRows block = ok 0#u32 →
      Slice.index_usize subtractSafepointRows nextIndex = ok 0#u32 →
      subtractEmit priorState block nextLabel = ok (expectedState, .Ok true) →
      i = j → state = priorState → b = block ∧ nextBlock = nextLabel ∧ i' = j' ∧ next = expectedState := by
    intro priorState expectedState j j' block nextIndex nextLabel idx label step nextIdx safepoint endPoint emitted eqi eqs
    subst i
    subst state
    have eqb := Result.ok_injective (atIndex.symm.trans idx)
    have eql := Result.ok_injective (layout.symm.trans label)
    have eqj := Result.ok_injective (advance.symm.trans step)
    subst b
    have eqf := Result.ok_injective (atFirst.symm.trans safepoint)
    subst nextBlock
    subst first
    obtain ⟨endId, endInc, atEnd⟩ := atLast
    have eqEnd := Result.ok_injective (endInc.symm.trans nextIdx)
    subst endId
    have eqLast := Result.ok_injective (atEnd.symm.trans endPoint)
    subst last
    have eqOut := Result.ok_injective (run.symm.trans emitted)
    exact ⟨rfl, rfl, eqj, congrArg Prod.fst eqOut⟩
  rcases inv with ⟨hi, hs⟩ | ⟨hi, hs⟩ | ⟨hi, hs⟩ | ⟨hi, hs⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := consume
      (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl) subtractNext0
      (subtractIndexAdd 0#usize 1#usize rfl) (subtractIndexAdd 0#usize 1#usize rfl)
      (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl) (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl)
      subtractEmit0 hi hs
    refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), subtractState1Rows.1, [.CmpRI 1#u8 0#i32, .Jcc .Ne 1#u32], ?_⟩
    rw [hs, subtractCast0]
    simpa only [List.append_assoc, List.singleton_append] using subtractState1Rows.2
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := consume
      (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl) subtractNext1
      (subtractIndexAdd 1#usize 2#usize rfl) (subtractIndexAdd 2#usize 3#usize rfl)
      (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl) (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl)
      subtractEmit1 hi hs
    refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), subtractState2Rows.1, [.FrameExit 8#u32, .Ret], ?_⟩
    rw [hs, subtractCast2]
    simpa only [List.append_assoc, List.singleton_append] using subtractState2Rows.2
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := consume
      (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl) subtractNext2
      (subtractIndexAdd 2#usize 3#usize rfl) (subtractIndexAdd 1#usize 2#usize rfl)
      (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl) (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl)
      subtractEmit2 hi hs
    refine ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), subtractState3Rows.1, [.AluRR .Sub 0#u8 2#u8, .FrameExit 8#u32, .Ret], ?_⟩
    rw [hs, subtractCast1]
    simpa only [List.append_assoc, List.singleton_append] using subtractState3Rows.2
  · rw [hi] at within
    change (3#usize : Usize) < 3#usize at within
    exact (lt_irrefl _ within).elim

private def subtractLayoutVector : alloc.vec.Vec Usize :=
  alloc.vec.Vec.from subtractRawOrder (by simp [subtractRawOrder]; scalar_tac)

private def subtractElisionMarks : alloc.vec.Vec Bool :=
  alloc.vec.Vec.from [false, false, false] (by scalar_tac)

private theorem subtractResultOfSome {α : Type} {result : Result α} {value : α}
    (success : Aeneas.Std.Option.ofResult result = some value) : result = ok value := by
  cases result with
  | ret actual =>
    change some actual = some value at success
    cases Option.some.inj success
    rfl
  | vis error continuation => change none = some value at success; contradiction
  | div => change none = some value at success; contradiction

private theorem subtractLayoutRead :
    mach.block_layout subtractBlockStart.f subtractBlockStart.leaf_skip subtractBlockStart.elide_leaf =
      ok subtractLayoutVector := by
  apply subtractResultOfSome
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractMarksRead :
    alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) subtractBlockStart.f.blocks.len false =
      ok subtractElisionMarks := by
  apply subtractResultOfSome
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractPlanRead :
    mach.select_function_blocks_loop0 subtractPlan subtractBlockStart.leaf_skip subtractSafepointRows
      subtractFunc.id subtractFunc.mod_atom subtractFunc.fun_atom subtractFunc.arity subtractFunc.conv
      subtractFunc.param_types subtractFunc.ret_types subtractFunc.blocks subtractFunc.val_types
      subtractLayoutVector subtractElisionMarks 0#usize = ok (subtractPlan, subtractElisionMarks) := by
  apply subtractResultOfSome
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractFilterRead :
    mach.select_function_blocks_loop1 subtractLayoutVector subtractElisionMarks
      (alloc.vec.Vec.with_capacity Usize subtractLayoutVector.len) 0#usize = ok subtractLayoutVector := by
  apply subtractResultOfSome
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractLayoutResolved {filtered : Slice Usize} {entry : mach.SelectionState}
    (receipt : FunctionBlockLayout subtractBlockStart subtractSafepointRows filtered entry) :
    filtered = subtractOrder ∧ entry = subtractState0 := by
  obtain ⟨order, filteredVec, marks, elided, plan, horder, hmarks, hplan, hfilter, hentry, hfiltered⟩ := receipt
  have orderEq := Result.ok_injective (horder.symm.trans subtractLayoutRead)
  have marksEq := Result.ok_injective (hmarks.symm.trans subtractMarksRead)
  subst order
  subst marks
  have planMark := Result.ok_injective (hplan.symm.trans subtractPlanRead)
  have planEq : plan = subtractPlan := congrArg Prod.fst planMark
  have elidedEq : elided = subtractElisionMarks := congrArg Prod.snd planMark
  subst plan
  subst elided
  have filteredEq := Result.ok_injective (hfilter.symm.trans subtractFilterRead)
  subst filteredVec
  have entryEq := Result.ok_injective (hentry.symm.trans (show
    mach.Sel.into_state subtractBlockStart = ok subtractState0 from rfl))
  exact ⟨hfiltered.symm.trans rfl, entryEq⟩

private theorem subtractBlockIndex (b : Usize) (inside : b < subtractFunc.blocks.len) :
    b = 0#usize ∨ b = 1#usize ∨ b = 2#usize := by
  change b.val < 3 at inside
  rcases show b.val = 0 ∨ b.val = 1 ∨ b.val = 2 by omega with hb | hb | hb
  · exact Or.inl (UScalar.eq_of_val_eq hb)
  · exact Or.inr (Or.inl (UScalar.eq_of_val_eq hb))
  · exact Or.inr (Or.inr (UScalar.eq_of_val_eq hb))

private theorem subtractLayoutCoverage (b : Usize) (inside : b < subtractFunc.blocks.len) :
    ∃ j : Nat, subtractOrder.val[j]? = some b := by
  rcases subtractBlockIndex b inside with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩

private theorem subtractBlockLabels {label : U32} {pc : Nat}
    (atLabel : LabelAt subtractBlockCode label pc) :
    (pc = 3 ∧ label = 0#u32) ∨ (pc = 6 ∧ label = 2#u32) ∨ (pc = 9 ∧ label = 1#u32) := by
  have bound := BeamcProofs.Sim.getSome_lt atLabel
  change pc < 13 at bound
  interval_cases pc <;> simp [LabelAt, subtractBlockCode] at atLabel ⊢ <;>
    exact atLabel.symm

private theorem subtractBlockLabelsUnique (pc pc' : Nat) (label : U32)
    (atLabel : LabelAt subtractBlockCode label pc)
    (atLabel' : LabelAt subtractBlockCode label pc') : pc = pc' := by
  rcases subtractBlockLabels atLabel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases subtractBlockLabels atLabel' with ⟨rfl, tag⟩ | ⟨rfl, tag⟩ | ⟨rfl, tag⟩ <;>
    first | rfl | contradiction

private def subtractDestination (taken : Bool) : Usize :=
  if taken then 1#usize else 2#usize

private def subtractEdge (blk : ssa.SsaBlock) (taken : Bool) (dst : Usize) (after : Bool) :=
  blk = subtractEntry ∧ dst = subtractDestination taken ∧ after = taken

private def subtractRelated (left right : BitVec 64) (_ : Usize) (taken : Bool) (m : MState) : Prop :=
  taken = decide (m.regs 1 ≠ 0#64) ∧ m.regs 0 = left ∧ m.regs 2 = right

private theorem subtractDispatch {left right : BitVec 64} (taken : Bool) (m : MState)
    (initial : subtractRelated left right 0#usize taken m) (labelPC : m.pc = 3) :
    ∃ next, Star (machLTS subtractBlockCode) m [] next ∧
      subtractRelated left right (subtractDestination taken) taken next ∧
      LabelAt subtractBlockCode (UScalar.cast .U32 (subtractDestination taken)) next.pc := by
  let atCmp := m.adv
  let atBranch := (atCmp.setFlags (some (atCmp.regs 1, 0))).adv
  have labelStep : MachStep subtractBlockCode m atCmp :=
    MachStep.label (by rw [labelPC]; rfl)
  have compare : MachStep subtractBlockCode atCmp atBranch := by
    apply MachStep.cmpRI (a := 1#u8) (imm := 0#i32)
    · show subtractBlockCode[m.pc + 1]? = _
      rw [labelPC]
      rfl
    · unfold BeamcProofs.Sim.IsGpr
      decide
  have atJcc : subtractBlockCode[atBranch.pc]? = some (.Jcc .Ne 1#u32) := by
    show subtractBlockCode[m.pc + 1 + 1]? = _
    rw [labelPC]
    rfl
  have flags : atBranch.condition .Ne = some taken := by
    have takenIf := initial.1
    simp [atBranch, atCmp, MState.condition, MState.adv, MState.setFlags, cmpCond, takenIf]
  cases taken
  · have jump : MachStep subtractBlockCode atBranch atBranch.adv := MachStep.jccNot atJcc flags
    refine ⟨_, stepQuiet labelStep (stepQuiet compare (stepQuiet jump (.refl _))), initial, ?_⟩
    rw [show subtractDestination false = 2#usize from rfl, subtractCast2]
    show LabelAt subtractBlockCode 2#u32 (m.pc + 1 + 1 + 1)
    rw [labelPC]
    rfl
  · let dest := atBranch.goto 9
    have target : LabelAt subtractBlockCode 1#u32 9 := rfl
    have jump : MachStep subtractBlockCode atBranch dest := MachStep.jccTaken atJcc flags target
    refine ⟨dest, stepQuiet labelStep (stepQuiet compare (stepQuiet jump (.refl _))), initial, ?_⟩
    rw [show subtractDestination true = 1#usize from rfl, subtractCast1]
    exact target

private theorem subtractLocalStep {left right : BitVec 64}
    (src dst : Usize × Bool) (row : AlignedBlock subtractFunc subtractBlockCode src.1)
    (m : MState) (edge : subtractEdge row.selected.block src.2 dst.1 dst.2)
    (related : subtractRelated left right src.1 src.2 m) (pc : m.pc = row.selected.before.ops.val.length) :
    ∃ B, BlockRefinement row.selected.entry src.1 row.selected.block row.selected.after
      subtractBlockCode m B (fun _ next => subtractRelated left right dst.1 dst.2 next ∧
        LabelAt subtractBlockCode (UScalar.cast .U32 dst.1) next.pc) := by
  rcases edge with ⟨block, destination, nextTaken⟩
  have srcInside : src.1 < subtractFunc.blocks.len := by
    have read := BeamcProofs.Sim.getSome_lt row.selected.blockAt
    exact read
  have srcZero : src.1 = 0#usize := by
    have atRow := congrArg (Option.map ssa.SsaBlock.id) (row.selected.blockAt.trans (congrArg some block))
    rcases subtractBlockIndex _ srcInside with zero | one | two
    · exact zero
    · rw [one] at atRow
      have : some 1#u32 = some 0#u32 := atRow
      contradiction
    · rw [two] at atRow
      have : some 2#u32 = some 0#u32 := atRow
      contradiction
  have labelAt := row.entryAt
  rw [← pc, srcZero] at labelAt
  rw [subtractCast0] at labelAt
  have labelPC : m.pc = 3 := by
    rcases subtractBlockLabels labelAt with ⟨pos, _⟩ | ⟨_, tag⟩ | ⟨_, tag⟩
    · exact pos
    · exact (by decide : (0#u32 : U32) ≠ 2#u32) tag |>.elim
    · exact (by decide : (0#u32 : U32) ≠ 1#u32) tag |>.elim
  let B := fun (_ : mach.SelectionState) (k : Usize) (mid : MState) => k = 0#usize ∧ mid = m
  refine ⟨B, ?_⟩
  intro fk bound prelude inputs entry _ _ _ _
  refine ⟨⟨m, .refl _, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro state next k k' mid _ within _ _ _
    rw [block] at within
    change k.val < 0 at within
    omega
  · intro state k k' mid _ within _ _
    rw [block] at within
    change k.val < 0 at within
    omega
  · rintro mid termIn termOut k before ⟨_, same⟩ _ _ _ _
    subst before
    obtain ⟨after, trace, relatedNext, atLabel⟩ := subtractDispatch src.2 m related labelPC
    refine ⟨after, trace, ?_, ?_⟩
    · simpa only [destination, nextTaken] using relatedNext
    · rw [destination]
      exact atLabel

/-- Both source branch edges of the actual three-block function reach their
    corresponding labels in the production block stream. -/
theorem subtract_if_blocks_refine
    (m : MState) (entry : m.pc = 3) {out : mach.Sel}
    (run : mach.select_function_blocks subtractBlockStart subtractLive subtractSafepointRows 0#usize = ok (.Ok out))
    (code : out.ops.val = subtractBlockCode) :
    let taken := decide (m.regs 1 ≠ 0#64)
    (∀ b, b < subtractFunc.blocks.len → Nonempty (AlignedBlock subtractFunc out.ops.val b)) ∧
      ∃ target, Star (machLTS out.ops.val) m [] target ∧
        subtractRelated (m.regs 0) (m.regs 2) (subtractDestination taken) taken target ∧
        LabelAt out.ops.val (UScalar.cast .U32 (subtractDestination taken)) target.pc := by
  let taken := decide (m.regs 1 ≠ 0#64)
  have path : Relation.ReflTransGen (SourceBlockEdge subtractFunc subtractEdge)
      (0#usize, taken) (subtractDestination taken, taken) := by
    apply Relation.ReflTransGen.single
    exact ⟨subtractEntry, rfl, by cases taken <;> change _ < 3#usize <;> decide, rfl, rfl, rfl⟩
  refine select_function_blocks_refines run subtractBlockInvariant ?_ ?_ subtractEdge
    (subtractRelated (m.regs 0) (m.regs 2)) ?_ (first := (0#usize, taken)) (m := m) ?_ path
  · intro filtered initial receipt
    obtain ⟨rfl, rfl⟩ := subtractLayoutResolved receipt
    exact ⟨Or.inl ⟨rfl, rfl⟩, rfl, subtractOrderedStep, subtractLayoutCoverage⟩
  · rw [code]
    exact subtractBlockLabelsUnique
  · rw [code]
    exact fun src dst row before _ edge related atRow =>
      subtractLocalStep src dst row before edge related atRow
  · refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
    rw [subtractCast0, code, entry]
    rfl

/-- Starting at its selected entry block, the actual three-block function
    reaches the correct return sequence for both branch outcomes. -/
theorem subtract_if_blocks_return (m : MState) (entry : m.pc = 3) :
    ∃ (out : mach.Sel) (last : MState),
      mach.select_function_blocks subtractBlockStart subtractLive subtractSafepointRows 0#usize = ok (.Ok out) ∧
      (∀ b, b < subtractFunc.blocks.len → Nonempty (AlignedBlock subtractFunc out.ops.val b)) ∧
      Star (machLTS out.ops.val) m [] last ∧
      out.ops.val[last.pc]? = some (.FrameExit 8#u32) ∧
      out.ops.val[last.pc + 1]? = some .Ret ∧
      last.regs 0 = if m.regs 1 = 0#64 then m.regs 0 else m.regs 0 - m.regs 2 := by
  obtain ⟨selected, selectedAt, selectedCode⟩ :=
    (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp subtractBlockCodeRun
  cases selected with
  | Err err => cases Result.ok_injective selectedCode
  | Ok out =>
    have code : out.ops.val = subtractBlockCode := Option.some.inj (Result.ok_injective selectedCode)
    obtain ⟨aligned, atTarget, trace, related, labelAt⟩ :=
      subtract_if_blocks_refine m entry selectedAt code
    have trace' : Star (machLTS subtractBlockCode) m [] atTarget :=
      Eq.mp (congrArg (fun ops : List mach.MachOp => Star (machLTS ops) m [] atTarget) code) trace
    rw [code] at labelAt
    let returns (code : List mach.MachOp) (last : MState) :=
      Star (machLTS code) m [] last ∧
      code[last.pc]? = some (.FrameExit 8#u32) ∧ code[last.pc + 1]? = some .Ret ∧
      last.regs 0 = if m.regs 1 = 0#64 then m.regs 0 else m.regs 0 - m.regs 2
    have finish : ∃ last, returns subtractBlockCode last := by
      by_cases zero : m.regs 1 = 0#64
      · have target : LabelAt subtractBlockCode 2#u32 atTarget.pc := by
          simpa [zero, subtractDestination, subtractCast2] using labelAt
        have pc : atTarget.pc = 6 := by
          rcases subtractBlockLabels target with ⟨_, impossible⟩ | ⟨pc, _⟩ | ⟨_, impossible⟩
          · contradiction
          · exact pc
          · contradiction
        let last := atTarget.adv
        have labelStep : MachStep subtractBlockCode atTarget last := MachStep.label target
        refine ⟨last, trace'.trans (stepQuiet labelStep (.refl _)), ?_, ?_, ?_⟩
        · show subtractBlockCode[atTarget.pc + 1]? = _
          rw [pc]
          rfl
        · show subtractBlockCode[atTarget.pc + 1 + 1]? = _
          rw [pc]
          rfl
        · simpa [last, MState.adv, zero] using related.2.1
      · have target : LabelAt subtractBlockCode 1#u32 atTarget.pc := by
          simpa [zero, subtractDestination, subtractCast1] using labelAt
        have pc : atTarget.pc = 9 := by
          rcases subtractBlockLabels target with ⟨_, impossible⟩ | ⟨_, impossible⟩ | ⟨pc, _⟩
          · contradiction
          · contradiction
          · exact pc
        let body := atTarget.adv
        let last := ((body.set 0 (body.regs 0 - body.regs 2)).setFlags
          (some (body.regs 0, body.regs 2))).adv
        have labelStep : MachStep subtractBlockCode atTarget body := MachStep.label target
        have sub : MachStep subtractBlockCode body last := by
          apply MachStep.aluRR (op := .Sub) (d := 0#u8) (s := 2#u8)
          · show subtractBlockCode[atTarget.pc + 1]? = _
            rw [pc]
            rfl
          · unfold BeamcProofs.Sim.IsGpr
            decide
          · unfold BeamcProofs.Sim.IsGpr
            decide
        refine ⟨last, trace'.trans (stepQuiet labelStep (stepQuiet sub (.refl _))), ?_, ?_, ?_⟩
        · show subtractBlockCode[atTarget.pc + 1 + 1]? = _
          rw [pc]
          rfl
        · show subtractBlockCode[atTarget.pc + 1 + 1 + 1]? = _
          rw [pc]
          rfl
        · simp [last, body, MState.adv, MState.set, MState.setFlags, related.2.1, related.2.2, zero]
    obtain ⟨last, finished⟩ := finish
    exact ⟨out, last, selectedAt, aligned,
      Eq.mpr (congrArg (fun ops => returns ops last) code) finished⟩

private def subtractEntryStart : mach.Sel :=
  { subtractBlockStart with
    ops := alloc.vec.Vec.new _
    cold := alloc.vec.Vec.new _
    save_off := alloc.vec.Vec.from (List.replicate 64 (-1)#i32) (by simp; scalar_tac) }

private theorem subtractEntryInit :
    selectFunctionInit subtractProgram 0#usize .LinuxX86_64 subtractWitnesses
      (Slice.from [true] (by scalar_tac)) false =
      ok (subtractEntryStart, subtractLive, subtractSafepointRows, alloc.vec.Vec.new _) := by
  have low : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
      subtractProgram.functions 0#usize = ok ⟨subtractFunc, alloc.vec.Vec.new _⟩ :=
    BeamcProofs.Sim.vec_index_at _ _ _ rfl
  simp only [selectFunctionInit, low, bind_ok, subtractLiveRun, subtractWebsRun, allocateSubtract]
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private def subtractGrowCheck : List mach.MachOp :=
  stackGrowCheck mach.X86_REGS (-24)#i32 4#u32 5#u32

private def subtractGrowCold : List mach.MachOp :=
  [.Label 4#u32, .GrowStack 8#u32, .Jmp 5#u32]

private def subtractEntryLabelled : mach.Sel :=
  { subtractEntryStart with next_label := 4#u32 }

private def subtractEntryFast : mach.Sel :=
  { subtractEntryLabelled with propagate := 3#u32 }

private theorem subtractEntryLabel : mach.new_label subtractEntryStart = ok (3#u32, subtractEntryLabelled) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractEntryFastRun : mach.emit_entry_fast_return subtractEntryFast = ok subtractEntryFast := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractPrologueSucceeds :
    (Aeneas.Std.Option.ofResult (mach.emit_function_prologue subtractEntryStart)).isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def subtractPrologueResult :=
  (Aeneas.Std.Option.ofResult (mach.emit_function_prologue subtractEntryStart)).get subtractPrologueSucceeds

private def subtractPrologue : mach.Sel := subtractPrologueResult.2

private theorem subtractPrologueOK : subtractPrologueResult.1 = core.result.Result.Ok 0#usize := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractPrologueRun :
    mach.emit_function_prologue subtractEntryStart = ok (.Ok 0#usize, subtractPrologue) := by
  change mach.emit_function_prologue subtractEntryStart =
    ok (core.result.Result.Ok 0#usize, subtractPrologueResult.2)
  rw [← subtractPrologueOK]
  exact subtractResultOfSome (by simp [subtractPrologueResult])

private theorem subtractPrologueRows : subtractPrologue.ops.val =
    subtractGrowCheck ++ [.FrameEnter 8#u32, .MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8] := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private def subtractEntryBlockRun :=
  mach.select_function_blocks subtractPrologue subtractLive subtractSafepointRows 0#usize

private def subtractEntrySelectedOption : Option mach.Sel :=
  match Aeneas.Std.Option.ofResult subtractEntryBlockRun with
  | some (.Ok selected) => some selected
  | _ => none

private theorem subtractEntryBlockSucceeds : subtractEntrySelectedOption.isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def subtractEntrySelected : mach.Sel := subtractEntrySelectedOption.get subtractEntryBlockSucceeds

private theorem subtractEntrySelectRun :
    mach.select_function_blocks subtractPrologue subtractLive subtractSafepointRows 0#usize =
      ok (.Ok subtractEntrySelected) := by
  change subtractEntryBlockRun = _
  apply subtractResultOfSome
  have valid : subtractEntrySelectedOption = some subtractEntrySelected := by
    simp [subtractEntrySelected]
  unfold subtractEntrySelectedOption at valid
  split at valid
  · rename_i actual eq
    rw [Option.some.inj valid] at eq
    exact eq
  · contradiction

private theorem subtractEntryRawRows : subtractEntrySelected.ops.val =
    subtractGrowCheck ++ subtractBlockCode := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractEntryColdRows : subtractEntrySelected.cold.val = subtractGrowCold := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem subtractOmitStack :
    omitStackGrowth 8#u32 subtractEntrySelected.ops subtractEntrySelected.cold = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def subtractMergeRun :=
  mach.merge_function_ops 8#u32 0#usize subtractEntrySelected.ops subtractEntrySelected.cold

private theorem subtractMergeSucceeds : (Aeneas.Std.Option.ofResult subtractMergeRun).isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def subtractMerged :=
  (Aeneas.Std.Option.ofResult subtractMergeRun).get subtractMergeSucceeds

private theorem subtractMergedRun :
    mach.merge_function_ops 8#u32 0#usize subtractEntrySelected.ops subtractEntrySelected.cold =
      ok subtractMerged := by
  change subtractMergeRun = ok subtractMerged
  exact subtractResultOfSome (by simp [subtractMerged])

open BeamcProofs.Sim (effOp)
open BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects (applyMoveOps MoveExecutable)

private def subtractCopyOps : List mach.MachOp := [.MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8]

private def subtractNormalizedPrelude : List mach.MachOp := [.FrameEnter 8#u32] ++ subtractCopyOps

private def subtractBody := subtractBlockCode.drop 3

private theorem subtractBodyTargets : BodyTargets subtractBlockCode 3 := by
  intro pc k label inside jump hit
  have beforeEnd : pc < subtractBlockCode.length := by
    rcases jump with read | ⟨_, read⟩ <;> exact (List.getElem?_eq_some_iff.mp read).choose
  change pc < 13 at beforeEnd
  interval_cases pc <;> rcases jump with read | ⟨_, read⟩ <;>
    simp [subtractBlockCode] at read
  have labelAt : label = 1#u32 := read.2.symm
  rw [labelAt] at hit
  rcases subtractBlockLabels hit with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
  · contradiction
  · contradiction
  · decide

private theorem subtractRawTargets :
    BodyTargets subtractEntrySelected.ops.val subtractPrologue.ops.val.length := by
  rw [subtractEntryRawRows, subtractPrologueRows]
  have n : subtractGrowCheck.length = 5 := rfl
  intro pc k label inside jump hit
  have beforeEnd : pc < (subtractGrowCheck ++ subtractBlockCode).length := by
    rcases jump with read | ⟨_, read⟩ <;> exact (List.getElem?_eq_some_iff.mp read).choose
  change 8 ≤ pc at inside
  change pc < 18 at beforeEnd
  interval_cases pc <;> rcases jump with read | ⟨_, read⟩ <;>
    simp [subtractGrowCheck, stackGrowCheck, subtractBlockCode] at read
  have labelAt : label = 1#u32 := read.2.symm
  rw [labelAt] at hit
  have afterGrow : 5 ≤ k := by
    by_contra! early
    interval_cases k <;> simp [LabelAt, subtractGrowCheck, stackGrowCheck, subtractBlockCode] at hit
  rw [LabelAt, List.getElem?_append_right (by simpa only [n] using afterGrow)] at hit
  rcases subtractBlockLabels hit with ⟨_, h⟩ | ⟨_, h⟩ | ⟨nine, _⟩
  · contradiction
  · contradiction
  · change 8 ≤ k
    rw [n] at nine
    omega

private theorem subtractRawReturn (m : MState) (atBlock : m.pc = subtractPrologue.ops.val.length) :
    ∃ last, Star (machLTS subtractEntrySelected.ops.val) m [] last ∧
      subtractEntrySelected.ops.val[last.pc]? = some (.FrameExit 8#u32) ∧
      subtractEntrySelected.ops.val[last.pc + 1]? = some .Ret ∧
      last.regs 0 = if m.regs 1 = 0#64 then m.regs 0 else m.regs 0 - m.regs 2 := by
  let ready := m.goto 3
  obtain ⟨selected, last, selectedAt, _, trace, exitAt, retAt, value⟩ :=
    subtract_if_blocks_return ready rfl
  have writes := subtractBlockCodeRun
  change (do
    let selected ← mach.select_function_blocks subtractBlockStart subtractLive subtractSafepointRows 0#usize
    match selected with
    | .Ok out => ok (some out.ops.val)
    | .Err _ => ok none) = ok (some subtractBlockCode) at writes
  rw [selectedAt, bind_ok] at writes
  have code : selected.ops.val = subtractBlockCode := Option.some.inj (Result.ok_injective writes)
  rw [code] at trace exitAt retAt
  have oldRows : subtractBlockCode = subtractNormalizedPrelude ++ subtractBody := rfl
  have actualRows : subtractEntrySelected.ops.val = subtractPrologue.ops.val ++ subtractBody ++ [] := by
    rw [subtractEntryRawRows, subtractPrologueRows, List.append_nil, oldRows]
    rfl
  obtain ⟨steps, inBody⟩ := relocate_mach_trace oldRows actualRows subtractBodyTargets trace (by change 3 ≤ 3; decide)
  have same : relocatePC subtractNormalizedPrelude.length subtractPrologue.ops.val.length ready = m := by
    cases m
    simp [ready, relocatePC, MState.goto, subtractNormalizedPrelude, subtractCopyOps] at atBlock ⊢
    exact atBlock.symm
  rw [same] at steps
  refine ⟨relocatePC subtractNormalizedPrelude.length subtractPrologue.ops.val.length last,
    steps, merge_suffix_lookup oldRows actualRows inBody exitAt, ?_, value⟩
  have increment : last.pc + 1 - subtractNormalizedPrelude.length + subtractPrologue.ops.val.length =
      last.pc - subtractNormalizedPrelude.length + subtractPrologue.ops.val.length + 1 := by omega
  simpa only [relocatePC, MState.goto, increment] using
    merge_suffix_lookup oldRows actualRows (by omega : subtractNormalizedPrelude.length ≤ last.pc + 1) retAt

/-- The general entry theorem runs the actual three-block selection from the
    incoming argument registers through either return path. -/
theorem subtract_if_merged_from_entry (m : MState) (entry : m.pc = 0) :
    mach.emit_function_prologue subtractEntryStart = ok (.Ok 0#usize, subtractPrologue) ∧
    mach.select_function_blocks subtractPrologue subtractLive subtractSafepointRows 0#usize =
      ok (.Ok subtractEntrySelected) ∧
    mach.merge_function_ops 8#u32 0#usize subtractEntrySelected.ops subtractEntrySelected.cold =
      ok subtractMerged ∧
    ∃ last, Star (functionLTS .LinuxX86_64 4#u8 subtractMerged.val) m [] last ∧
      subtractMerged.val[last.pc]? = some (.FrameExit 8#u32) ∧
      subtractMerged.val[last.pc + 1]? = some .Ret ∧
      last.regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2 := by
  refine ⟨subtractPrologueRun, subtractEntrySelectRun, subtractMergedRun, ?_⟩
  have rows : subtractPrologue.ops.val = subtractEntryFast.ops.val ++ subtractGrowCheck ++
      [.FrameEnter subtractEntryStart.frame] ++ subtractCopyOps := subtractPrologueRows
  have hotRows : subtractEntrySelected.ops.val = subtractPrologue.ops.val ++ subtractBody := by
    rw [subtractEntryRawRows, subtractPrologueRows]
    rfl
  have coldSize : 3 ≤ subtractEntrySelected.cold.val.length := by rw [subtractEntryColdRows]; decide
  have copies : ∀ op ∈ subtractCopyOps, MoveExecutable op := by
    intro op member
    simp [subtractCopyOps] at member
    rcases member with rfl | rfl <;>
      exact ⟨Or.inl (by unfold BeamcProofs.Sim.IsGpr; decide),
        Or.inl (by unfold BeamcProofs.Sim.IsGpr; decide)⟩
  have stackReg : subtractEntryStart.ri.sp = 4#u8 := by
    simp [subtractEntryStart, subtractBlockStart, answerBlockSel, mach.X86_REGS]
  rw [← stackReg]
  change ∃ last, Star (functionLTS subtractEntryStart.target subtractEntryStart.ri.sp subtractMerged.val)
    m [] last ∧ subtractMerged.val[last.pc]? = some (.FrameExit 8#u32) ∧
    subtractMerged.val[last.pc + 1]? = some .Ret ∧
    last.regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2
  refine select_function_entry_refines (Q := fun state =>
    state.regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2)
    (returnFrame := 8#u32) subtractEntryLabel subtractEntryFastRun rfl subtractPrologueRun
    subtractEntrySelectRun subtractMergedRun subtractOmitStack rows
    (by rw [mach.MAX_FRAME_BYTES]; decide) rfl coldSize hotRows
    subtractRawTargets entry trivial copies ?_ ?_
  · intro ready readyPC initial _
    obtain ⟨last, trace, exitAt, retAt, value⟩ := subtractRawReturn ready readyPC
    have registers := congrArg MState.regs initial
    change ready.regs = _ at registers
    refine ⟨last, trace, exitAt, retAt, ?_⟩
    rw [value, registers]
    simp [subtractEntryStart, subtractBlockStart, answerBlockSel, mach.X86_REGS,
      fragmentState, subtractEntryFast, subtractEntryLabelled, frameEffect, subtractCopyOps,
      applyMoveOps, effOp, MState.goto, MState.adv, MState.set, MState.setFlags]
  · intro state a b related
    exact related

private theorem subtractMergedRows : subtractMerged.val = subtractBlockCode := by
  have start : (0#usize).val + 5 ≤ subtractEntrySelected.ops.val.length := by
    rw [subtractEntryRawRows]
    decide
  have cold : 3 ≤ subtractEntrySelected.cold.val.length := by
    rw [subtractEntryColdRows]
    decide
  obtain ⟨trim, test, rows⟩ := merge_function_ops_rows start cold subtractMergedRun
  rw [subtractOmitStack] at test
  cases Result.ok_injective test
  rw [rows, subtractEntryRawRows, subtractEntryColdRows]
  rfl

private def subtractFinalPC (pc : Nat) : Nat :=
  [0, 1, 2, 3, 3, 4, 5, 5, 6, 8, 9, 10, 11, 12][pc]?.getD 13

private theorem subtractFinalLayout : FinalLayout subtractMerged.val subtractMach.ops.val subtractFinalPC := by
  rw [subtractMergedRows]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro pc op read
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    change pc < 13 at inside
    interval_cases pc <;>
      simp only [subtractBlockCode, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at read <;> subst op <;>
      first | exact .keep rfl rfl | exact .omitLabel rfl | exact .stop rfl
  · intro pc k cc label read hit
    have inside : pc < subtractBlockCode.length := (List.getElem?_eq_some_iff.mp read).choose
    change pc < 13 at inside
    interval_cases pc <;> simp [subtractBlockCode] at read
    have labelAt : label = 1#u32 := read.2.symm
    subst label
    rcases subtractBlockLabels hit with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
    · contradiction
    · contradiction
    · rfl
  · intro pc label jump
    have inside := (List.getElem?_eq_some_iff.mp jump).choose
    change pc < 13 at inside
    interval_cases pc <;> simp [subtractBlockCode] at jump

/-- The final, peepholed production function starts at PC zero and reaches
    either of its physical return sequences with the source-level result. -/
theorem subtract_if_selected_from_entry (m : MState) (entry : m.pc = 0) :
    mach.select_function subtractProgram 0#usize .LinuxX86_64 subtractWitnesses
      (Slice.from [true] (by scalar_tac)) false = ok (.Ok subtractMach) ∧
    ∃ last, Star (functionLTS .LinuxX86_64 4#u8 subtractMach.ops.val) m [] last ∧
      subtractMach.ops.val[last.pc]? = some (.FrameExit 8#u32) ∧
      subtractMach.ops.val[last.pc + 1]? = some .Ret ∧
      last.regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2 := by
  have regInfo : mach.reg_info .LinuxX86_64 = ok mach.X86_REGS := by rfl
  have stackReg : mach.X86_REGS.sp = 4#u8 := by simp [mach.X86_REGS]
  refine ⟨select_subtract_if, ?_⟩
  rw [← stackReg]
  have frameSize : subtractMach.frame_size = 8#u32 := rfl
  rw [← frameSize]
  apply select_function_final_refines entry select_subtract_if regInfo
    (Q := fun regs _ => regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2)
  intro s prologue selected grow count live offsets merged mapped init _ _ _ _ _ _ prologueRun
    blocksRun mergeRun n _
  have initAt := Prod.mk.inj (Result.ok_injective (init.symm.trans subtractEntryInit))
  have inputsAt := Prod.mk.inj initAt.2
  have metadataAt := Prod.mk.inj inputsAt.2
  rw [initAt.1] at prologueRun mergeRun ⊢
  rw [inputsAt.1, metadataAt.1] at blocksRun
  rw [metadataAt.2] at n
  have countAt : count = 0#usize := n.symm
  have prologueAt := Prod.mk.inj (Result.ok_injective (prologueRun.symm.trans subtractPrologueRun))
  have growAt := core.result.Result.Ok.inj prologueAt.1
  rw [prologueAt.2, countAt] at blocksRun
  have selectedAt := core.result.Result.Ok.inj (Result.ok_injective (blocksRun.symm.trans subtractEntrySelectRun))
  rw [growAt, selectedAt] at mergeRun
  have mergedAt := Result.ok_injective (mergeRun.symm.trans subtractMergedRun)
  rw [mergedAt]
  obtain ⟨_, _, _, last, trace, exitAt, retAt, value⟩ := subtract_if_merged_from_entry m entry
  have targetAt : subtractEntryStart.target = .LinuxX86_64 := rfl
  have spAt : subtractEntryStart.ri.sp = 4#u8 := stackReg
  refine ⟨subtractFinalPC, last, subtractFinalLayout, ?_, exitAt, retAt, value⟩
  rw [targetAt, spAt]
  exact trace

end

open BeamcProofs.Sim (MState MachStep LabelAt machLTS cmpCond aluVal aluFlags effOp)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects (applyMoveOps MoveExecutable)

section

private def fixtureVec (xs : List α) (bound : xs.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α := alloc.vec.Vec.from xs bound

private def fixtureState (types resultTypes : List ssa.ValType) (ins : ssa.SsaInstr)
    (typesBound : types.length ≤ Usize.max) (resultsBound : resultTypes.length ≤ Usize.max) :
    mach.Sel :=
  let body := { block with
    params := fixtureVec [0#u32, 1#u32]
    instrs := fixtureVec [ins]
    term := .Return (fixtureVec [2#u32]) }
  { answerBlockSel with
    f := { func with
      arity := 2#u16
      param_types := fixtureVec (types.take 2) (by
        rw [List.length_take]
        exact (Nat.min_le_right _ _).trans typesBound)
      blocks := fixtureVec [body]
      val_types := fixtureVec types typesBound
      ret_types := fixtureVec resultTypes resultsBound }
    ops := fixtureVec []
    locs := fixtureVec [some (.Reg 6#u8), some (.Reg 2#u8), some (.Reg 0#u8)]
    plan := { answerBlockSel.plan with
      consts := fixtureVec [none, none, none]
      skip_def := fixtureVec [false, false, false]
      raw_pos := fixtureVec [false, false, false] } }

private def fixtureRows (s : mach.Sel) (rows : List mach.MachOp)
    (bound : rows.length ≤ Usize.max := by scalar_tac) : mach.Sel :=
  { s with ops := fixtureVec rows bound }

local macro "fixture_run" : tactic =>
  `(tactic| (rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;>
    first | rfl | ((conv_rhs => cbv) <;> rfl)))

private def cmpFixture :=
  fixtureState [.I64, .I64, .Bool] [.Bool] (.CmpEq 2#u32 0#u32 1#u32) (by scalar_tac) (by scalar_tac)

private def cmpFixtureOps : List mach.MachOp :=
  [.CmpRR 6#u8 2#u8, .SetCC .Eq 10#u8, .MovRR 0#u8 10#u8]

/-- A selected scalar equality writes the Boolean of its two input words. -/
theorem select_cmp_fixture (m : MState) (entry : m.pc = 0) :
    ∃ out, mach.sel_instr cmpFixture (.CmpEq 2#u32 0#u32 1#u32) = ok (.Ok (), out) ∧
      out.ops.val = cmpFixtureOps ∧ out.in_cold = false ∧
      Star (machLTS out.ops.val) m [] (fragmentState m cmpFixtureOps) ∧
      (fragmentState m cmpFixtureOps).pc = 3 ∧
      (fragmentState m cmpFixtureOps).regs 0 = Sim.boolWord (decide (m.regs 6 = m.regs 2)) := by
  let flags := fixtureRows cmpFixture [.CmpRR 6#u8 2#u8]
  let tested := fixtureRows cmpFixture [.CmpRR 6#u8 2#u8, .SetCC .Eq 10#u8]
  let out := fixtureRows cmpFixture cmpFixtureOps (by unfold cmpFixtureOps; scalar_tac)
  have selected := sel_instr_cmp_eq_i64 (s := cmpFixture) (leftRead := cmpFixture) (read := cmpFixture)
    (flags := flags) (tested := tested) (out := out) (dst := 2#u32) (lhs := 0#u32) (rhs := 1#u32)
    (a := 6#u8) (b := 2#u8) (place := .Reg 0#u8)
    (by fixture_run) (by fixture_run) (by fixture_run) (by fixture_run)
    (by fixture_run) (by fixture_run) (by dsimp only [flags]; fixture_run) (by dsimp only [flags, tested]; fixture_run)
    (by fixture_run) (by fixture_run) (by dsimp only [tested, out]; fixture_run) rfl
  change mach.sel_instr cmpFixture (.CmpEq 2#u32 0#u32 1#u32) = ok (.Ok (), out) ∧ _ at selected
  obtain ⟨run, _, mode, execute⟩ := selected
  have putRows : [.CmpRR 6#u8 2#u8, .SetCC .Eq cmpFixture.ri.s0] ++
      putOps (.Reg 0#u8) tested.ri.sp cmpFixture.ri.s0 = cmpFixtureOps := by
    simp [cmpFixture, fixtureState, answerBlockSel, mach.X86_REGS, cmpFixtureOps, putOps, registerCopyOps]
  rw [putRows] at execute
  have valid : FragmentFallsThrough m cmpFixtureOps := by
    simp [cmpFixtureOps, FragmentFallsThrough, FallsThrough, Sim.IsGpr, effOp,
      Sim.effCmp, MState.adv, MState.setFlags, MState.condition, cmpCond]
  obtain ⟨trace, pc⟩ := execute m entry valid
  refine ⟨out, run, rfl, mode, trace, pc, ?_⟩
  simp [cmpFixtureOps, fragmentState, effOp, Sim.effCmp, MState.adv, MState.setFlags,
    MState.set, MState.condition, cmpCond]

private def tupleElems : alloc.vec.Vec ssa.ValId := fixtureVec [0#u32, 1#u32]

private def tupleFixture :=
  fixtureState [.Term, .Term, .Term] [.Term] (.MakeTuple 2#u32 tupleElems false)
    (by scalar_tac) (by scalar_tac)

private def tupleElementOps : List mach.MachOp := [.Store 6#u8 13#u8 8#i32, .Store 2#u8 13#u8 16#i32]

private def tupleFixtureOps : List mach.MachOp :=
  tupleElementOps ++ [.MovRI 10#u8 128#u64, .Store 10#u8 13#u8 0#i32, .Lea 0#u8 13#u8 2#i32,
    .AluRI .Add 13#u8 24#i32]

/-- A two-element tuple stores the header and both words at the old cursor,
    returns its boxed address, and moves the cursor over the allocation. -/
theorem select_tuple_fixture (m : MState) (entry : m.pc = 0) :
    ∃ out, mach.sel_instr tupleFixture (.MakeTuple 2#u32 tupleElems false) = ok (.Ok (), out) ∧
      out.ops.val = tupleFixtureOps ∧ out.in_cold = false ∧
      Star (machLTS out.ops.val) m [] (fragmentState m tupleFixtureOps) ∧
      (fragmentState m tupleFixtureOps).pc = 6 ∧
      (fragmentState m tupleFixtureOps).regs 0 = m.regs 13 + 2#64 ∧
      (fragmentState m tupleFixtureOps).regs 13 = m.regs 13 + 24#64 ∧
      (fragmentState m tupleFixtureOps).mem =
        ((m.mem.write64 (m.regs 13 + 8#64) (m.regs 6)).write64 (m.regs 13 + 16#64) (m.regs 2)).write64
          (m.regs 13) 128#64 := by
  let elements := fixtureRows tupleFixture tupleElementOps (by unfold tupleElementOps; scalar_tac)
  let loaded := fixtureRows tupleFixture (tupleElementOps ++ [.MovRI 10#u8 128#u64])
    (by simp [tupleElementOps]; scalar_tac)
  let stored := fixtureRows tupleFixture
    (tupleElementOps ++ [.MovRI 10#u8 128#u64, .Store 10#u8 13#u8 0#i32])
    (by simp [tupleElementOps]; scalar_tac)
  let tagged := fixtureRows tupleFixture
    (tupleElementOps ++ [.MovRI 10#u8 128#u64, .Store 10#u8 13#u8 0#i32, .Lea 0#u8 13#u8 2#i32])
    (by simp [tupleElementOps]; scalar_tac)
  let out := fixtureRows tupleFixture tupleFixtureOps (by simp [tupleFixtureOps, tupleElementOps]; scalar_tac)
  obtain ⟨run, _, mode, execute⟩ := sel_instr_make_tuple_heap (s := tupleFixture) (dst := 2#u32)
    (elems := tupleElems) (elements := elements) (headerReg := loaded) (headerStored := stored)
    (tagged := tagged) (bumped := out) (out := out) (elementOps := tupleElementOps)
    (headerKind := 0#u64) (header := 128#u64) (words := 3#i32) (bytes := 24#i32) (result := 0#u8)
    (place := .Reg 0#u8)
    (by fixture_run) (by fixture_run) (by dsimp only [elements]; fixture_run) rfl rfl
    (by fixture_run) (by fixture_run) (by dsimp only [elements, loaded]; fixture_run)
    (by dsimp only [loaded, stored]; fixture_run) (by fixture_run)
    (by dsimp only [stored, tagged]; fixture_run) (by fixture_run) (by fixture_run)
    (by dsimp only [tagged, out]; fixture_run) (by fixture_run) (by dsimp only [out]; fixture_run)
  have move : putOps (.Reg 0#u8) out.ri.sp 0#u8 = [] := by simp [putOps, registerCopyOps]
  rw [move, List.append_nil] at execute
  simp only [tupleFixture, fixtureState, answerBlockSel, mach.X86_REGS] at execute
  have valid : FragmentFallsThrough m tupleFixtureOps := by
    simp [tupleFixtureOps, tupleElementOps, FragmentFallsThrough, FallsThrough, Sim.IsGpr]
  obtain ⟨trace, pc⟩ := execute m (by exact entry) valid
  refine ⟨out, run, rfl, mode, trace, pc, ?_⟩
  simp [tupleFixtureOps, tupleElementOps, fragmentState, effOp, Sim.effAluRI, Sim.effAluRI3, Sim.aluVal,
    MState.adv, MState.set, MState.setFlags, MState.addr, MState.store64]

private def fixtureArg : alloc.vec.Vec ssa.ValId := fixtureVec [0#u32]

private def jumpFixture : mach.Sel :=
  let before := { block with params := fixtureArg, instrs := fixtureVec [], term := .Jump 1#u32 fixtureArg }
  let after := { block with
    id := 1#u32
    params := fixtureVec [2#u32]
    instrs := fixtureVec []
    term := .Return (fixtureVec [2#u32]) }
  { cmpFixture with f := { cmpFixture.f with
      arity := 1#u16
      param_types := fixtureVec [.I64]
      blocks := fixtureVec [before, after]
      val_types := fixtureVec [.I64, .I64, .I64]
      ret_types := fixtureVec [.I64] } }

private def jumpMoved := fixtureRows jumpFixture [.MovRR 0#u8 6#u8]

private def jumpSelected := fixtureRows jumpFixture [.MovRR 0#u8 6#u8, .Jmp 1#u32]

private def jumpCode : Slice mach.MachOp :=
  Slice.from [.MovRR 0#u8 6#u8, .Jmp 1#u32, .Label 1#u32] (by scalar_tac)

/-- The next physical label allows a real selected jump to disappear while
    the selected edge-parameter move remains in the output buffer. -/
theorem select_jump_fixture :
    mach.sel_term jumpFixture (.Jump 1#u32 fixtureArg) = ok (.Ok (), jumpSelected) ∧
      mach.peephole.elide_fallthrough_jmps_loop.body jumpCode jumpMoved.ops 1#usize =
        ok (.cont (jumpMoved.ops, 2#usize)) := by
  have moves : mach.edge_moves jumpFixture 1#u32 fixtureArg.deref = ok (.Ok (), jumpMoved) := by
    fixture_run
  have selected : mach.sel_term jumpFixture (.Jump 1#u32 fixtureArg) = ok (.Ok (), jumpSelected) := by
    rw [sel_term_jump moves]
    fixture_run
  exact ⟨selected, selected_jump_elision (tail := []) moves selected rfl rfl rfl (by fixture_run)⟩

private def callResults : alloc.vec.Vec ssa.ValId := fixtureVec [1#u32]

private def callInstr : ssa.SsaInstr := .CallDirect callResults 1#u32 fixtureArg none

private def callCallee : lower_rt.LowFunction :=
  let body := { block with
    params := fixtureArg
    instrs := fixtureVec [.RedsCheck 1#u32]
    term := .Return fixtureArg }
  ⟨{ func with
      id := 1#u32
      fun_atom := 2#u32
      arity := 1#u16
      conv := .UnboxedWorker
      param_types := fixtureVec [.I64]
      ret_types := fixtureVec [.I64]
      val_types := fixtureVec [.I64]
      blocks := fixtureVec [body] }, fixtureVec []⟩

private def callFixture : mach.Sel :=
  let start := fixtureState [.I64, .I64, .I64] [.I64] callInstr (by scalar_tac) (by scalar_tac)
  let body := { block with
    params := fixtureArg
    instrs := fixtureVec [callInstr]
    term := .Return callResults }
  let caller := { start.f with
    arity := 1#u16
    conv := .UnboxedWorker
    param_types := fixtureVec [.I64]
    blocks := fixtureVec [body] }
  { start with
    prog := { answerProgram with
      atom_table := fixtureVec ["m", "caller", "callee"]
      functions := fixtureVec [⟨caller, fixtureVec []⟩, callCallee] }
    f := caller
    nothrow := Slice.from [true, true] (by scalar_tac) }

private def calledFixture :=
  { fixtureRows callFixture [.MovRR 7#u8 6#u8, .CallFunc 1#u32 0#u32] with sp_next := 1#u32 }

private def callFixtureOps : List mach.MachOp :=
  [.MovRR 7#u8 6#u8, .CallFunc 1#u32 0#u32, .MovRR 2#u8 0#u8]

private def callFixtureOut :=
  { fixtureRows callFixture callFixtureOps (by unfold callFixtureOps; scalar_tac) with sp_next := 1#u32 }

open Sim.SsaToMach.MachLowerMoveEffects
open Sim.SsaToMach.MachLowerMoveValues (BatchLayout)

private def fixtureMoveRegs : mach.MoveRegs := ⟨4#u8, 15#u8, 10#u8, 11#u8⟩

private def fixtureBases (m : MState) : MoveBases :=
  ⟨m.regs 4, m.regs 15, m.mem.read64 (m.regs 15 + 232#64)⟩

private theorem fixtureRegisterLayout (base : MoveBases) (src dst : U8)
    (source : src.val ≠ 10 ∧ src.val ≠ 11) (destination : dst.val ≠ 10 ∧ dst.val ≠ 11)
    (reserved : 4 ≠ dst.val ∧ 15 ≠ dst.val) (distinct : src.val ≠ dst.val) :
    BatchLayout fixtureMoveRegs base [.Reg src] [.Reg dst] := by
  constructor
  · rfl
  · simp
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · intro loc member
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact source
    · exact destination
  · intro loc member
    simp only [fixtureMoveRegs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl
    · exact ⟨reserved.1, reserved.2, trivial⟩
    · simp [CellsDisjoint, cellOf, fixtureMoveRegs]
  · intro loc member target dest different
    simp only [fixtureMoveRegs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at member dest
    rcases member with rfl | rfl | rfl <;> rcases dest with rfl | rfl
    · exact distinct
    · exact source.2
    · exact (different rfl).elim
    · exact destination.2
    · exact Ne.symm destination.2
    · exact (different rfl).elim
  · simp [IsExtra]

private def fixtureArgABI : alloc.vec.Vec mach.MLoc := fixtureVec [.Reg 7#u8]
private def fixtureArgSrc : alloc.vec.Vec mach.MLoc := fixtureVec [.Reg 6#u8]
private def fixtureResultABI : alloc.vec.Vec mach.MLoc := fixtureVec [.Reg 0#u8]
private def fixtureResultDest : alloc.vec.Vec mach.MLoc := fixtureVec [.Reg 2#u8]

private theorem fixtureCallArgs :
    MaterializedMoves callFixture fixtureArg.deref fixtureArgABI.deref fixtureMoveRegs
      fixtureArgSrc fixtureArgABI := by
  constructor <;> fixture_run

private def callMoved := fixtureRows callFixture [.MovRR 7#u8 6#u8]
private def callNumbered := { callMoved with sp_next := 1#u32 }

private theorem fixtureArgExecutable {op : mach.MachOp}
    (member : op ∈ ([.MovRR 7#u8 6#u8] : List mach.MachOp)) : MoveExecutable op := by
  obtain rfl := List.mem_singleton.mp member
  simp [MoveExecutable, Sim.IsGpr]

/-- The selected call puts the argument in r7 and, after the call boundary,
    copies the ABI result from r0 into the caller's destination r2. -/
theorem select_call_fixture (m resumed : MState) (atEntry : m.pc = 0) (atResume : resumed.pc = 2) :
    mach.sel_instr callFixture callInstr = ok (.Ok (), callFixtureOut) ∧
      callFixtureOut.ops.val = callFixtureOps ∧
      let dispatch := (m.set 7 (m.regs 6)).adv
      Star (machLTS callFixtureOut.ops.val) m [] dispatch ∧ dispatch.regs 7 = m.regs 6 ∧
      callFixtureOut.ops.val[dispatch.pc]? = some (.CallFunc 1#u32 0#u32) ∧
      ∃ last, Star (machLTS callFixtureOut.ops.val) resumed [] last ∧ last.pc = 3 ∧
        last.regs 2 = resumed.regs 0 := by
  obtain ⟨argOps, resultOps, chosen, rows, _, _, executed⟩ :=
    sel_instr_call_direct_scalar (s := callFixture) (m := m) (target := 1#u32)
      (args := fixtureArg) (dsts := callResults) (exc := none) (callee := callCallee)
      (incoming := fixtureArgABI) (resultABI := fixtureResultABI) (destinations := fixtureResultDest)
      (point := 0#u32) (moved := callMoved) (numbered := callNumbered) (called := calledFixture)
      (out := callFixtureOut) (regs := fixtureMoveRegs) (returnRegs := fixtureMoveRegs)
      (base := fixtureBases m) (returnBase := fixtureBases resumed)
      (by decide) (by fixture_run) (by fixture_run) (by fixture_run) (by fixture_run)
      (by fixture_run) (by fixture_run) fixtureCallArgs rfl
      (fixtureRegisterLayout _ 6#u8 7#u8 (by decide) (by decide) (by decide) (by decide))
      ⟨rfl, rfl, rfl⟩ (by fixture_run) (by fixture_run) (by fixture_run)
      ⟨0#u8, by fixture_run⟩ (by fixture_run) (by fixture_run) (by fixture_run) (by fixture_run)
      (fixtureRegisterLayout _ 0#u8 2#u8 (by decide) (by decide) (by decide) (by decide))
      atEntry (fun _ => fixtureArgExecutable)
  obtain ⟨trace, atCall, returned⟩ := executed
  simp only [MState.goto, show callFixture.ops.val = [] from rfl,
    show callFixtureOut.ops.val = callFixtureOps from rfl, List.length_nil, Nat.zero_add] at atCall
  have size : argOps.length < 3 := BeamcProofs.Sim.getSome_lt atCall
  have lenOne : argOps.length = 1 := by
    generalize argOps.length = n at atCall size ⊢
    interval_cases n <;> simp [callFixtureOps] at atCall ⊢
  obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp lenOne
  change callFixtureOps = [arg] ++ [.CallFunc 1#u32 0#u32] ++ resultOps at rows
  have parts : mach.MachOp.MovRR 7#u8 6#u8 = arg ∧ [mach.MachOp.MovRR 2#u8 0#u8] = resultOps := by
    simpa [callFixtureOps] using rows
  obtain ⟨rfl, rfl⟩ := parts
  obtain ⟨after, pc, assigned⟩ := returned resumed atResume ⟨rfl, rfl, rfl⟩ (by
    intro op member
    obtain rfl := List.mem_singleton.mp member
    simp [MoveExecutable, Sim.IsGpr])
  let last := (applyMoveOps resumed [.MovRR 2#u8 0#u8]).goto 3
  have dispatchEq : (applyMoveOps m [.MovRR 7#u8 6#u8]).goto 1 =
      (m.set 7 (m.regs 6)).adv := by
    simp [applyMoveOps, effOp, MState.goto, MState.adv, MState.set, atEntry]
  have traceAt : Star (machLTS callFixtureOut.ops.val) m []
      ((applyMoveOps m [.MovRR 7#u8 6#u8]).goto 1) := trace
  have dispatchTrace : Star (machLTS callFixtureOut.ops.val) m [] ((m.set 7 (m.regs 6)).adv) :=
    dispatchEq ▸ traceAt
  refine ⟨chosen, rfl, dispatchTrace, by simp [MState.adv, MState.set], ?_,
    last, after, pc, assigned 0 (.Reg 0#u8) (.Reg 2#u8) rfl rfl⟩
  change callFixtureOps[m.pc + 1]? = _
  rw [atEntry]
  exact atCall


private def tailFirst : ssa.SsaBlock :=
  { block with
    params := fixtureArg
    instrs := fixtureVec [.RedsCheck 1#u32]
    term := .TailCallDirect 1#u32 fixtureArg }

private def tailFixture : mach.Sel :=
  let caller := { callFixture.f with blocks := fixtureVec [tailFirst] }
  { callFixture with
    f := caller
    prog := { callFixture.prog with functions := fixtureVec [⟨caller, fixtureVec []⟩, callCallee] } }

/-- The non-self tail call lowers even though its own entry starts with a
    reductions check. The selected transfer follows the frame exit. -/
theorem select_tail_call_fixture :
    let rows : List mach.MachOp :=
      [.MovRR 7#u8 6#u8, .FrameExit 8#u32, .TailJmpFunc 1#u32]
    ∃ out, mach.sel_term tailFixture (.TailCallDirect 1#u32 fixtureArg) = ok (.Ok (), out) ∧
      out.ops.val = rows ∧ out.in_cold = false := by
  let start : MState := ⟨0, fun _ => 0, none, fun _ => 0, none⟩
  let moved := fixtureRows tailFixture [.MovRR 7#u8 6#u8]
  let departed := fixtureRows tailFixture [.MovRR 7#u8 6#u8, .FrameExit 8#u32]
  let out := fixtureRows tailFixture [.MovRR 7#u8 6#u8, .FrameExit 8#u32, .TailJmpFunc 1#u32]
  have tailMoves : MaterializedMoves tailFixture fixtureArg.deref fixtureArgABI.deref
      fixtureMoveRegs fixtureArgSrc fixtureArgABI := by
    constructor <;> fixture_run
  obtain ⟨_, selected, _, mode, _, _⟩ := sel_term_tail_call_direct
    (s := tailFixture) (target := 1#u32) (args := fixtureArg) (first := tailFirst)
    (callee := callCallee) (incoming := fixtureArgABI) (srcs := fixtureArgSrc) (placed := fixtureArgABI)
    (regs := fixtureMoveRegs) (m := start) (base := fixtureBases start)
    (moved := moved) (departed := departed) (out := out)
    (by decide) (by decide) (by fixture_run) (by fixture_run) (by fixture_run) (by fixture_run)
    (by fixture_run) tailMoves rfl
    (fixtureRegisterLayout _ 6#u8 7#u8 (by decide) (by decide) (by decide) (by decide))
    ⟨rfl, rfl, rfl⟩ (by dsimp only [moved]; fixture_run)
    (by dsimp only [moved, departed]; fixture_run) (by dsimp only [departed, out]; fixture_run)
    (by rw [mach.MAX_FRAME_BYTES]; decide) rfl (fun _ => fixtureArgExecutable)
  exact ⟨out, selected, rfl, mode⟩

private def redsFixture : mach.Sel :=
  { fixtureState [.I64, .I64, .I64] [.I64] (.RedsCheck 1#u32) (by scalar_tac) (by scalar_tac) with
    det := ⟨1#usize, fixtureVec [0#u32, 0#u32], fixtureVec [], fixtureVec [0#u32, 0#u32], fixtureVec [],
      fixtureVec [0#u32, 0#u32], fixtureVec []⟩ }

private def redsFixtureOption : Option mach.Sel :=
  match Aeneas.Std.Option.ofResult (mach.sel_instr redsFixture (.RedsCheck 1#u32)) with
  | some (.Ok (), out) => some out
  | _ => none

private theorem redsFixtureSucceeds : redsFixtureOption.isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def redsFixtureOut := redsFixtureOption.get redsFixtureSucceeds

private theorem redsFixtureRun : mach.sel_instr redsFixture (.RedsCheck 1#u32) = ok (.Ok (), redsFixtureOut) := by
  apply subtractResultOfSome
  have ready : redsFixtureOption = some redsFixtureOut := by simp [redsFixtureOut]
  unfold redsFixtureOption at ready
  split at ready
  · rename_i out found
    rw [Option.some.inj ready] at found
    exact found
  · contradiction

/-- A real selected reduction check starting at seven reductions spends one
    reduction and falls through to the next hot instruction. -/
theorem select_reds_fixture (m : MState) (tail : List mach.MachOp) (entry : m.pc = 0) (budget : m.regs 14 = 7#64) :
    ∃ finish, Star (machLTS (redsFixtureOut.ops.val ++ tail)) m [] finish ∧
      finish.pc = redsFixtureOut.ops.val.length ∧ finish.regs 14 = 6#64 ∧
      finish.mem = m.mem ∧ (∀ r, r ≠ 14 → finish.regs r = m.regs r) ∧
      redsFixtureOut.in_cold = false := by
  have reds : redsFixture.ri.reds = 14#u8 := by
    simp [redsFixture, fixtureState, answerBlockSel, mach.X86_REGS]
  have enough : (m.regs redsFixture.ri.reds.val).sle
      ((if (1#u32 : U32) > 4095#u32 then 4095#i32 else UScalar.hcast .I32 1#u32).bv.signExtend 64) = false := by
    rw [reds]
    change (m.regs 14).sle _ = false
    rw [budget]
    decide
  obtain ⟨finish, run, atFinish, debit, mem, regs, mode⟩ :=
    reds_check_fast_path (tail := tail) rfl redsFixtureRun entry (by rw [reds]; unfold Sim.IsGpr; decide) enough
  rw [reds] at debit
  change finish.regs 14 = m.regs 14 - _ at debit
  rw [budget] at debit
  have r14 : redsFixture.ri.reds.val = 14 := by rw [reds]; decide
  rw [r14] at regs
  exact ⟨finish, run, atFinish, debit.trans (by decide), mem, regs, mode⟩


private def heapFixture : mach.Sel :=
  { fixtureState [.I64, .I64, .I64] [.I64] (.HeapCheck 1#u32) (by scalar_tac) (by scalar_tac) with
    det := redsFixture.det }

private def heapFixtureOption : Option mach.Sel :=
  match Aeneas.Std.Option.ofResult (mach.sel_instr heapFixture (.HeapCheck 1#u32)) with
  | some (.Ok (), out) => some out
  | _ => none

private theorem heapFixtureSucceeds : heapFixtureOption.isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def heapFixtureOut := heapFixtureOption.get heapFixtureSucceeds

private theorem heapFixtureRun :
    mach.sel_instr heapFixture (.HeapCheck 1#u32) = ok (.Ok (), heapFixtureOut) := by
  apply subtractResultOfSome
  have ready : heapFixtureOption = some heapFixtureOut := by simp [heapFixtureOut]
  unfold heapFixtureOption at ready
  split at ready
  · rename_i out found
    rw [Option.some.inj ready] at found
    exact found
  · contradiction

private theorem heapFixtureBytes : 8#i32 * UScalar.hcast .I32 (1#u32 : U32) = ok 8#i32 := by
  conv_lhs => cbv
  rfl

/-- A one-word production heap check separates the available-heap and GC paths
    using the process context's actual heap limit. -/
theorem select_heap_fixture (m : MState) (entry : m.pc = 0) :
    let code := heapFixtureOut.ops.val ++ heapFixtureOut.cold.val
    (∃ slow back, heapFixtureOut.ops.val =
      heapCheckPrep heapFixture.ri 8#i32 ++ [.Jcc .Ugt slow, .Label back]) ∧
    (heapCheckExceeds heapFixture.ri 8#i32 m = false →
      ∃ next, Star (machLTS code) m [] next ∧ next.pc = heapFixtureOut.ops.val.length ∧
        next.mem = m.mem ∧ (∀ r, r ≠ 10 → r ≠ 11 → next.regs r = m.regs r) ∧
        heapFixtureOut.in_cold = false) ∧
    (heapCheckExceeds heapFixture.ri 8#i32 m = true →
      ∃ next slow back point, ∃ setup restores : List mach.MachOp, Star (machLTS code) m [] next ∧
        LabelAt code slow next.pc ∧
        code[next.pc + 1 + setup.length]? = some (.CallRt .GcAlloc point) ∧
        code[next.pc + 1 + setup.length + 1 + restores.length]? = some (.Jmp back) ∧
        LabelAt code back (heapFixtureOut.ops.val.length - 1) ∧
        heapFixtureOut.cold.val = heapFixture.cold.val ++ [.Label slow] ++ setup ++
          [.CallRt .GcAlloc point] ++ restores ++ [.Jmp back]) := by
  dsimp only
  have selected := sel_instr_heap_check rfl heapFixtureRun
  obtain ⟨bytes, slow, back, _, _, _, amount, hotRows, _, _⟩ := selected
  have defBytes := Result.ok_injective (amount.symm.trans heapFixtureBytes)
  subst bytes
  have ri : heapFixture.ri = mach.X86_REGS := rfl
  have heap : Sim.IsGpr heapFixture.ri.heap := by
    rw [ri]
    unfold Sim.IsGpr mach.X86_REGS
    decide
  have ctx : Sim.IsGpr heapFixture.ri.ctx := by
    rw [ri]
    unfold Sim.IsGpr mach.X86_REGS
    decide
  have s0 : Sim.IsGpr heapFixture.ri.s0 := by
    rw [ri]
    unfold Sim.IsGpr mach.X86_REGS
    decide
  have s1 : Sim.IsGpr heapFixture.ri.s1 := by
    rw [ri]
    unfold Sim.IsGpr mach.X86_REGS
    decide
  have distinct : heapFixture.ri.s0.val ≠ heapFixture.ri.s1.val := by
    rw [ri]
    unfold mach.X86_REGS
    decide
  have ctxPreserved : heapFixture.ri.ctx.val ≠ heapFixture.ri.s0.val := by
    rw [ri]
    unfold mach.X86_REGS
    decide
  refine ⟨⟨slow, back, hotRows⟩, ?_, ?_⟩
  · intro enough
    obtain ⟨next, trace, pc, mem, regs, mode⟩ := heap_check_fast_path (tail := heapFixtureOut.cold.val)
      rfl heapFixtureRun heapFixtureBytes entry heap ctx s0 s1 distinct ctxPreserved enough
    have t0 : heapFixture.ri.s0.val = 10 := by rw [ri]; unfold mach.X86_REGS; decide
    have t1 : heapFixture.ri.s1.val = 11 := by rw [ri]; unfold mach.X86_REGS; decide
    rw [t0, t1] at regs
    exact ⟨next, trace, pc, mem, regs, mode⟩
  · intro full
    obtain ⟨next, slow, back, point, setup, restores, trace, _, labelAt, callAt, jumpAt, backAt, coldRows⟩ :=
      heap_check_cold_path rfl heapFixtureRun heapFixtureBytes entry
        heap ctx s0 s1 distinct ctxPreserved full
    exact ⟨next, slow, back, point, setup, restores, trace, labelAt, callAt, jumpAt, backAt, coldRows⟩

/-- With a zero reductions budget, the selected one-unit debit reaches the
    cold Yield entry with its safepoint and return-to-hot jump. -/
theorem select_reds_cold_fixture (m : MState) (entry : m.pc = 0) (budget : m.regs 14 = 0#64) :
    let code := redsFixtureOut.ops.val ++ redsFixtureOut.cold.val
    ∃ next slow back point, ∃ setup restores : List mach.MachOp, Star (machLTS code) m [] next ∧
      LabelAt code slow next.pc ∧ code[next.pc + 1 + setup.length]? = some (.CallRt .Yield point) ∧
      code[next.pc + 1 + setup.length + 1 + restores.length]? = some (.Jmp back) ∧
      LabelAt code back (redsFixtureOut.ops.val.length - 1) ∧
      redsFixtureOut.cold.val = redsFixture.cold.val ++ [.Label slow] ++ setup ++
        [.CallRt .Yield point] ++ restores ++ [.Jmp back] := by
  dsimp only
  have reds : redsFixture.ri.reds = 14#u8 := by
    simp [redsFixture, fixtureState, answerBlockSel, mach.X86_REGS]
  have spent : (m.regs redsFixture.ri.reds.val).sle
      ((if (1#u32 : U32) > 4095#u32 then 4095#i32 else UScalar.hcast .I32 1#u32).bv.signExtend 64) = true := by
    rw [reds]
    change (m.regs 14).sle _ = true
    rw [budget]
    decide
  obtain ⟨next, slow, back, point, setup, restores, trace, _, atLabel, atCall, atJump, backAt, coldRows⟩ :=
    reds_check_cold_path rfl redsFixtureRun entry (by rw [reds]; unfold Sim.IsGpr; decide) spent
  exact ⟨next, slow, back, point, setup, restores, trace, atLabel, atCall, atJump, backAt, coldRows⟩

/-- A real x86 target-barrier run appends Trap after Ret. -/
theorem select_x86_barrier_fixture :
    ∃ pcMap, FinalLayout [.FrameExit 8#u32, .Ret] [.FrameExit 8#u32, .Ret, .Trap] pcMap := by
  let input := fixtureVec [mach.MachOp.FrameExit 8#u32, .Ret]
  let output := fixtureVec [mach.MachOp.FrameExit 8#u32, .Ret, .Trap]
  have run : mach.target_barriers .LinuxX86_64 input = ok output := by
    dsimp only [input, output]
    fixture_run
  exact target_barriers_layout run

/-- Production jump elision passes over both labels before the return. -/
theorem select_elided_jump_fixture :
    ∃ pcMap, FinalLayout [.Jmp 9#u32, .Label 8#u32, .Label 9#u32, .Ret]
      [.Label 8#u32, .Label 9#u32, .Ret] pcMap := by
  let input := Slice.from [mach.MachOp.Jmp 9#u32, .Label 8#u32, .Label 9#u32, .Ret] (by scalar_tac)
  let output := fixtureVec [mach.MachOp.Label 8#u32, .Label 9#u32, .Ret]
  have run : mach.peephole.elide_fallthrough_jmps input = ok output := by
    dsimp only [input, output]
    fixture_run
  apply elide_fallthrough_jmps_layout (ops := input) ?_ run
  intro label i j first second
  have inFirst := BeamcProofs.Sim.getSome_lt first
  have inSecond := BeamcProofs.Sim.getSome_lt second
  change i < 4 at inFirst
  change j < 4 at inSecond
  interval_cases i <;> interval_cases j <;> simp [LabelAt, input] at first second ⊢ <;>
    subst label <;> contradiction

private def cleanupInput : alloc.vec.Vec mach.MachOp :=
  fixtureVec [.Jmp 9#u32, .Label 8#u32, .Label 9#u32, .FrameExit 8#u32, .Ret]

private def cleanupPruned : alloc.vec.Vec mach.MachOp :=
  fixtureVec [.Label 8#u32, .Label 9#u32, .FrameExit 8#u32, .Ret]

private def cleanupFinal : mach.PhysMachFunction :=
  { answerMach with
    ops := fixtureVec [.FrameExit 8#u32, .Ret, .Trap]
    num_labels := 10#u32 }

private def cleanupSelector : mach.Sel :=
  { answerBlockSel with next_label := 10#u32 }

private def cleanupRemove (l : U32) : Bool := decide (l = 8#u32 ∨ l = 9#u32)

/-- The function postprocessor removes a jump over one label, erases both
    dead labels, and appends an x86 barrier after the return. -/
theorem select_composed_postprocess_fixture :
    FunctionPostprocess cleanupSelector cleanupSelector cleanupInput (fixtureVec []) cleanupFinal ∧
    ∃ map, FinalLayout cleanupInput.val cleanupFinal.ops.val map := by
  let pruned := cleanupPruned
  let cleaned := fixtureVec [mach.MachOp.FrameExit 8#u32, .Ret]
  have getRet : cleanupSelector.ri.rets.index_usize 0#usize = ok 0#u8 := by fixture_run
  have propagate : mach.append_propagation cleanupInput cleanupSelector.propagate_used
      cleanupSelector.propagate 0#u8 cleanupSelector.frame = ok cleanupInput := rfl
  have renumber : mach.omit_safepoints cleanupInput.deref_mut.1 (fixtureVec [])
      cleanupSelector.skipped_safepoints.deref = ok (cleanupInput.deref, cleanupFinal.safepoints) := by
    fixture_run
  have elide : mach.peephole.elide_fallthrough_jmps
      (cleanupInput.deref_mut.2 cleanupInput.deref).deref = ok pruned := by
    dsimp only [pruned]
    fixture_run
  have forward : mach.forward_spill_loads pruned.deref cleanupSelector.ri cleanupSelector.rejoin.deref
      cleanupSelector.next_label cleanupSelector.jump_tables.deref = ok pruned := by
    dsimp only [pruned]
    fixture_run
  have clean : mach.peephole.run pruned.deref cleanupSelector.jump_tables.deref_mut.1
      cleanupSelector.next_label cleanupSelector.ri cleanupSelector.target =
        ok (cleaned, cleanupSelector.jump_tables.deref, 10#u32) := by
    dsimp only [pruned, cleaned]
    fixture_run
  have barrier : mach.target_barriers cleanupSelector.target cleaned = ok cleanupFinal.ops := by
    dsimp only [cleaned]
    fixture_run
  have post : FunctionPostprocess cleanupSelector cleanupSelector cleanupInput (fixtureVec []) cleanupFinal :=
    ⟨⟨0#u8, cleanupInput, cleanupInput.deref, pruned, pruned, cleaned, cleanupSelector.jump_tables.deref,
      10#u32, getRet, propagate, renumber, elide, forward, clean, barrier, rfl, rfl⟩, rfl⟩
  refine ⟨post, ?_⟩
  apply post.layout_of_label_cleanup (remove := cleanupRemove) rfl rfl
    (elision := elide) (forwarding := forward) (spill := rfl) (peephole := clean)
  · intro l i j first second
    have left := BeamcProofs.Sim.getSome_lt first
    have right := BeamcProofs.Sim.getSome_lt second
    change i < 5 at left
    change j < 5 at right
    interval_cases i <;> interval_cases j <;> simp [LabelAt, cleanupInput, fixtureVec] at first second ⊢ <;>
      subst l <;> contradiction
  · rfl
  · intro _ _ pc
    constructor
    · intro atOp
      have bounded := BeamcProofs.Sim.getSome_lt atOp
      change pc < 4 at bounded
      interval_cases pc <;> cases atOp
    · intro cc atOp
      have bounded := BeamcProofs.Sim.getSome_lt atOp
      change pc < 4 at bounded
      interval_cases pc <;> cases atOp


/-- The extracted CFG pass drops two unused labels before a framed return. -/
theorem select_simplify_cfg_fixture :
    ∃ out, mach.peephole.simplify_cfg cleanupPruned.deref cleanupSelector.jump_tables.deref 10#u32 =
      ok (out, true) ∧ out.val = [.FrameExit 8#u32, .Ret] ∧
      ∃ map, FinalLayout cleanupPruned.val out.val map := by
  let cleaned := fixtureVec [mach.MachOp.FrameExit 8#u32, .Ret]
  let empty := fixtureVec (List.replicate 10 false) (by simp; scalar_tac)
  have run : mach.peephole.simplify_cfg cleanupPruned.deref cleanupSelector.jump_tables.deref 10#u32 =
      ok (cleaned, true) := by
    dsimp only [cleaned]
    fixture_run
  have built : cfgLayoutTables cleanupPruned.deref cleanupSelector.jump_tables.deref 10#u32 =
      ok (empty, empty, empty) := by
    dsimp only [empty]
    fixture_run
  have noJmp (pc : Nat) (l : U32) : cleanupPruned.val[pc]? ≠ some (.Jmp l) := by
    intro branch
    have bound := BeamcProofs.Sim.getSome_lt branch
    change pc < 4 at bound
    interval_cases pc <;> cases branch
  have noJcc (pc : Nat) (cc : mach.Cond) (l : U32) : cleanupPruned.val[pc]? ≠ some (.Jcc cc l) := by
    intro branch
    have bound := BeamcProofs.Sim.getSome_lt branch
    change pc < 4 at bound
    interval_cases pc <;> cases branch
  refine ⟨cleaned, run, rfl, simplify_cfg_layout ?_ run⟩
  intro referenced returns traps computed
  cases Result.ok_injective (computed.symm.trans built)
  constructor
  · intro label i j first second
    have left := BeamcProofs.Sim.getSome_lt first
    have right := BeamcProofs.Sim.getSome_lt second
    change i < 4 at left
    change j < 4 at right
    change LabelAt cleanupPruned.val label i at first
    change LabelAt cleanupPruned.val label j at second
    interval_cases i <;> simp [LabelAt, cleanupPruned, fixtureVec] at first
    all_goals subst label
    all_goals interval_cases j <;> simp [LabelAt, cleanupPruned, fixtureVec] at second ⊢
  · intro pc l jmp _
    exact (noJmp pc l jmp).elim
  · intro pc cc yes _ branch
    exact (noJcc pc cc yes branch).elim
  · intro i j op read inc transfer
    have bound := BeamcProofs.Sim.getSome_lt read
    change i.val < 4 at bound
    have atJ : j.val = i.val + 1 := mergeIndexNext inc
    have casesI : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases casesI with value | value | value | value <;> rw [value] at read atJ
    · cases Option.some.inj read
      change ok false = ok true at transfer
      exact (Bool.noConfusion (Result.ok_injective transfer))
    · cases Option.some.inj read
      change ok false = ok true at transfer
      exact (Bool.noConfusion (Result.ok_injective transfer))
    · cases Option.some.inj read
      change ok false = ok true at transfer
      exact (Bool.noConfusion (Result.ok_injective transfer))
    · have endAt : j = 4#usize := UScalar.eq_of_val_eq atJ
      subst j
      dsimp only [empty]
      fixture_run

/-- A used propagation exit appends a cold tail while preserving the input PC map. -/
theorem select_append_propagation_fixture :
    ∃ out, mach.append_propagation cleanupPruned true 10#u32 0#u8 8#u32 = ok out ∧
      out.val = cleanupPruned.val ++ [.Label 10#u32, .MovRI 0#u8 abi.TERM_THE_NON_VALUE,
        .FrameExit 8#u32, .Ret] ∧ FinalLayout cleanupPruned.val out.val id := by
  let out : alloc.vec.Vec mach.MachOp := fixtureVec [.Label 8#u32, .Label 9#u32, .FrameExit 8#u32, .Ret,
    .Label 10#u32, .MovRI 0#u8 abi.TERM_THE_NON_VALUE, .FrameExit 8#u32, .Ret]
  have run : mach.append_propagation cleanupPruned true 10#u32 0#u8 8#u32 = ok out := by
    dsimp only [out]
    fixture_run
  exact ⟨out, run, rfl, append_propagation_layout run⟩


private def switchArms : List (I32 × U32) :=
  [(31#i32, 1#u32), (47#i32, 2#u32), (63#i32, 3#u32)]

private def switchCases : alloc.vec.Vec ssa.SwitchCase :=
  alloc.vec.Vec.from
    [⟨.Small 1#i64, 1#u32, alloc.vec.Vec.new _⟩,
     ⟨.Small 2#i64, 2#u32, alloc.vec.Vec.new _⟩,
     ⟨.Small 3#i64, 3#u32, alloc.vec.Vec.new _⟩] (by scalar_tac)

private def switchTerm : ssa.SsaTerm :=
  .Switch 0#u32 .Exact switchCases 4#u32 (alloc.vec.Vec.new _)

private def switchEntry : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.from [0#u32] (by scalar_tac), alloc.vec.Vec.new _, switchTerm⟩

private def switchReturn (id : U32) (value : I64) : ssa.SsaBlock :=
  ⟨id, alloc.vec.Vec.new _, alloc.vec.Vec.from [.ConstSmall id value] (by scalar_tac),
    .Return (alloc.vec.Vec.from [id] (by scalar_tac))⟩

private def switchFunc : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 1#u32, 1#u16, .Boxed, alloc.vec.Vec.from [.Term] (by scalar_tac),
    alloc.vec.Vec.from [.Term] (by scalar_tac),
    alloc.vec.Vec.from [switchEntry, switchReturn 1#u32 10#i64, switchReturn 2#u32 20#i64,
      switchReturn 3#u32 30#i64, switchReturn 4#u32 40#i64] (by scalar_tac),
    alloc.vec.Vec.from [.Term, .Term, .Term, .Term, .Term] (by scalar_tac)⟩

def switchProgram : lower_rt.LowProgram :=
  ⟨alloc.vec.Vec.from ["m", "dispatch"] (by scalar_tac),
    alloc.vec.Vec.from [⟨switchFunc, alloc.vec.Vec.new _⟩] (by scalar_tac),
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

private def switchAssignment : witness.FuncRegAllocWitness :=
  ⟨0#u32, 0#u32, alloc.vec.Vec.from
    [(0#u32, .Reg 0#u8), (1#u32, .Reg 0#u8), (2#u32, .Reg 0#u8),
      (3#u32, .Reg 0#u8), (4#u32, .Reg 0#u8)] (by scalar_tac)⟩

def switchWitnesses : Slice witness.FuncRegAllocWitness :=
  Slice.from [switchAssignment] (by scalar_tac)

private def switchNothrow : Slice Bool := Slice.from [true] (by scalar_tac)

private def switchLive : lower_rt.Liveness :=
  ⟨alloc.vec.Vec.from (List.replicate 6 0#u32) (by simp; scalar_tac), alloc.vec.Vec.new _⟩

private theorem switchLiveRun : lower_rt.compute_liveness switchFunc = ok switchLive := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem switchWebsRun : lower_rt.bs_webs_lv switchFunc switchLive = ok webs := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem switchAtFunction :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
      switchProgram.functions 0#usize = ok ⟨switchFunc, alloc.vec.Vec.new _⟩ :=
  BeamcProofs.Sim.vec_index_at _ _ _ rfl

private def switchLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from (List.replicate 5 (some (.Reg 0#u8))) (by simp; scalar_tac)

private def switchEmptyLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from (List.replicate 5 none) (by simp; scalar_tac)

private theorem switchInterference : mach.validate_regalloc_w_loop2 switchFunc.id switchFunc.mod_atom switchFunc.fun_atom
    switchFunc.arity switchFunc.conv switchFunc.param_types switchFunc.ret_types switchFunc.blocks
    switchFunc.val_types switchLive webs switchLocs true 0#usize
    ⟨regMarks 0#u32 0#u32 0#u32, 0#u32⟩ = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private theorem validateSwitch :
    mach.validate_regalloc_w switchFunc switchLive webs .LinuxX86_64 switchAssignment =
      ok (.Ok switchLocs) := by
  have idCheck : core.cmp.PartialEq.ne.trait_default ssa.FuncId.Insts.CoreCmpPartialEqFuncId
      switchAssignment.func switchFunc.id = ok false := by conv_lhs => cbv
  have frameAligned : switchAssignment.frame_size % 8#u32 = ok 0#u32 := by rfl
  have frameFits : ¬ switchAssignment.frame_size > mach.MAX_SPILL_BYTES := by
    unfold switchAssignment mach.MAX_SPILL_BYTES
    scalar_tac
  have init : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      BeamcCore.Mach.witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new (Option witness.PhysLoc))
      switchFunc.val_types.len none = ok switchEmptyLocs := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have divided : (UScalar.cast .Usize mach.MAX_SPILL_BYTES) / 8#usize = ok 2048#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have covered : (64#usize : Usize) + 2048#usize = ok 2112#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sized : (2112#usize : Usize) + 1#usize = ok 2113#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sorted : mach.validate_regalloc_w_loop0 switchFunc.val_types switchAssignment.frame_size
      switchAssignment.assignments mach.X86_REGS.alloc mach.X86_REGS.falloc switchFunc.val_types.len
      switchEmptyLocs (-1)#i64 true false 0#usize = ok (switchLocs, true, false) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have defs : mach.validate_regalloc_w_loop1 switchFunc.blocks switchLocs true 0#usize =
      ok true := by
    rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv
  have zero : ((0#u32 : U32) != 0#u32) = false := by decide
  simp only [mach.validate_regalloc_w, mach.reg_info, idCheck, frameAligned, zero, frameFits, bind_ok,
    Bool.false_eq_true, ite_false, init, sorted, lift, divided, covered, sized, resizeMarks]
  change Std.bind (mach.validate_regalloc_w_loop1 switchFunc.blocks switchLocs true 0#usize) _ = _
  rw [defs, bind_ok]
  change Std.bind (mach.validate_regalloc_w_loop2 switchFunc.id switchFunc.mod_atom switchFunc.fun_atom
    switchFunc.arity switchFunc.conv switchFunc.param_types switchFunc.ret_types switchFunc.blocks
    switchFunc.val_types switchLive webs switchLocs true 0#usize ⟨zeroMarks, 0#u32⟩) _ = _
  rw [clearRegMarks, switchInterference, bind_ok]
  rfl

private theorem allocateSwitch :
    mach.select_regalloc switchFunc switchLive webs .LinuxX86_64 switchWitnesses =
      ok (.Ok (switchAssignment, switchLocs, .Witness)) := by
  have found : mach.find_witness switchWitnesses switchFunc.id = ok (some 0#usize) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have read : Slice.index_usize switchWitnesses 0#usize = ok switchAssignment :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have compact :
      mach.compact_witness_spills switchFunc switchLive webs .LinuxX86_64 switchAssignment switchLocs =
        ok (switchAssignment, switchLocs) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.select_regalloc, found, bind_ok, read, validateSwitch, compact]
  rfl

private def switchRun := mach.select_function switchProgram 0#usize .LinuxX86_64
  switchWitnesses switchNothrow false

private theorem switchPlanSucceeds :
    (Aeneas.Std.Option.ofResult (mach.make_plan switchFunc webs switchLocs .LinuxX86_64)).isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def switchPlan :=
  (Aeneas.Std.Option.ofResult (mach.make_plan switchFunc webs switchLocs .LinuxX86_64)).get
    switchPlanSucceeds

private def switchStart : mach.Sel :=
  { answerBlockSel with
    prog := switchProgram, f := switchFunc, locs := switchLocs, plan := switchPlan
    ops := alloc.vec.Vec.new _, next_label := 5#u32, compact_cold := false
    save_off := alloc.vec.Vec.from (List.replicate 64 (-1)#i32) (by simp; scalar_tac) }

private def switchOffsets : Slice U32 :=
  Slice.from ([0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32]) (by scalar_tac)

private theorem switchInitRun :
    selectFunctionInit switchProgram 0#usize .LinuxX86_64 switchWitnesses switchNothrow false =
      ok (switchStart, switchLive, switchOffsets, alloc.vec.Vec.new _) := by
  simp only [selectFunctionInit, switchAtFunction, bind_ok, switchLiveRun, switchWebsRun, allocateSwitch]
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private def switchPrologueRun := mach.emit_function_prologue switchStart

private def switchPrologueOption :=
  match Aeneas.Std.Option.ofResult switchPrologueRun with
  | some (.Ok start, state) => some (start, state)
  | _ => none

private theorem switchPrologueSucceeds : switchPrologueOption.isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def switchPrologue := switchPrologueOption.get switchPrologueSucceeds

private def switchBlocksRun :=
  mach.select_function_blocks switchPrologue.2 switchLive switchOffsets
    0#usize

private def switchBlocksOption :=
  match Aeneas.Std.Option.ofResult switchBlocksRun with
  | some (.Ok out) => some out
  | _ => none

private theorem switchBlocksSucceeds : switchBlocksOption.isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def switchSelected := switchBlocksOption.get switchBlocksSucceeds

private def switchMergeRun :=
  mach.merge_function_ops switchStart.frame switchPrologue.1 switchSelected.ops switchSelected.cold

private def switchPrefix : List mach.MachOp :=
  [.FrameEnter 8#u32, .MovRR 0#u8 7#u8, .Label 0#u32]

private def switchInput : mach.Sel :=
  { answerBlockSel with
    prog := switchProgram, f := switchFunc, locs := locations, ops := fixtureVec switchPrefix (by simp [switchPrefix]; scalar_tac)
    plan := { answerBlockSel.plan with consts := fixtureVec [none] } }

private def switchLinear : mach.Sel :=
  let ops : List mach.MachOp := switchPrefix ++ switchTests 0#u8 switchArms
  have bounded : ops.length ≤ Usize.max := by
    change 9 ≤ Usize.max
    scalar_tac
  { switchInput with ops := fixtureVec ops bounded }

private def switchEmitted : mach.Sel :=
  let ops : List mach.MachOp := switchPrefix ++ switchTests 0#u8 switchArms ++ [.Jmp 4#u32]
  have bounded : ops.length ≤ Usize.max := by
    change 10 ≤ Usize.max
    scalar_tac
  { switchLinear with ops := fixtureVec ops bounded }

private theorem switchDecodedArms :
    ∀ (i : Nat) arm row, switchCases.val[i]? = some arm → switchArms[i]? = some row →
      DirectSwitchArm arm row := by
  intro i arm row atArm atRow
  have bounded := (List.getElem?_eq_some_iff.mp atArm).choose
  change i < 3 at bounded
  interval_cases i <;>
    simp only [switchCases, switchArms, alloc.vec.Vec.from_val, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq] at atArm atRow <;>
    subst arm <;> subst row
  · refine ⟨rfl, rfl, 31#u64, ?_, ?_, rfl⟩ <;> (conv_lhs => cbv) <;> rfl
  · refine ⟨rfl, rfl, 47#u64, ?_, ?_, rfl⟩ <;> (conv_lhs => cbv) <;> rfl
  · refine ⟨rfl, rfl, 63#u64, ?_, ?_, rfl⟩ <;> (conv_lhs => cbv) <;> rfl

private theorem switchExecuted {m : MState} {tail : List mach.MachOp}
    (entry : m.pc = switchPrefix.length)
    (labels : ∀ label, label = 4#u32 ∨ label ∈ switchArms.map Prod.snd →
      ∃ pc, LabelAt (switchEmitted.ops.val ++ tail) label pc) :
    ∃ next, Star (machLTS (switchEmitted.ops.val ++ tail)) m [] next ∧
      next.regs = m.regs ∧ next.mem = m.mem ∧
      LabelAt (switchEmitted.ops.val ++ tail) (switchDestination (m.regs 0) 4#u32 switchArms) next.pc := by
  have term : mach.vtype switchInput 0#u32 = ok .Term := by fixture_run
  have get : mach.get switchInput 0#u32 switchInput.ri.s1 = ok (.Ok 0#u8, switchInput) := by
    fixture_run
  have fallback : mach.switch_opt.select switchInput 0#u8 .Exact switchCases.deref 4#u32
      (alloc.vec.Vec.new ssa.ValId).deref = ok (.Ok false, switchInput) := by
    fixture_run
  have lowered : mach.switch_opt.emit_linear_cases switchInput .Exact 0#u8 switchInput.ri.s0
      switchCases.deref = ok (.Ok (), switchLinear) := by fixture_run
  have defaultEdge : mach.edge_moves switchLinear 4#u32 (alloc.vec.Vec.new ssa.ValId).deref =
      ok (.Ok (), switchLinear) := by fixture_run
  have picked : mach.sel_term switchInput switchTerm = ok (.Ok (), switchEmitted) := by
    fixture_run
  exact sel_term_switch_direct rfl term get fallback lowered defaultEdge picked rfl
    switchDecodedArms entry (by unfold Sim.IsGpr; decide) labels

private def switchReturnTail : List mach.MachOp :=
  [.Label 1#u32, .MovRI 0#u8 175#u64, .FrameExit 8#u32, .Ret,
   .Label 2#u32, .MovRI 0#u8 335#u64, .FrameExit 8#u32, .Ret,
   .Label 3#u32, .MovRI 0#u8 495#u64, .FrameExit 8#u32, .Ret,
   .Label 4#u32, .MovRI 0#u8 655#u64, .FrameExit 8#u32, .Ret]

private def switchRawCode := switchEmitted.ops.val ++ switchReturnTail

private theorem switchRawLiteral : switchRawCode =
    [.FrameEnter 8#u32, .MovRR 0#u8 7#u8, .Label 0#u32,
     .CmpRI 0#u8 31#i32, .Jcc .Eq 1#u32, .CmpRI 0#u8 47#i32, .Jcc .Eq 2#u32,
     .CmpRI 0#u8 63#i32, .Jcc .Eq 3#u32, .Jmp 4#u32,
     .Label 1#u32, .MovRI 0#u8 175#u64, .FrameExit 8#u32, .Ret,
     .Label 2#u32, .MovRI 0#u8 335#u64, .FrameExit 8#u32, .Ret,
     .Label 3#u32, .MovRI 0#u8 495#u64, .FrameExit 8#u32, .Ret,
     .Label 4#u32, .MovRI 0#u8 655#u64, .FrameExit 8#u32, .Ret] := rfl

private theorem switchRawLabels {label : U32} {pc : Nat}
    (atLabel : LabelAt switchRawCode label pc) :
    (pc = 2 ∧ label = 0#u32) ∨ (pc = 10 ∧ label = 1#u32) ∨
    (pc = 14 ∧ label = 2#u32) ∨ (pc = 18 ∧ label = 3#u32) ∨ (pc = 22 ∧ label = 4#u32) := by
  have bounded := BeamcProofs.Sim.getSome_lt atLabel
  change pc < 26 at bounded
  interval_cases pc <;> simp [LabelAt, switchRawLiteral] at atLabel ⊢ <;>
    exact atLabel.symm

private theorem switchRawDestinations (label : U32)
    (h : label = 4#u32 ∨ label ∈ switchArms.map Prod.snd) :
    ∃ pc, LabelAt switchRawCode label pc := by
  simp only [switchArms, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨22, rfl⟩
  · exact ⟨10, rfl⟩
  · exact ⟨14, rfl⟩
  · exact ⟨18, rfl⟩

/-- The three encoded small integers and the default arrive at distinct labels
    of the same selected Mach stream. -/
theorem switch_dispatch_fixture (m : MState) (entry : m.pc = 3) :
    ∃ next, Star (machLTS switchRawCode) m [] next ∧ next.regs = m.regs ∧
      LabelAt switchRawCode
        (if m.regs 0 = 31#64 then 1#u32 else if m.regs 0 = 47#64 then 2#u32
         else if m.regs 0 = 63#64 then 3#u32 else 4#u32) next.pc := by
  obtain ⟨next, trace, preserved, _, atLabel⟩ :=
    switchExecuted (tail := switchReturnTail) entry switchRawDestinations
  exact ⟨next, trace, preserved, atLabel⟩

def switchFixtureValue (tagged : BitVec 64) : BitVec 64 :=
  if tagged = 31#64 then 175#64 else if tagged = 47#64 then 335#64
  else if tagged = 63#64 then 495#64 else 655#64

private def switchRetImm (label : U32) : U64 :=
  if label = 1#u32 then 175#u64 else if label = 2#u32 then 335#u64
  else if label = 3#u32 then 495#u64 else 655#u64

private theorem switchRawReturn (m : MState) (entry : m.pc = 0) :
    ∃ finish, Star (functionLTS .LinuxX86_64 4#u8 switchRawCode) m [] finish ∧
      switchRawCode[finish.pc]? = some (.FrameExit 8#u32) ∧
      switchRawCode[finish.pc + 1]? = some .Ret ∧ finish.regs 0 = switchFixtureValue (m.regs 7) := by
  let framed := (frameEffect .LinuxX86_64 4#u8 true 8#u32 m).adv
  let copied := (framed.set 0 (framed.regs 7)).adv
  have atFrame : switchRawCode[m.pc]? = some (.FrameEnter 8#u32) := by rw [entry]; rfl
  have enter : FunctionStep .LinuxX86_64 4#u8 switchRawCode m framed :=
    .enterFrame (by rw [mach.MAX_FRAME_BYTES]; decide) atFrame
  have atMove : framed.pc = 1 := by simp [framed, MState.adv, frameEffect_pc, entry]
  have copy : MachStep switchRawCode framed copied := by
    have read : switchRawCode[framed.pc]? = some (.MovRR 0#u8 7#u8) := by rw [atMove]; rfl
    exact .movRR read (by unfold Sim.IsGpr; decide) (by unfold Sim.IsGpr; decide)
  have atEntryLabel : copied.pc = 2 := by simp [copied, MState.adv, MState.set, atMove]
  have enterBlock : MachStep switchRawCode copied copied.adv :=
    .label (by rw [atEntryLabel]; rfl)
  have atDispatch : copied.adv.pc = 3 := by simp [MState.adv, atEntryLabel]
  obtain ⟨next, dispatched, _, atLabel⟩ := switch_dispatch_fixture copied.adv atDispatch
  let sink := if copied.adv.regs 0 = 31#64 then 1#u32 else if copied.adv.regs 0 = 47#64 then 2#u32
    else if copied.adv.regs 0 = 63#64 then 3#u32 else 4#u32
  change LabelAt switchRawCode sink next.pc at atLabel
  have sinkNotEntry : sink ≠ 0#u32 := by
    unfold sink
    split
    · decide
    · split
      · decide
      · split <;> decide
  have runLabel : MachStep switchRawCode next next.adv := .label atLabel
  have exitRows : switchRawCode[next.pc + 1]? = some (.MovRI 0#u8 (switchRetImm sink)) ∧
      switchRawCode[next.pc + 1 + 1]? = some (.FrameExit 8#u32) ∧
      switchRawCode[next.pc + 1 + 1 + 1]? = some .Ret := by
    rcases switchRawLabels atLabel with ⟨_, zero⟩ | ⟨pc, label⟩ | ⟨pc, label⟩ |
      ⟨pc, label⟩ | ⟨pc, label⟩
    · exact (sinkNotEntry zero).elim
    all_goals rw [pc, label]; exact ⟨rfl, rfl, rfl⟩
  let finish := (next.adv.set 0 (switchRetImm sink).bv).adv
  have write : MachStep switchRawCode next.adv finish :=
    MachStep.movRI (m := next.adv) exitRows.1 (by unfold Sim.IsGpr; decide)
  refine ⟨finish, .step (e := none) ⟨rfl, enter⟩ (.step (e := none) ⟨rfl, .localStep copy⟩
    (.step (e := none) ⟨rfl, .localStep enterBlock⟩
      ((local_function_trace dispatched).trans (.step (e := none) ⟨rfl, .localStep runLabel⟩
        (.single (e := none) ⟨rfl, .localStep write⟩))))), exitRows.2.1, exitRows.2.2, ?_⟩
  have unchanged : framed.regs 7 = m.regs 7 := by
    unfold framed frameEffect
    split
    · rfl
    · simp [MState.adv, MState.setFlags, MState.set]
  have keyAt : copied.adv.regs 0 = m.regs 7 := by simp [copied, MState.adv, MState.set, unchanged]
  change (switchRetImm sink).bv = switchFixtureValue (m.regs 7)
  unfold sink switchFixtureValue
  rw [keyAt]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

private def switchFinalCode : List mach.MachOp :=
  [.FrameEnter 8#u32, .MovRR 0#u8 7#u8,
   .CmpRI 0#u8 31#i32, .Jcc .Eq 1#u32, .CmpRI 0#u8 47#i32, .Jcc .Eq 2#u32,
   .CmpRI 0#u8 63#i32, .Jcc .Eq 3#u32, .Jmp 4#u32,
   .Label 1#u32, .MovRI 0#u8 175#u64, .FrameExit 8#u32, .Ret, .Trap,
   .Label 2#u32, .MovRI 0#u8 335#u64, .FrameExit 8#u32, .Ret, .Trap,
   .Label 3#u32, .MovRI 0#u8 495#u64, .FrameExit 8#u32, .Ret, .Trap,
   .Label 4#u32, .MovRI 0#u8 655#u64, .FrameExit 8#u32, .Ret, .Trap]

private def switchFinalPC (pc : Nat) : Nat :=
  [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
   14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27][pc]?.getD 29

private theorem switchLayout : FinalLayout switchRawCode switchFinalCode switchFinalPC := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro pc op read
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    change pc < 26 at inside
    interval_cases pc <;>
      simp only [switchRawLiteral, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at read <;> subst op <;>
      first | exact .keep rfl rfl | exact .omitLabel rfl | exact .stop rfl
  · intro pc k cc label branch atLabel
    rcases switchRawLabels atLabel with ⟨_, zero⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · subst label
      have inside : pc < 26 := (List.getElem?_eq_some_iff.mp branch).choose
      interval_cases pc <;> simp [switchRawLiteral] at branch
    all_goals rfl
  · intro pc label read
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    change pc < 26 at inside
    interval_cases pc <;> simp [switchRawLiteral] at read
    subst label
    refine .inl ⟨rfl, ?_⟩
    intro k atLabel
    rcases switchRawLabels atLabel with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · rfl

private theorem switchPrologueChosen :
    switchPrologueRun = ok (.Ok switchPrologue.1, switchPrologue.2) := by
  apply subtractResultOfSome
  have chosen : switchPrologueOption = some switchPrologue := by simp [switchPrologue]
  unfold switchPrologueOption at chosen
  split at chosen
  · rename_i start state actual
    rw [← Option.some.inj chosen]
    exact actual
  · contradiction

private theorem switchBlocksChosen : switchBlocksRun = ok (.Ok switchSelected) := by
  apply subtractResultOfSome
  have chosen : switchBlocksOption = some switchSelected := by simp [switchSelected]
  unfold switchBlocksOption at chosen
  split at chosen
  · rename_i out actual
    cases Option.some.inj chosen
    exact actual
  · contradiction

private def switchMerged : alloc.vec.Vec mach.MachOp :=
  fixtureVec switchRawCode (by change 26 ≤ Usize.max; scalar_tac)

private theorem switchMergeChosen : switchMergeRun = ok switchMerged := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

/-- The physical record of the production case split on three tagged values. -/
def switchMach : mach.PhysMachFunction :=
  { id := 0#u32, mod_atom := 0#u32, fun_atom := 1#u32, arity := 1#u16
    nparams := 1#u32, nrets := 1#u32, frame_size := 8#u32, num_labels := 8#u32
    ops := fixtureVec switchFinalCode (by change 29 ≤ Usize.max; scalar_tac)
    jump_tables := alloc.vec.Vec.new _, safepoints := alloc.vec.Vec.new _
    regalloc := switchAssignment, regalloc_source := .Witness, prims := alloc.vec.Vec.new _ }

private theorem switchChosen : switchRun = ok (.Ok switchMach) := by
  simp only [switchRun, mach.select_function, switchAtFunction, bind_ok, switchLiveRun, switchWebsRun,
    allocateSwitch, core.result.Result.Insts.CoreOpsTry.branch]
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

/-- Start at PC zero in the actual selected function. Its three matching
    tagged values and its default reach their respective return sequences
    and produce the encoded result specified by the source case split. -/
theorem switch_selected_from_entry (m : MState) (entry : m.pc = 0) :
    mach.select_function switchProgram 0#usize .LinuxX86_64 switchWitnesses
      (Slice.from [true] (by scalar_tac)) false = ok (.Ok switchMach) ∧
    ∃ finish, Star (functionLTS .LinuxX86_64 4#u8 switchMach.ops.val) m [] finish ∧
      switchMach.ops.val[finish.pc]? = some (.FrameExit 8#u32) ∧
      switchMach.ops.val[finish.pc + 1]? = some .Ret ∧
      finish.regs 0 = switchFixtureValue (m.regs 7) := by
  have regInfo : mach.reg_info .LinuxX86_64 = ok mach.X86_REGS := rfl
  have sp : mach.X86_REGS.sp = 4#u8 := by simp [mach.X86_REGS]
  refine ⟨switchChosen, ?_⟩
  rw [← sp]
  change ∃ finish, Star (functionLTS .LinuxX86_64 mach.X86_REGS.sp switchMach.ops.val) m [] finish ∧
    switchMach.ops.val[finish.pc]? = some (.FrameExit switchMach.frame_size) ∧
    switchMach.ops.val[finish.pc + 1]? = some .Ret ∧
    finish.regs 0 = switchFixtureValue (m.regs 7)
  apply select_function_final_refines entry switchChosen regInfo
    (Q := fun regs _ => regs 0 = switchFixtureValue (m.regs 7))
  intro s prologue selected grow count live offsets merged mapped init _ _ _ _ _ _
    prologueRun blocksRun mergeRun points _
  have initEq := Prod.mk.inj (Result.ok_injective (init.symm.trans switchInitRun))
  have inputsEq := Prod.mk.inj initEq.2
  have metadataEq := Prod.mk.inj inputsEq.2
  rw [initEq.1] at prologueRun mergeRun ⊢
  rw [inputsEq.1, metadataEq.1] at blocksRun
  rw [metadataEq.2] at points
  have countEq : count = 0#usize := points.symm
  have prologueEq := Prod.mk.inj (Result.ok_injective (prologueRun.symm.trans switchPrologueChosen))
  have growEq := core.result.Result.Ok.inj prologueEq.1
  rw [prologueEq.2, countEq] at blocksRun
  have selectedEq :=
    core.result.Result.Ok.inj (Result.ok_injective (blocksRun.symm.trans switchBlocksChosen))
  rw [growEq, selectedEq] at mergeRun
  have mergedEq := Result.ok_injective (mergeRun.symm.trans switchMergeChosen)
  rw [mergedEq]
  obtain ⟨last, trace, atExit, atRet, value⟩ := switchRawReturn m entry
  have bodyTarget : switchStart.target = .LinuxX86_64 := rfl
  have bodyStack : switchStart.ri.sp = 4#u8 := sp
  refine ⟨switchFinalPC, last, switchLayout, ?_, atExit, atRet, value⟩
  rw [bodyTarget, bodyStack]
  exact trace

private theorem guarded_x86_registers :
    Sim.IsGpr mach.X86_REGS.heap ∧ Sim.IsGpr mach.X86_REGS.ctx ∧
      Sim.IsGpr mach.X86_REGS.s0 ∧ Sim.IsGpr mach.X86_REGS.s1 ∧
      mach.X86_REGS.s0.val ≠ mach.X86_REGS.s1.val ∧
      mach.X86_REGS.ctx.val ≠ mach.X86_REGS.s0.val := by
  unfold Sim.IsGpr mach.X86_REGS
  decide

private def guardedConstructorStart (op : ssa.SsaInstr) (ty : ssa.ValType) (words : U32) :
    mach.Sel :=
  let s := fixtureState [ty, ty, .Term] [.Term] op (by scalar_tac) (by scalar_tac)
  let body := { block with
    params := fixtureVec [0#u32, 1#u32]
    instrs := fixtureVec [.HeapCheck words, op]
    term := .Return (fixtureVec [2#u32]) }
  { s with f := { s.f with blocks := fixtureVec [body] }, det := redsFixture.det }

private def guardedCons : ssa.SsaInstr := .MakeCons 2#u32 0#u32 1#u32

private def guardedBox : ssa.SsaInstr := .BoxI64 2#u32 0#u32

private def guardedChoices (s : mach.Sel) (words : U32) (op : ssa.SsaInstr) :
    Option (mach.Sel × mach.Sel) :=
  match Aeneas.Std.Option.ofResult (mach.sel_instr s (.HeapCheck words)) with
  | some (.Ok (), after) =>
    match Aeneas.Std.Option.ofResult (mach.sel_instr after op) with
    | some (.Ok (), out) => some (after, out)
    | _ => none
  | _ => none

private theorem guardedChoices_run {s after out : mach.Sel} {words : U32} {op : ssa.SsaInstr}
    (choice : guardedChoices s words op = some (after, out)) :
    mach.sel_instr s (.HeapCheck words) = ok (.Ok (), after) ∧
      mach.sel_instr after op = ok (.Ok (), out) := by
  unfold guardedChoices at choice
  split at choice
  · rename_i checked hcheck
    split at choice
    · rename_i built hbuild
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj choice)
      exact ⟨subtractResultOfSome hcheck, subtractResultOfSome hbuild⟩
    · contradiction
  · contradiction

private def guardedConsChoice := guardedChoices (guardedConstructorStart guardedCons .Term 2#u32) 2#u32 guardedCons

private theorem guardedConsSucceeds : guardedConsChoice.isSome := by fixture_run

private def guardedConsOut := guardedConsChoice.get guardedConsSucceeds

private def guardedConsOps : List mach.MachOp :=
  [.Store 6#u8 13#u8 0#i32, .Store 2#u8 13#u8 8#i32, .Lea 0#u8 13#u8 1#i32, .AluRI .Add 13#u8 16#i32]

/-- From the real heap guard, two terms in registers are stored at the same
    heap cursor and the cons pointer and bumped cursor are observable. -/
theorem select_heap_then_cons_fixture (m : MState) (entry : m.pc = 0)
    (enough : heapCheckExceeds mach.X86_REGS 16#i32 m = false) :
    ∃ finish, Star (machLTS (guardedConsOut.2.ops.val ++ guardedConsOut.2.cold.val)) m [] finish ∧
      finish.pc = guardedConsOut.2.ops.val.length ∧
      finish.regs 0 = m.regs 13 + 1#64 ∧ finish.regs 13 = m.regs 13 + 16#64 ∧
      finish.mem = (m.mem.write64 (m.regs 13) (m.regs 6)).write64 (m.regs 13 + 8#64) (m.regs 2) := by
  have chosen : guardedConsChoice = some guardedConsOut := by simp [guardedConsOut]
  obtain ⟨check, choose⟩ := guardedChoices_run (show guardedConsChoice =
    some (guardedConsOut.1, guardedConsOut.2) from chosen)
  have rows : guardedConsOut.2.ops.val = guardedConsOut.1.ops.val ++ guardedConsOps := by fixture_run
  have mode : guardedConsOut.2.in_cold = false := by fixture_run
  have amount : 8#i32 * UScalar.hcast .I32 (2#u32 : U32) = ok 16#i32 := by fixture_run
  obtain ⟨heap, ctx, s0, s1, distinct, ctxPreserved⟩ := guarded_x86_registers
  obtain ⟨_, _, finish, trace, pc, effect⟩ := heap_check_then_instruction (tail := guardedConsOut.2.cold.val)
    (Q := fun last => last.regs 0 = m.regs 13 + 1#64 ∧ last.regs 13 = m.regs 13 + 16#64 ∧
      last.mem = (m.mem.write64 (m.regs 13) (m.regs 6)).write64 (m.regs 13 + 8#64) (m.regs 2))
    rfl check amount entry heap ctx s0 s1 distinct ctxPreserved enough choose rows mode (by
      intro mid mem regs
      have hp := regs 13
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
      have fst := regs 6
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
      have snd := regs 2
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
      obtain ⟨written, tagged, bumped⟩ := make_cons_register_effect mid 6#u8 2#u8 13#u8 0#u8 (by decide)
      refine ⟨by simp [guardedConsOps, FragmentFallsThrough, FallsThrough, Sim.IsGpr],
        tagged.trans ?_, bumped.trans ?_, written.trans ?_⟩
      · rw [show (13#u8 : U8).val = 13 by decide, hp]
      · rw [show (13#u8 : U8).val = 13 by decide, hp]
      · rw [show (13#u8 : U8).val = 13 by decide, show (6#u8 : U8).val = 6 by decide,
          show (2#u8 : U8).val = 2 by decide, hp, fst, snd, mem])
  exact ⟨finish, trace, pc, effect⟩

private def guardedBoxChoice := guardedChoices (guardedConstructorStart guardedBox .I64 2#u32) 2#u32 guardedBox

private theorem guardedBoxSucceeds : guardedBoxChoice.isSome := by fixture_run

private def guardedBoxOut := guardedBoxChoice.get guardedBoxSucceeds

private def guardedBoxOps : List mach.MachOp :=
  [.MovRR 10#u8 6#u8] ++ boxSmallOps 10#u8 11#u8 3#u32 4#u32 ++ [.MovRR 0#u8 10#u8]

/-- A real BoxI64 after the heap check takes the small-integer arm for 42,
    preserves the heap, and returns the shared tagged representation. -/
theorem select_heap_then_box_fixture (m : MState) (entry : m.pc = 0)
    (word : m.regs 6 = 42#64)
    (enough : heapCheckExceeds mach.X86_REGS 16#i32 m = false) :
    ∃ finish, Star (machLTS (guardedBoxOut.2.ops.val ++ guardedBoxOut.2.cold.val)) m [] finish ∧
      finish.pc = guardedBoxOut.2.ops.val.length ∧
      finish.regs 0 = 687#64 ∧ finish.regs 13 = m.regs 13 ∧ finish.mem = m.mem := by
  have chosen : guardedBoxChoice = some guardedBoxOut := by simp [guardedBoxOut]
  obtain ⟨check, choose⟩ := guardedChoices_run (show guardedBoxChoice =
    some (guardedBoxOut.1, guardedBoxOut.2) from chosen)
  have rows : guardedBoxOut.2.ops.val = guardedBoxOut.1.ops.val ++ guardedBoxOps := by fixture_run
  have mode : guardedBoxOut.2.in_cold = false := by fixture_run
  have amount : 8#i32 * UScalar.hcast .I32 (2#u32 : U32) = ok 16#i32 := by fixture_run
  obtain ⟨heap, ctx, s0, s1, distinct, ctxPreserved⟩ := guarded_x86_registers
  obtain ⟨_, _, finish, trace, pc, effect⟩ := heap_check_then_instruction
    (tail := guardedBoxOut.2.cold.val)
    (Q := fun last => last.regs 0 = 687#64 ∧ last.regs 13 = m.regs 13 ∧ last.mem = m.mem)
    rfl check amount entry heap ctx s0 s1 distinct ctxPreserved enough choose rows mode (by
      intro mid mem regs
      have hp := regs 13
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
      have value : mid.regs 6 = 42#64 := (regs 6
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)).trans word
      constructor
      · simp [guardedBoxOps, boxSmallOps, FragmentFallsThrough, FallsThrough, Sim.IsGpr,
          effOp, Sim.effCmp, Sim.cmpCond, Sim.shiftVal, MState.shift, MState.adv,
          MState.set, MState.setFlags, MState.condition, value]
      · simp [guardedBoxOps, boxSmallOps, fragmentState, effOp, Sim.effCmp, Sim.shiftVal,
          Sim.effAluRI, Sim.effAluRI3, Sim.aluVal, MState.shift, MState.adv,
          MState.set, MState.setFlags, mem, hp, value])
  exact ⟨finish, trace, pc, effect⟩

private def heapTupleElems : alloc.vec.Vec ssa.ValId := fixtureVec [0#u32]

private def heapTupleOp : ssa.SsaInstr := .MakeTuple 1#u32 heapTupleElems false

private def heapTupleFunc : ssa.SsaFunction :=
  { func with
    arity := 1#u16
    param_types := fixtureVec [.Term]
    val_types := fixtureVec [.Term, .Term]
    blocks := fixtureVec [{ block with
      params := fixtureVec [0#u32]
      instrs := fixtureVec [.HeapCheck 2#u32, heapTupleOp]
      term := .Return (fixtureVec [1#u32]) }] }

private def heapTupleSites : alloc.vec.Vec lower_rt.Safepoint :=
  fixtureVec [⟨0#u32, 0#u32, 0#u32, fixtureVec [(0#u32, .TaggedTerm)]⟩]

private def heapTupleProgram : lower_rt.LowProgram :=
  { answerProgram with functions := fixtureVec [⟨heapTupleFunc, heapTupleSites⟩] }

private def heapTupleAssignment : witness.FuncRegAllocWitness :=
  ⟨0#u32, 0#u32, fixtureVec [(0#u32, .Reg 0#u8), (1#u32, .Reg 0#u8)]⟩

private def heapTupleWitnesses : Slice witness.FuncRegAllocWitness :=
  Slice.from [heapTupleAssignment] (by scalar_tac)

private def heapTupleLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  fixtureVec [some (.Reg 0#u8), some (.Reg 0#u8)]

private def heapTupleEmptyLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  fixtureVec [none, none]

private def heapTupleNothrow : Slice Bool := Slice.from [true] (by scalar_tac)

private theorem heapTupleDefs :
    mach.validate_regalloc_w_loop1 heapTupleFunc.blocks heapTupleLocs true 0#usize = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv)

private theorem heapTupleInterference : mach.validate_regalloc_w_loop2 heapTupleFunc.id heapTupleFunc.mod_atom heapTupleFunc.fun_atom
    heapTupleFunc.arity heapTupleFunc.conv heapTupleFunc.param_types heapTupleFunc.ret_types heapTupleFunc.blocks heapTupleFunc.val_types
    live webs heapTupleLocs true 0#usize ⟨regMarks 0#u32 0#u32 0#u32, 0#u32⟩ = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv)

private theorem heapTupleValidation :
    mach.validate_regalloc_w heapTupleFunc live webs .LinuxX86_64 heapTupleAssignment = ok (.Ok heapTupleLocs) := by
  have hfunc : core.cmp.PartialEq.ne.trait_default ssa.FuncId.Insts.CoreCmpPartialEqFuncId
      heapTupleAssignment.func heapTupleFunc.id = ok false := by
    conv_lhs => cbv
  have hframe : heapTupleAssignment.frame_size % 8#u32 = ok 0#u32 := by rfl
  have hsize : ¬ heapTupleAssignment.frame_size > mach.MAX_SPILL_BYTES := by
    unfold heapTupleAssignment mach.MAX_SPILL_BYTES
    scalar_tac
  have hloc : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      BeamcCore.Mach.witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new (Option witness.PhysLoc))
      heapTupleFunc.val_types.len none = ok heapTupleEmptyLocs := by
    fixture_run
  have div : (UScalar.cast .Usize mach.MAX_SPILL_BYTES) / 8#usize = ok 2048#usize := by
    fixture_run
  have add0 : (64#usize : Usize) + 2048#usize = ok 2112#usize := by
    fixture_run
  have add1 : (2112#usize : Usize) + 1#usize = ok 2113#usize := by
    fixture_run
  have same : ((0#u32 : U32) != 0#u32) = false := by decide
  have tupleLocs : mach.validate_regalloc_w_loop0 heapTupleFunc.val_types heapTupleAssignment.frame_size
      heapTupleAssignment.assignments mach.X86_REGS.alloc mach.X86_REGS.falloc heapTupleFunc.val_types.len
      heapTupleEmptyLocs (-1)#i64 true false 0#usize = ok (heapTupleLocs, true, false) := by
    fixture_run
  simp only [mach.validate_regalloc_w, mach.reg_info, hfunc, hframe, same, hsize, bind_ok,
    Bool.false_eq_true, ite_false, hloc, tupleLocs, lift, div, add0, add1,
    resizeMarks]
  change Std.bind (mach.validate_regalloc_w_loop1 heapTupleFunc.blocks heapTupleLocs true 0#usize) _ = _
  rw [heapTupleDefs, bind_ok]
  change Std.bind (mach.validate_regalloc_w_loop2 heapTupleFunc.id heapTupleFunc.mod_atom heapTupleFunc.fun_atom
    heapTupleFunc.arity heapTupleFunc.conv heapTupleFunc.param_types heapTupleFunc.ret_types heapTupleFunc.blocks heapTupleFunc.val_types
    live webs heapTupleLocs true 0#usize ⟨zeroMarks, 0#u32⟩) _ = _
  rw [clearRegMarks, heapTupleInterference, bind_ok]
  rfl

private theorem heapTupleAllocation :
    mach.select_regalloc heapTupleFunc live webs .LinuxX86_64 heapTupleWitnesses =
      ok (.Ok (heapTupleAssignment, heapTupleLocs, .Witness)) := by
  have found : mach.find_witness heapTupleWitnesses heapTupleFunc.id = ok (some 0#usize) := by
    fixture_run
  have atZero : Slice.index_usize heapTupleWitnesses 0#usize = ok heapTupleAssignment :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have compact :
      mach.compact_witness_spills heapTupleFunc live webs .LinuxX86_64 heapTupleAssignment heapTupleLocs =
        ok (heapTupleAssignment, heapTupleLocs) := by
    fixture_run
  simp only [mach.select_regalloc, found, bind_ok, atZero, heapTupleValidation, compact]
  rfl

private theorem heapTupleLive : lower_rt.compute_liveness heapTupleFunc = ok live := by fixture_run

private theorem heapTupleWebs : lower_rt.bs_webs_lv heapTupleFunc live = ok webs := by fixture_run

private theorem heapTupleLow :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
      heapTupleProgram.functions 0#usize =
      ok ⟨heapTupleFunc, heapTupleSites⟩ :=
  BeamcProofs.Sim.vec_index_at _ _ _ rfl

private def heapTupleSelect :=
  mach.select_function heapTupleProgram 0#usize .LinuxX86_64 heapTupleWitnesses heapTupleNothrow false

private def heapTupleInit :=
  selectFunctionInit heapTupleProgram 0#usize .LinuxX86_64 heapTupleWitnesses heapTupleNothrow false

private structure HeapTupleStages where
  regs : mach.RegInfo
  propagate : Bool
  skipped : List U32
  rejoin : alloc.vec.Vec (U32 × U64)
  labels : U32
  tables : alloc.vec.Vec mach.JumpTable
  rows : List mach.MachOp

private def heapTupleStagesOf (s selected : mach.Sel) (rows : List mach.MachOp) : HeapTupleStages :=
  ⟨s.ri, selected.propagate_used, selected.skipped_safepoints.val, selected.rejoin,
    selected.next_label, selected.jump_tables, rows⟩

private def heapTupleRowsFrom
    (init : Result (mach.Sel × lower_rt.Liveness × Slice U32 × alloc.vec.Vec mach.MachSafepoint)) :
    Result HeapTupleStages := do
  let state ← init
  let prologue ← mach.emit_function_prologue state.1
  match prologue.1 with
  | .Err _ => fail .panic
  | .Ok grow =>
    let result ← mach.select_function_blocks prologue.2 state.2.1 state.2.2.1 state.2.2.2.len
    match result with
    | .Err _ => fail .panic
    | .Ok selected =>
      let raw ← mach.merge_function_ops state.1.frame grow selected.ops selected.cold
      ok (heapTupleStagesOf state.1 selected raw.val)

private theorem heapTupleRowsFrom_success {init s live offsets points prologue grow selected merged count}
    (startup : init = ok (s, live, offsets, points))
    (prologueRun : mach.emit_function_prologue s = ok (.Ok grow, prologue))
    (pointsCount : points.len = count)
    (blocksRun : mach.select_function_blocks prologue live offsets count = ok (.Ok selected))
    (mergeRun : mach.merge_function_ops s.frame grow selected.ops selected.cold = ok merged) :
    heapTupleRowsFrom init = ok (heapTupleStagesOf s selected merged.val) := by
  simp only [heapTupleRowsFrom, startup, bind_ok, prologueRun, pointsCount, blocksRun, mergeRun]

private def heapTupleStages := heapTupleRowsFrom heapTupleInit

private def heapTupleStart : mach.Sel :=
  { answerBlockSel with
    prog := heapTupleProgram, f := heapTupleFunc, locs := heapTupleLocs
    ops := fixtureVec [.FrameEnter 8#u32, .MovRR 0#u8 7#u8, .Label 0#u32]
    plan := { answerBlockSel.plan with
      consts := fixtureVec [none, none]
      skip_def := fixtureVec [false, false] }
    det := ⟨2#usize, fixtureVec [0#u32, 1#u32, 2#u32, 3#u32],
      fixtureVec [1#u32, 0#u32, 0#u32], fixtureVec [0#u32, 1#u32, 2#u32],
      fixtureVec [1#u32, 0#u32], fixtureVec [0#u32, 0#u32, 0#u32], fixtureVec []⟩
    save_off := fixtureVec [0#i32], next_label := 4#u32 }

private def heapTupleChoice := guardedChoices heapTupleStart 2#u32 heapTupleOp

private theorem heapTupleSucceeds : heapTupleChoice.isSome := by fixture_run

private def heapTupleBuilt := heapTupleChoice.get heapTupleSucceeds

private def heapTupleOps : List mach.MachOp :=
  [.Store 0#u8 13#u8 8#i32, .MovRI 10#u8 64#u64, .Store 10#u8 13#u8 0#i32,
    .Lea 0#u8 13#u8 2#i32, .AluRI .Add 13#u8 16#i32]

private def heapTupleReturns : List mach.MachOp := [.FrameExit 8#u32, .Ret]

private def heapTupleRaw : List mach.MachOp :=
  heapTupleBuilt.2.ops.val ++ (heapTupleReturns ++ heapTupleBuilt.2.cold.val)

private def heapTupleRawLiteral : List mach.MachOp :=
  [.FrameEnter 8#u32, .MovRR 0#u8 7#u8, .Label 0#u32,
    .Lea 10#u8 13#u8 16#i32, .Load 11#u8 15#u8 abi.CTX_OFF_HEAP_LIMIT,
    .CmpRR 10#u8 11#u8, .Jcc .Ugt 4#u32, .Label 5#u32] ++ heapTupleOps ++
  [.FrameExit 8#u32, .Ret, .Label 4#u32, .Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8,
    .MovRI 6#u8 2#u64, .CallRt .GcAlloc 0#u32, .Load 0#u8 4#u8 0#i32, .Jmp 5#u32]

private theorem heapTupleLocalRows : heapTupleRaw = heapTupleRawLiteral := by
  fixture_run

private def heapTupleField : mach.MachOp := .Store 0#u8 13#u8 8#i32

private def heapTupleGuardedRows (suffix : List mach.MachOp)
    (bound : (heapTupleRawLiteral.take 8 ++ suffix).length ≤ Usize.max) : mach.Sel :=
  fixtureRows heapTupleBuilt.1 (heapTupleRawLiteral.take 8 ++ suffix) bound

private theorem heapTupleConstructor :
    mach.sel_instr heapTupleBuilt.1 heapTupleOp = ok (.Ok (), heapTupleBuilt.2) ∧
      heapTupleBuilt.2.ops.val = heapTupleBuilt.1.ops.val ++ heapTupleOps ∧
      heapTupleBuilt.2.in_cold = false := by
  let elements := heapTupleGuardedRows [heapTupleField]
    (by simp [heapTupleRawLiteral, heapTupleOps]; scalar_tac)
  let loaded := heapTupleGuardedRows [heapTupleField, .MovRI 10#u8 64#u64]
    (by simp [heapTupleRawLiteral, heapTupleOps]; scalar_tac)
  let stored := heapTupleGuardedRows [heapTupleField, .MovRI 10#u8 64#u64, .Store 10#u8 13#u8 0#i32]
    (by simp [heapTupleRawLiteral, heapTupleOps]; scalar_tac)
  let tagged := heapTupleGuardedRows
    [heapTupleField, .MovRI 10#u8 64#u64, .Store 10#u8 13#u8 0#i32, .Lea 0#u8 13#u8 2#i32]
    (by simp [heapTupleRawLiteral, heapTupleOps]; scalar_tac)
  have field : mach.emit_tuple_elements heapTupleBuilt.1 heapTupleElems.deref
      heapTupleBuilt.1.ri.heap 0#i32 heapTupleBuilt.1.ri.s0 = ok (.Ok (), elements) := by
    dsimp only [elements]
    fixture_run
  have elementRows : elements.ops.val = heapTupleBuilt.1.ops.val ++ [heapTupleField] := by
    dsimp only [elements]
    fixture_run
  have hot : elements.in_cold = false := by
    dsimp only [elements]
    fixture_run
  obtain ⟨chosen, rows, mode, _⟩ := sel_instr_make_tuple_heap (s := heapTupleBuilt.1) (dst := 1#u32)
    (elems := heapTupleElems) (elements := elements) (headerReg := loaded) (headerStored := stored)
    (tagged := tagged) (bumped := heapTupleBuilt.2) (out := heapTupleBuilt.2)
    (elementOps := [heapTupleField]) (headerKind := 0#u64) (header := 64#u64)
    (words := 2#i32) (bytes := 16#i32) (result := 0#u8) (place := .Reg 0#u8)
    (by fixture_run) (by fixture_run) field elementRows hot
    (by fixture_run) (by fixture_run) (by dsimp only [elements, loaded]; fixture_run)
    (by dsimp only [loaded, stored]; fixture_run) (by dsimp only [stored]; fixture_run)
    (by dsimp only [stored, tagged]; fixture_run) (by fixture_run) (by fixture_run)
    (by dsimp only [tagged]; fixture_run) (by fixture_run) (by fixture_run)
  have payload :
      ([heapTupleField] ++ [.MovRI heapTupleBuilt.1.ri.s0 64#u64,
        .Store heapTupleBuilt.1.ri.s0 heapTupleBuilt.1.ri.heap 0#i32,
        .Lea 0#u8 heapTupleBuilt.1.ri.heap 2#i32,
        .AluRI .Add heapTupleBuilt.1.ri.heap 16#i32]) ++
        putOps (.Reg 0#u8) heapTupleBuilt.2.ri.sp 0#u8 = heapTupleOps := by fixture_run
  rw [payload] at rows
  exact ⟨chosen, rows, mode⟩

private theorem heapTupleRawEntry {m : MState} (entry : m.pc = 0)
    (enough : heapCheckExceeds mach.X86_REGS 16#i32 m = false) :
    ∃ finish, Star (functionLTS .LinuxX86_64 4#u8 heapTupleRaw) m [] finish ∧
      heapTupleRaw[finish.pc]? = some (.FrameExit 8#u32) ∧
      heapTupleRaw[finish.pc + 1]? = some .Ret ∧
      finish.regs 0 = m.regs 13 + 2#64 ∧ finish.regs 13 = m.regs 13 + 16#64 ∧
      finish.mem = (m.mem.write64 (m.regs 13 + 8#64) (m.regs 7)).write64 (m.regs 13) 64#64 := by
  have chosen : heapTupleChoice = some heapTupleBuilt := by simp [heapTupleBuilt]
  have check := (guardedChoices_run (show heapTupleChoice =
    some (heapTupleBuilt.1, heapTupleBuilt.2) from chosen)).1
  obtain ⟨choose, rows, mode⟩ := heapTupleConstructor
  let framed := (frameEffect .LinuxX86_64 4#u8 true 8#u32 m).adv
  let copied := (framed.set 0 (framed.regs 7)).adv
  let entered := copied.adv
  have frameAt : heapTupleRaw[m.pc]? = some (.FrameEnter 8#u32) := by
    rw [entry]
    rw [heapTupleLocalRows]
    rfl
  have frame : FunctionStep .LinuxX86_64 4#u8 heapTupleRaw m framed :=
    .enterFrame (by rw [mach.MAX_FRAME_BYTES]; decide) frameAt
  have framePC : framed.pc = 1 := by simp [framed, MState.adv, frameEffect_pc, entry]
  have copy : MachStep heapTupleRaw framed copied := by
    apply MachStep.movRR (d := 0#u8) (s := 7#u8)
    · rw [framePC, heapTupleLocalRows]
      rfl
    · change (0 : Nat) < 32; decide
    · change (7 : Nat) < 32; decide
  have copyPC : copied.pc = 2 := by simp [copied, MState.adv, MState.set, framePC]
  have label : MachStep heapTupleRaw copied entered := by
    apply MachStep.label (l := 0#u32)
    rw [copyPC]
    rw [heapTupleLocalRows]
    rfl
  have placed : entered.pc = heapTupleStart.ops.val.length := by
    simp [entered, copyPC, MState.adv, heapTupleStart, fixtureVec]
  have frameHeap : entered.regs 13 = m.regs 13 := by
    simp [entered, copied, framed, frameEffect, MState.adv, MState.set, MState.setFlags]
  have frameMem : entered.mem = m.mem := by
    simp [entered, copied, framed, frameEffect, MState.adv, MState.set, MState.setFlags]
  have frameArg : entered.regs 0 = m.regs 7 := by
    simp [entered, copied, framed, frameEffect, MState.adv, MState.set, MState.setFlags]
  have room : heapCheckExceeds mach.X86_REGS 16#i32 entered = false := by
    simpa [heapCheckExceeds, mach.X86_REGS, entered, copied, framed, frameEffect, MState.adv,
      MState.addr, MState.set, MState.setFlags] using enough
  have amount : 8#i32 * UScalar.hcast .I32 (2#u32 : U32) = ok 16#i32 := by fixture_run
  obtain ⟨heap, ctx, s0, s1, distinct, ctxPreserved⟩ := guarded_x86_registers
  obtain ⟨_, _, finish, trace, pc, effect⟩ := heap_check_then_instruction
    (tail := heapTupleReturns ++ heapTupleBuilt.2.cold.val)
    (Q := fun last => last.regs 0 = m.regs 13 + 2#64 ∧ last.regs 13 = m.regs 13 + 16#64 ∧
      last.mem = (m.mem.write64 (m.regs 13 + 8#64) (m.regs 7)).write64 (m.regs 13) 64#64)
    rfl check amount placed heap ctx s0 s1 distinct ctxPreserved room choose rows mode (by
      intro mid mem regs
      have cursor := regs 13 (by unfold heapTupleStart answerBlockSel mach.X86_REGS; decide)
        (by unfold heapTupleStart answerBlockSel mach.X86_REGS; decide)
      have base : mid.regs 13 = m.regs 13 := cursor.trans frameHeap
      have memAt : mid.mem = m.mem := mem.trans frameMem
      have arg := regs 0 (by unfold heapTupleStart answerBlockSel mach.X86_REGS; decide)
        (by unfold heapTupleStart answerBlockSel mach.X86_REGS; decide)
      have value : mid.regs 0 = m.regs 7 := arg.trans frameArg
      refine ⟨by simp [heapTupleOps, FragmentFallsThrough, FallsThrough, Sim.IsGpr], ?_⟩
      simp [heapTupleOps, fragmentState, effOp, Sim.effAluRI, Sim.effAluRI3, Sim.aluVal,
        MState.adv, MState.set, MState.setFlags, MState.addr, MState.store64, base, value, memAt])
  have body : Star (functionLTS .LinuxX86_64 4#u8 heapTupleRaw) entered [] finish :=
    local_function_trace trace
  refine ⟨finish, .step (e := none) ⟨rfl, frame⟩
    (.step (e := none) ⟨rfl, .localStep copy⟩
      (.step (e := none) ⟨rfl, .localStep label⟩ body)), ?_, ?_, effect⟩
  · rw [pc]
    simp [heapTupleRaw, heapTupleReturns]
  · rw [pc]
    simp [heapTupleRaw, heapTupleReturns]

private def heapTupleFinalCode : List mach.MachOp :=
  [.FrameEnter 8#u32, .MovRR 0#u8 7#u8,
    .Lea 10#u8 13#u8 16#i32, .Load 11#u8 15#u8 abi.CTX_OFF_HEAP_LIMIT,
    .CmpRR 10#u8 11#u8, .Jcc .Ugt 4#u32, .Label 5#u32] ++ heapTupleOps ++
  [.FrameExit 8#u32, .Ret, .Trap, .Label 4#u32, .Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8,
    .MovRI 6#u8 2#u64, .CallRt .GcAlloc 0#u32, .Load 0#u8 4#u8 0#i32, .Jmp 5#u32]

private def heapTupleMach : mach.PhysMachFunction :=
  { answerMach with
    arity := 1#u16
    nparams := 1#u32
    regalloc := heapTupleAssignment
    num_labels := 6#u32
    ops := fixtureVec heapTupleFinalCode (by simp [heapTupleFinalCode, heapTupleOps]; scalar_tac)
    safepoints := fixtureVec [⟨0#u32, fixtureVec [⟨.StackSlot, .TaggedTerm, 0#i16⟩]⟩] }

private theorem heapTupleSelected : heapTupleSelect = ok (.Ok heapTupleMach) := by
  simp only [heapTupleSelect, mach.select_function, heapTupleLow, bind_ok, heapTupleLive,
    heapTupleWebs, heapTupleAllocation, core.result.Result.Insts.CoreOpsTry.branch]
  fixture_run

private def heapTupleRejoin : alloc.vec.Vec (U32 × U64) := fixtureVec [(5#u32, 1#u64)]

private def heapTupleTables : alloc.vec.Vec mach.JumpTable := fixtureVec []

private def heapTupleExpected : HeapTupleStages :=
  ⟨mach.X86_REGS, false, [], heapTupleRejoin, 6#u32, heapTupleTables, heapTupleRawLiteral⟩

private theorem heapTupleProductionRows : heapTupleStages = ok heapTupleExpected := by
  simp only [heapTupleStages, heapTupleRowsFrom, heapTupleInit, selectFunctionInit, heapTupleLow, bind_ok,
    heapTupleLive, heapTupleWebs, heapTupleAllocation]
  fixture_run

private def heapTupleClean : alloc.vec.Vec mach.MachOp :=
  fixtureVec (heapTupleFinalCode.take 14 ++ heapTupleFinalCode.drop 15) (by
    simp [heapTupleFinalCode, heapTupleOps]
    scalar_tac)

private theorem heapTupleLayout {s selected : mach.Sel} {merged : alloc.vec.Vec mach.MachOp}
    {points : alloc.vec.Vec mach.MachSafepoint}
    (post : FunctionPostprocess s selected merged points heapTupleMach)
    (target : s.target = .LinuxX86_64)
    (stages : heapTupleStagesOf s selected merged.val = heapTupleExpected) :
    ∃ map, FinalLayout merged.val heapTupleMach.ops.val map := by
  let remove := fun label : U32 => decide (label = 0#u32)
  let input := fixtureVec heapTupleRawLiteral (by simp [heapTupleRawLiteral, heapTupleOps]; scalar_tac)
  have regs : s.ri = mach.X86_REGS := congrArg HeapTupleStages.regs stages
  have noPropagation : selected.propagate_used = false := congrArg HeapTupleStages.propagate stages
  have noSkipped : selected.skipped_safepoints.val = [] := congrArg HeapTupleStages.skipped stages
  have rejoin : selected.rejoin = heapTupleRejoin := congrArg HeapTupleStages.rejoin stages
  have labels : selected.next_label = 6#u32 := congrArg HeapTupleStages.labels stages
  have tables : selected.jump_tables = heapTupleTables := congrArg HeapTupleStages.tables stages
  have raw : merged = input := by
    apply alloc.vec.Vec.ext
    exact congrArg HeapTupleStages.rows stages
  rw [raw] at post ⊢
  have elision : mach.peephole.elide_fallthrough_jmps input.deref = ok input := by
    dsimp only [input]
    fixture_run
  have forwarding : mach.forward_spill_loads input.deref s.ri selected.rejoin.deref
      selected.next_label selected.jump_tables.deref = ok input := by
    rw [regs, rejoin, labels, tables]
    dsimp only [input]
    fixture_run
  have cleanup : mach.peephole.run input.deref selected.jump_tables.deref_mut.1 selected.next_label
      s.ri s.target = ok (heapTupleClean, heapTupleTables.deref, 6#u32) := by
    rw [regs, target, labels, tables]
    dsimp only [input]
    fixture_run
  apply post.layout_of_label_cleanup (remove := remove) noPropagation noSkipped
    (elision := elision) (forwarding := forwarding) (spill := rfl) (peephole := cleanup)
  · intro label i j first second
    have left := BeamcProofs.Sim.getSome_lt first
    have right := BeamcProofs.Sim.getSome_lt second
    change i < 22 at left
    change j < 22 at right
    interval_cases i <;> simp [LabelAt, input, heapTupleRawLiteral, heapTupleOps, fixtureVec] at first
    all_goals subst label
    all_goals interval_cases j <;> simp [LabelAt, input, heapTupleRawLiteral, heapTupleOps, fixtureVec] at second ⊢
  · dsimp only [remove, input]
    fixture_run
  · intro label removed pc
    have isZero : label = 0#u32 := of_decide_eq_true removed
    subst label
    constructor
    · intro read
      have bound := BeamcProofs.Sim.getSome_lt read
      change pc < 22 at bound
      interval_cases pc <;> simp [input, heapTupleRawLiteral, heapTupleOps, fixtureVec] at read
    · intro cc read
      have bound := BeamcProofs.Sim.getSome_lt read
      change pc < 22 at bound
      interval_cases pc <;> simp [input, heapTupleRawLiteral, heapTupleOps, fixtureVec] at read

/-- The real selector emits this function with a GC safepoint. A caller with
    two free heap words reaches the final return with a tagged one-field tuple.
    The parameter and arity header are present in the final memory. -/
theorem select_heap_tuple_from_entry (m : MState) (entry : m.pc = 0)
    (enough : heapCheckExceeds mach.X86_REGS 16#i32 m = false) :
    heapTupleSelect = ok (.Ok heapTupleMach) ∧
    ∃ finish, Star (functionLTS .LinuxX86_64 4#u8 heapTupleMach.ops.val) m [] finish ∧
      heapTupleMach.ops.val[finish.pc]? = some (.FrameExit 8#u32) ∧
      heapTupleMach.ops.val[finish.pc + 1]? = some .Ret ∧
      finish.regs 0 = m.regs 13 + 2#64 ∧ finish.regs 13 = m.regs 13 + 16#64 ∧
      finish.mem = (m.mem.write64 (m.regs 13 + 8#64) (m.regs 7)).write64 (m.regs 13) 64#64 := by
  refine ⟨heapTupleSelected, ?_⟩
  have sp : mach.X86_REGS.sp = 4#u8 := by unfold mach.X86_REGS; rfl
  have frameSize : heapTupleMach.frame_size = 8#u32 := rfl
  rw [← sp, ← frameSize]
  apply select_function_final_refines entry heapTupleSelected (ri := mach.X86_REGS) rfl
    (Q := fun regs mem => regs 0 = m.regs 13 + 2#64 ∧ regs 13 = m.regs 13 + 16#64 ∧
      mem = (m.mem.write64 (m.regs 13 + 8#64) (m.regs 7)).write64 (m.regs 13) 64#64)
  intro s prologue selected grow count lv offsets merged points init _ targetAt _ _ _
    _ prologueRun blocksRun mergeRun pointsCount post
  have pipeline : heapTupleStages = ok (heapTupleStagesOf s selected merged.val) :=
    heapTupleRowsFrom_success init prologueRun pointsCount blocksRun mergeRun
  have equations := Result.ok_injective (pipeline.symm.trans heapTupleProductionRows)
  have regs : s.ri = mach.X86_REGS := congrArg HeapTupleStages.regs equations
  have stack : s.ri.sp = 4#u8 := congrArg mach.RegInfo.sp regs |>.trans sp
  have raw : merged.val = heapTupleRawLiteral := congrArg HeapTupleStages.rows equations
  have frame : s.frame = 8#u32 := post.frame.symm
  obtain ⟨finish, trace, atExit, atRet, tagged, bumped, stored⟩ := heapTupleRawEntry entry enough
  obtain ⟨map, layout⟩ := heapTupleLayout post targetAt equations
  refine ⟨map, finish, layout, ?_, ?_, ?_, tagged, bumped, stored⟩
  · rw [raw, ← heapTupleLocalRows, targetAt, stack]
    exact trace
  · rw [raw, ← heapTupleLocalRows, frame]
    exact atExit
  · rwa [raw, ← heapTupleLocalRows]
end

end BeamcProofs.Mach.SelectRefinement
