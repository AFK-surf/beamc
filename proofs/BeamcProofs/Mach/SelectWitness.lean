import BeamcProofs.Mach.SelectProgram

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

end BeamcProofs.Mach.SelectRefinement
