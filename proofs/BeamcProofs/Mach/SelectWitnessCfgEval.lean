import BeamcCore.Mach.Funs

namespace BeamcProofs.Mach.SelectRefinement.CfgWitness

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach beamc_core

-- Evaluate the small finite production fixture under the kernel's two
-- supported pointer widths. These rules remain local to this file.
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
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


def fixtureVec (xs : List α) (bound : xs.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α := alloc.vec.Vec.from xs bound

def sourceRows : List mach.MachOp :=
  [.CmpRI 0#u8 0#i32, .Jcc .Eq 1#u32, .Jmp 2#u32,
    .Label 1#u32, .MovRI 0#u8 42#u64, .Jmp 3#u32,
    .MovRI 0#u8 99#u64,
    .Label 2#u32, .MovRI 0#u8 7#u64, .Jmp 4#u32,
    .Label 3#u32, .Ret, .Label 4#u32, .Trap]

def finalRows : List mach.MachOp :=
  [.CmpRI 0#u8 0#i32, .Jcc .Ne 2#u32, .MovRI 0#u8 42#u64, .Ret,
    .Label 2#u32, .MovRI 0#u8 7#u64, .Trap]

def tables : Slice mach.JumpTable := Slice.from [] (by scalar_tac)

private abbrev input := fixtureVec sourceRows (by unfold sourceRows; scalar_tac)
private abbrev output := fixtureVec finalRows (by unfold finalRows; scalar_tac)

local macro "evaluate_cfg" : tactic =>
  `(tactic| rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl)

private theorem copyInput :
    alloc.slice.Slice.to_vec mach.MachOp.Insts.CoreCloneClone input.deref = ok input := by
  evaluate_cfg

private def firstRows : List mach.MachOp :=
  [.CmpRI 0#u8 0#i32, .Jcc .Ne 2#u32, .Label 1#u32,
    .MovRI 0#u8 42#u64, .Ret, .MovRI 0#u8 99#u64,
    .Label 2#u32, .MovRI 0#u8 7#u64, .Trap,
    .Label 3#u32, .Ret, .Label 4#u32, .Trap]

private abbrev intermediate := fixtureVec firstRows (by unfold firstRows; scalar_tac)

private theorem roundOne :
    mach.peephole.simplify_cfg_fixpoint_loop.body 5#u32 input tables 0#usize =
      ok (cont (intermediate, tables, 1#usize)) := by
  evaluate_cfg

private theorem roundTwo :
    mach.peephole.simplify_cfg_fixpoint_loop.body 5#u32 intermediate tables 1#usize =
      ok (cont (output, tables, 2#usize)) := by
  evaluate_cfg

private theorem roundThree :
    mach.peephole.simplify_cfg_fixpoint_loop.body 5#u32 output tables 2#usize =
      ok (done (output, tables)) := by
  evaluate_cfg

private theorem firstCfg :
    mach.peephole.simplify_cfg_fixpoint input tables 5#u32 = ok (output, tables) := by
  let body := fun (st : alloc.vec.Vec mach.MachOp × Slice mach.JumpTable × Usize) =>
    mach.peephole.simplify_cfg_fixpoint_loop.body 5#u32 st.1 st.2.1 st.2.2
  change loop body (input, tables, 0#usize) = _
  have first : body (input, tables, 0#usize) = ok (cont (intermediate, tables, 1#usize)) := roundOne
  have second : body (intermediate, tables, 1#usize) = ok (cont (output, tables, 2#usize)) := roundTwo
  have third : body (output, tables, 2#usize) = ok (done (output, tables)) := roundThree
  rw [loop.eq_1, first, bind_ok]
  change loop body (intermediate, tables, 1#usize) = _
  rw [loop.eq_1, second, bind_ok]
  change loop body (output, tables, 2#usize) = _
  rw [loop.eq_1, third, bind_ok]

private theorem localPass :
    mach.peephole.peephole_local_twice output.deref tables 5#u32 mach.X86_REGS .LinuxX86_64 =
      ok output := by
  evaluate_cfg

private theorem secondCfg :
    mach.peephole.simplify_cfg_fixpoint output tables 5#u32 = ok (output, tables) := by
  evaluate_cfg

private theorem tails :
    mach.peephole.merge_tail_fixpoint output tables 5#u32 .LinuxX86_64 =
      ok ((output, 5#u32), tables) := by
  evaluate_cfg

theorem cfg_peephole_output :
    mach.peephole.run input.deref tables 5#u32 mach.X86_REGS .LinuxX86_64 =
      ok (output, tables, 5#u32) := by
  unfold mach.peephole.run
  rw [copyInput, bind_ok, firstCfg, bind_ok]
  change (do
    let cur ← mach.peephole.peephole_local_twice output.deref tables 5#u32 mach.X86_REGS .LinuxX86_64
    let (cfg, cfgTables) ← mach.peephole.simplify_cfg_fixpoint cur tables 5#u32
    let ((ops, labels), mergedTables) ←
      mach.peephole.merge_tail_fixpoint cfg cfgTables 5#u32 .LinuxX86_64
    ok (ops, mergedTables, labels)) = _
  simp only [bind_tc_eq, localPass, bind_ok, secondCfg]
  change (do
    let ((ops, labels), mergedTables) ←
      mach.peephole.merge_tail_fixpoint output tables 5#u32 .LinuxX86_64
    ok (ops, mergedTables, labels)) = _
  simp only [bind_tc_eq, tails, bind_ok]

end BeamcProofs.Mach.SelectRefinement.CfgWitness
