import BeamcCore.CertCheck.Funs

namespace BeamcProofs.CertCheck.Eval

open Aeneas Aeneas.Std Result ControlFlow beamc_core

-- Scoped evaluation rules for closed extracted certcheck fixtures (a copy of
-- `Mach/SelectFixtureEval.lean`, without the Mach slice).
attribute [scoped cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [scoped cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
scoped cbv_simproc ↓ resolveHostBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
scoped cbv_simproc ↓ resolveHostBitsProjection ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [scoped cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone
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

@[scoped cbv_eval] private theorem evalSliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (cloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, cloneList_eq, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]

@[scoped cbv_eval] private theorem evalExtendFromSlice {T : Type}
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

@[scoped cbv_eval] private theorem evalPure {α : Type} (x : α) : (pure x : Result α) = ok x := rfl
@[scoped cbv_eval] private theorem evalBind {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[scoped cbv_eval] private theorem evalMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[scoped cbv_eval] private theorem evalUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[scoped cbv_eval] private theorem evalU32Max : U32.max = 4294967295 := by scalar_tac
@[scoped cbv_eval] private theorem evalScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[scoped cbv_eval] private theorem evalScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[scoped cbv_eval] private theorem evalIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[scoped cbv_eval] private theorem evalIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
@[scoped cbv_eval] private theorem evalIsizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
@[scoped cbv_eval] private theorem evalI64NumBits : IScalarTy.I64.numBits = 64 := rfl
@[scoped cbv_eval] private theorem evalI32NumBits : IScalarTy.I32.numBits = 32 := rfl
@[scoped cbv_eval] private theorem evalI16NumBits : IScalarTy.I16.numBits = 16 := rfl
@[scoped cbv_eval] private theorem evalI8NumBits : IScalarTy.I8.numBits = 8 := rfl
@[scoped cbv_eval] private theorem evalI128NumBits : IScalarTy.I128.numBits = 128 := rfl
@[scoped cbv_eval] private theorem evalUsizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
@[scoped cbv_eval] private theorem evalU64NumBits : UScalarTy.U64.numBits = 64 := rfl
@[scoped cbv_eval] private theorem evalU32NumBits : UScalarTy.U32.numBits = 32 := rfl
@[scoped cbv_eval] private theorem evalU16NumBits : UScalarTy.U16.numBits = 16 := rfl
@[scoped cbv_eval] private theorem evalU8NumBits : UScalarTy.U8.numBits = 8 := rfl
@[scoped cbv_eval] private theorem evalU128NumBits : UScalarTy.U128.numBits = 128 := rfl
attribute [scoped cbv_opaque] Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1
@[scoped cbv_eval] private theorem evalIScalarDecEq (ty : IScalarTy) (a b : IScalar ty) :
    Aeneas.Std.instDecidableEqIScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
@[scoped cbv_eval] private theorem evalUScalarDecEq (ty : UScalarTy) (a b : UScalar ty) :
    Aeneas.Std.instDecidableEqUScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
attribute [scoped cbv_opaque] alloc.vec.from_elem_global

@[scoped cbv_eval] private theorem replicateVec {T : Type} (inst : core.clone.Clone T)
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

attribute [scoped cbv_opaque] Array.clone

@[scoped cbv_eval] private theorem evalArrayClone {T : Type} {n : Usize}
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

attribute [scoped cbv_opaque] core.slice.Slice.fill

@[scoped cbv_eval] private theorem evalSliceFill {T : Type} (inst : core.clone.Clone T)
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


attribute [scoped cbv_opaque] Aeneas.Std.Option.ofResult
@[scoped cbv_eval] private theorem evalOptionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by simp [Aeneas.Std.Option.ofResult]
@[scoped cbv_eval] private theorem evalOptionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by simp [Aeneas.Std.Option.ofResult]

macro "certcheck_eval" : tactic =>
  `(tactic| rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl)

end BeamcProofs.CertCheck.Eval
