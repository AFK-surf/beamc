import BeamcProofs.Opt.FullPassSound.All12.RealOptimizeProgram

/-! # Shared `cbv` Evaluation Helpers (`All12/CbvEvalHelpers.lean`)

Centralizes the Aeneas `Result`/`Vec`/`Slice`/scalar `cbv_eval` lemmas shared across
the `All12` staged optimizer evaluation modules (`SpecLoop*Cbv` and future modules),
eliminating ~450 lines of duplicated boilerplate without modifying any pre-existing
heavy `*Cbv` modules. -/

namespace BeamcProofs.Opt.FullPassSound.CbvEvalHelpers

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt

/-- Executable list-cloning helper matching `List.mapM_with_length` for `cbv`. -/
def cloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (cloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

theorem cloneList_eq {T : Type} (c : T → Result T) (l : List T) :
    cloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [cloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [cloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

theorem sliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (cloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, cloneList_eq, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]

theorem extendFromSlice {T : Type}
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

theorem pureEq {α : Type} (x : α) : (pure x : Result α) = ok x := rfl
theorem bindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
theorem monadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
theorem usizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
theorem u32Max : U32.max = 4294967295 := by scalar_tac
theorem scalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
theorem scalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
theorem intMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
theorem intMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
theorem isizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
theorem i64NumBits : IScalarTy.I64.numBits = 64 := rfl
theorem i32NumBits : IScalarTy.I32.numBits = 32 := rfl
theorem i16NumBits : IScalarTy.I16.numBits = 16 := rfl
theorem i8NumBits : IScalarTy.I8.numBits = 8 := rfl
theorem i128NumBits : IScalarTy.I128.numBits = 128 := rfl
theorem usizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
theorem u64NumBits : UScalarTy.U64.numBits = 64 := rfl
theorem u32NumBits : UScalarTy.U32.numBits = 32 := rfl
theorem u16NumBits : UScalarTy.U16.numBits = 16 := rfl
theorem u8NumBits : UScalarTy.U8.numBits = 8 := rfl
theorem u128NumBits : UScalarTy.U128.numBits = 128 := rfl

theorem iScalarDecEq (ty : IScalarTy) (a b : IScalar ty) :
    Aeneas.Std.instDecidableEqIScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _

theorem uScalarDecEq (ty : UScalarTy) (a b : UScalar ty) :
    Aeneas.Std.instDecidableEqUScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _

theorem optionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by simp [Aeneas.Std.Option.ofResult]

theorem optionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by simp [Aeneas.Std.Option.ofResult]

theorem optScalarRounds : opt.SCALAR_ROUNDS = 3#u32 := by
  unfold opt.SCALAR_ROUNDS; rfl

end BeamcProofs.Opt.FullPassSound.CbvEvalHelpers
