import BeamcProofs.Ssa.VerifyCommon

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Ssa
open BeamcCore.Opt

def slot (xs : List Std.U32) (i : Nat) : Std.U32 := xs[i]?.getD ssa.verify.NONE

def marked (pre : List Std.U32) (v : Nat) : Prop := slot pre v ≠ ssa.verify.NONE

def timeOf (xs : List Std.U32) (v : Nat) : Nat := (slot xs v).val

theorem slot_of_lt {xs : List Std.U32} {i : Nat} (h : i < xs.length) : slot xs i = xs[i] := by
  simp [slot, List.getElem?_eq_getElem h]

theorem slot_of_ge {xs : List Std.U32} {i : Nat} (h : xs.length ≤ i) : slot xs i = ssa.verify.NONE := by
  simp [slot, List.getElem?_eq_none h]

theorem marked_in_range {xs : List Std.U32} {i : Nat} (h : marked xs i) : i < xs.length := by
  by_contra hc
  exact h (slot_of_ge (by omega))

theorem sidx_slot {xs : Slice Std.U32} {i : Std.Usize} {v : Std.U32}
    (h : Slice.index_usize xs i = ok v) : i.val < xs.val.length ∧ v = slot xs.val i.val := by
  obtain ⟨hi, he⟩ := sidx_ok _ _ _ h
  exact ⟨hi, he.trans (slot_of_lt hi).symm⟩

theorem slot_set_self {xs : List Std.U32} {i : Nat} {v : Std.U32} (h : i < xs.length) :
    slot (xs.set i v) i = v := by
  simp [slot, List.getElem?_set_self h]

theorem slot_set_other {xs : List Std.U32} {i j : Nat} {v : Std.U32} (h : i ≠ j) :
    slot (xs.set i v) j = slot xs j := by
  simp [slot, List.getElem?_set_ne h]

theorem update_eq_set {α : Type} {xs out : Slice α} {i : Std.Usize} {v : α}
    (hi : i.val < xs.val.length) (h : Slice.update xs i v = ok out) :
    out.val = xs.val.set i.val v := by
  have spec := Slice.update_spec xs i v hi
  rw [h] at spec
  have he := (WP.spec_ok out).1 spec
  simpa [Slice.set, Slice.setAtNat] using congrArg (fun a : Slice α => a.val) he

theorem node_id_cast (node : Std.Usize) (h : node.val < ssa.verify.NONE.val) :
    (UScalar.cast .U32 node).val = node.val ∧ UScalar.cast .U32 node ≠ ssa.verify.NONE := by
  have he : (UScalar.cast .U32 node).val = node.val := by
    rw [UScalar.cast_val_eq]
    have hbound : node.val < 2 ^ UScalarTy.U32.numBits := by
      simp [none_val, U32.max, U32.numBits] at h
      simp [UScalarTy.numBits]
      omega
    exact Nat.mod_eq_of_lt hbound
  refine ⟨he, fun hsame => ?_⟩
  have hs := congrArg UScalar.val hsame
  omega

end BeamcProofs.Ssa
