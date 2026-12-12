import BeamcProofs.Spec.PureBif
import BeamcProofs.Lift.AtomTable
import BeamcCore.Opt.Funs

/-! # The pure-BIF table is production's

`Spec.pureBif` (the table `Runtime.callBif` consults) equals the extracted
`opt.fold.inline_bif_of` (`crates/beamc-core/src/opt/fold.rs`), the function with which
`fold_one` rewrites a `CallBif` into `Prim Bif`. The set is decided against the Rust function
here, so a change on either side breaks this proof instead of drifting.
-/

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec (pureBif pureBifByName)

private theorem bytes_eq_iff {s nm : String} {lit : Str} (h : lit.val = beamc_core.utf8Bytes nm) :
    (beamc_core.utf8Bytes s == lit.val) = decide (s = nm) := by
  rw [h]
  by_cases e : s = nm
  · subst e; simp
  · have : beamc_core.utf8Bytes s ≠ beamc_core.utf8Bytes nm :=
      fun same => e (BeamcProofs.Lift.AtomTable.utf8Bytes_inj same)
    simp [e, this]

private theorem atom_is_eq (atoms : Slice String) (id : Std.U32) (lit : Str) (nm : String)
    (h : lit.val = beamc_core.utf8Bytes nm) :
    opt.fold.atom_is atoms id lit = ok (decide (atoms.val[id.val]? = some nm)) := by
  have cast : (UScalar.cast .Usize id).val = id.val := by simp
  simp only [opt.fold.atom_is, lift, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, cast]
  cases atoms.val[id.val]? with
  | none => simp
  | some atom =>
    simp only [BeamcCore.Opt.alloc.string.String.Insts.CoreCmpPartialEqStr.eq,
      _root_.alloc.string.String.Insts.CoreCmpPartialEqStr.eq, bytes_eq_iff h, Option.some.injEq]

private theorem s_erlang : (toStr "erlang").val = beamc_core.utf8Bytes "erlang" := by decide +kernel
private theorem s_math : (toStr "math").val = beamc_core.utf8Bytes "math" := by decide +kernel
private theorem s_sqrt : (toStr "sqrt").val = beamc_core.utf8Bytes "sqrt" := by decide +kernel
private theorem s_bnot : (toStr "bnot").val = beamc_core.utf8Bytes "bnot" := by decide +kernel
private theorem s_tuple_size : (toStr "tuple_size").val = beamc_core.utf8Bytes "tuple_size" := by
  decide +kernel
private theorem s_hd : (toStr "hd").val = beamc_core.utf8Bytes "hd" := by decide +kernel
private theorem s_tl : (toStr "tl").val = beamc_core.utf8Bytes "tl" := by decide +kernel
private theorem s_byte_size : (toStr "byte_size").val = beamc_core.utf8Bytes "byte_size" := by
  decide +kernel
private theorem s_bit_size : (toStr "bit_size").val = beamc_core.utf8Bytes "bit_size" := by
  decide +kernel
private theorem s_trunc : (toStr "trunc").val = beamc_core.utf8Bytes "trunc" := by decide +kernel
private theorem s_element : (toStr "element").val = beamc_core.utf8Bytes "element" := by
  decide +kernel
private theorem s_rem : (toStr "rem").val = beamc_core.utf8Bytes "rem" := by decide +kernel
private theorem s_div : (toStr "div").val = beamc_core.utf8Bytes "div" := by decide +kernel
private theorem s_band : (toStr "band").val = beamc_core.utf8Bytes "band" := by decide +kernel
private theorem s_bor : (toStr "bor").val = beamc_core.utf8Bytes "bor" := by decide +kernel
private theorem s_bxor : (toStr "bxor").val = beamc_core.utf8Bytes "bxor" := by decide +kernel
private theorem s_bsl : (toStr "bsl").val = beamc_core.utf8Bytes "bsl" := by decide +kernel
private theorem s_bsr : (toStr "bsr").val = beamc_core.utf8Bytes "bsr" := by decide +kernel

private theorem unary_eq (atoms : Slice String) (f : Std.U32) :
    opt.fold.erlang_unary_bif atoms f =
      ok (match atoms.val[f.val]? with
        | some nm => Spec.pureUnaryByName nm
        | none => none) := by
  simp only [opt.fold.erlang_unary_bif, atom_is_eq atoms f _ _ s_bnot,
    atom_is_eq atoms f _ _ s_tuple_size, atom_is_eq atoms f _ _ s_hd, atom_is_eq atoms f _ _ s_tl,
    atom_is_eq atoms f _ _ s_byte_size, atom_is_eq atoms f _ _ s_bit_size,
    atom_is_eq atoms f _ _ s_trunc, bind_ok]
  cases atoms.val[f.val]? with
  | none => simp
  | some nm =>
    simp only [Option.some.injEq, decide_eq_true_eq, Spec.pureUnaryByName]
    split_ifs <;> rfl

private theorem binary_eq (atoms : Slice String) (f : Std.U32) :
    opt.fold.erlang_binary_bif atoms f =
      ok (match atoms.val[f.val]? with
        | some nm => Spec.pureBinaryByName nm
        | none => none) := by
  simp only [opt.fold.erlang_binary_bif, atom_is_eq atoms f _ _ s_element,
    atom_is_eq atoms f _ _ s_rem, atom_is_eq atoms f _ _ s_div, atom_is_eq atoms f _ _ s_band,
    atom_is_eq atoms f _ _ s_bor, atom_is_eq atoms f _ _ s_bxor, atom_is_eq atoms f _ _ s_bsl,
    atom_is_eq atoms f _ _ s_bsr, bind_ok]
  cases atoms.val[f.val]? with
  | none => simp
  | some nm =>
    simp only [Option.some.injEq, decide_eq_true_eq, Spec.pureBinaryByName]
    split_ifs <;> rfl

theorem inline_bif_of_pureBif (atoms : Slice String) (modAtom funAtom : Std.U32) (arity : Std.Usize) :
    opt.fold.inline_bif_of atoms modAtom funAtom arity =
      ok (pureBif atoms.val modAtom.val funAtom.val arity.val) := by
  have one : (arity = 1#usize) ↔ arity.val = 1 := by
    constructor
    · rintro rfl
      rfl
    · intro h
      exact UScalar.eq_of_val_eq h
  simp only [opt.fold.inline_bif_of, atom_is_eq atoms _ _ _ s_erlang,
    atom_is_eq atoms _ _ _ s_math, atom_is_eq atoms _ _ _ s_sqrt, bind_ok, one, unary_eq,
    binary_eq, pureBif]
  generalize arity.val = n
  cases hm : atoms.val[modAtom.val]? with
  | none =>
    simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, false_and, ite_self]
  | some modName =>
    cases hf : atoms.val[funAtom.val]? with
    | none =>
      simp only [Option.some.injEq, decide_eq_true_eq, reduceCtorEq, decide_false,
        Bool.false_eq_true, ite_false, and_false, ite_self]
      by_cases e : modName = "erlang"
      · simp only [e, ite_true]; rcases n with _ | _ | _ | n <;> rfl
      · simp only [e, ite_false]
    | some funName =>
      simp only [Option.some.injEq, decide_eq_true_eq, pureBifByName]
      by_cases e : modName = "erlang"
      · simp only [e, ite_true]; rcases n with _ | _ | _ | n <;> rfl
      · simp only [e, ite_false]
        by_cases a : n = 1 <;> by_cases m : modName = "math" <;> by_cases q : funName = "sqrt" <;>
          simp [a, m, q]

end BeamcProofs.Opt.FullPassSound.Fold
