/-
  Pure-Lean kernel proof of `ssa.verify.verify_code intBranchUnboxFn = ok 0#u8`
  and `build_segments` edge bound for the Front A-25 branch-narrowing witness
  (`0 sorry`, `0 native_decide`, `0 cbv`).
-/
import BeamcProofs.Opt.Extracted.UnboxIntsBranchWitness

set_option linter.unusedSimpArgs false

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Extracted.KernelEval

private theorem k_none_eq : ssa.verify.NONE = 4294967295#u32 := by
  unfold ssa.verify.NONE core.num.U32.MAX; rfl

private theorem k_vec_resize_u32 (n : Usize) (v : U32) (h : n.val ≤ Usize.max) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) n v =
      ok (alloc.vec.Vec.from (List.replicate n.val v) (by simpa using h)) :=
  k_vec_resize core.clone.CloneU32 n v rfl (by simpa using h)

private theorem k_vec_resize_i64 (n : Usize) (v : I64) (h : n.val ≤ Usize.max) :
    alloc.vec.Vec.resize core.clone.CloneI64 (alloc.vec.Vec.new I64) n v =
      ok (alloc.vec.Vec.from (List.replicate n.val v) (by simpa using h)) :=
  k_vec_resize core.clone.CloneI64 n v rfl (by simpa using h)

private theorem k_vec_resize_bool (n : Usize) (v : Bool) (h : n.val ≤ Usize.max) :
    alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) n v =
      ok (alloc.vec.Vec.from (List.replicate n.val v) (by simpa using h)) :=
  k_vec_resize core.clone.CloneBool n v rfl (by simpa using h)

private theorem k_hcast_usize_i64 (u : Usize) (i : I64) (h : (u.val : Int) = i.val) (_hlt : u.val < 2 ^ 63) :
    UScalar.hcast .I64 u = i := by
  apply IScalar.eq_of_val_eq
  scalar_tac

private theorem k_vec_len5 {α : Type} (a0 a1 a2 a3 a4 : α)
    (h : [a0, a1, a2, a3, a4].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a0, a1, a2, a3, a4] h) = 5#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem k_vec_len7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α)
    (h : [a0, a1, a2, a3, a4, a5, a6].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6] h) = 7#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem k_vec_len8' {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α)
    (h : [a0, a1, a2, a3, a4, a5, a6, a7].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6, a7] h) = 8#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem k_vec_idx4' {α : Type} (a0 a1 a2 a3 a4 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: l) h) 4#usize = ok a4 :=
  k_vec_idx _ h 4#usize 4 rfl (by simp)

private theorem k_vec_idx5' {α : Type} (a0 a1 a2 a3 a4 a5 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l) h) 5#usize = ok a5 :=
  k_vec_idx _ h 5#usize 5 rfl (by simp)

private theorem k_vec_idx6' {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l) h) 6#usize = ok a6 :=
  k_vec_idx _ h 6#usize 6 rfl (by simp)

private theorem k_vec_idx7' {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l) h) 7#usize = ok a7 :=
  k_vec_idx _ h 7#usize 7 rfl (by simp)

private theorem k_vec_idx_mut3 {α : Type} (a0 a1 a2 a3 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: l) h) 3#usize =
      ok (a3, fun x => alloc.vec.Vec.from (a0 :: a1 :: a2 :: x :: l) (by simpa using h)) := by
  have h1 := k_vec_idx_mut (a0 :: a1 :: a2 :: a3 :: l) h 3#usize 3 rfl (by simp)
  simpa [List.set] using h1

private theorem k_vec_idx_mut4' {α : Type} (a0 a1 a2 a3 a4 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: l) h) 4#usize =
      ok (a4, fun x => alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: x :: l) (by simpa using h)) := by
  have h1 := k_vec_idx_mut (a0 :: a1 :: a2 :: a3 :: a4 :: l) h 4#usize 4 rfl (by simp)
  simpa [List.set] using h1

private theorem k_vec_idx_mut5' {α : Type} (a0 a1 a2 a3 a4 a5 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l) h) 5#usize =
      ok (a5, fun x => alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: x :: l) (by simpa using h)) := by
  have h1 := k_vec_idx_mut (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l) h 5#usize 5 rfl (by simp)
  simpa [List.set] using h1

private theorem k_vec_idx_mut6' {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l) h) 6#usize =
      ok (a6, fun x => alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: x :: l) (by simpa using h)) := by
  have h1 := k_vec_idx_mut (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l) h 6#usize 6 rfl (by simp)
  simpa [List.set] using h1

private theorem k_vec_idx_mut7' {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l) h) 7#usize =
      ok (a7, fun x => alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: x :: l) (by simpa using h)) := by
  have h1 := k_vec_idx_mut (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l) h 7#usize 7 rfl (by simp)
  simpa [List.set] using h1

private theorem k_slice_idx4' {α : Type} (a0 a1 a2 a3 a4 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: l) h) 4#usize = ok a4 :=
  k_slice_idx _ h 4#usize 4 rfl (by simp)

private theorem k_slice_idx5' {α : Type} (a0 a1 a2 a3 a4 a5 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l) h) 5#usize = ok a5 :=
  k_slice_idx _ h 5#usize 5 rfl (by simp)

private theorem k_slice_idx6' {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l) h) 6#usize = ok a6 :=
  k_slice_idx _ h 6#usize 6 rfl (by simp)

private theorem k_slice_idx7' {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l) h) 7#usize = ok a7 :=
  k_slice_idx _ h 7#usize 7 rfl (by simp)

private theorem k_slice_len8' {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α)
    (h : [a0, a1, a2, a3, a4, a5, a6, a7].length ≤ Usize.max) :
    Slice.len (Slice.from [a0, a1, a2, a3, a4, a5, a6, a7] h) = 8#usize := by
  apply UScalar.eq_of_val_eq; rfl

/-! ### 1. `check_header` & `build_segments` -/

private theorem intBranchUnbox_check_header :
    ssa.verify.check_header intBranchUnboxFn = ok 0#u8 := by
  unfold ssa.verify.check_header ssa.verify.check_header_loop ssa.verify.check_entry_types
    ssa.verify.check_entry_types_loop
  simp only [intBranchUnboxFn, k_vec_is_empty_cons, bind_ok, Bool.false_eq_true, ↓reduceIte,
    ssa.verify.VERIFY_OK]
  rw [loop.eq_1]; simp only [ssa.verify.check_header_loop.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, intBranchUnboxBlk0,
    lift, k_cast_u32_usize 0#u32 0#usize rfl, show ((0#usize : Usize) != 0#usize) = false by decide,
    Bool.false_eq_true, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    intBranchUnboxBlk1, k_cast_u32_usize 1#u32 1#usize rfl,
    show ((1#usize : Usize) != 1#usize) = false by decide, Bool.false_eq_true,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    intBranchUnboxBlk2, k_cast_u32_usize 2#u32 2#usize rfl,
    show ((2#usize : Usize) != 2#usize) = false by decide, Bool.false_eq_true,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, k_vec_len0, k_vec_deref,
    k_cast_u16_usize 0#u16 0#usize rfl, show ((0#usize : Usize) != 0#usize) = false by decide]
  rw [loop.eq_1]; simp only [ssa.verify.check_entry_types_loop.body, k_slice_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]

def intBranchUnboxSegGraph : ssa.verify.SegGraph := {
  base := alloc.vec.Vec.from [0#u32, 1#u32, 3#u32] (by scalar_tac)
  ibase := alloc.vec.Vec.from [0#u32, 3#u32, 7#u32, 7#u32] (by scalar_tac)
  seg := alloc.vec.Vec.from [0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 1#u32, 1#u32] (by scalar_tac)
  sstart := alloc.vec.Vec.from [0#u32, 2#u32, 4#u32, 4#u32, 4#u32] (by scalar_tac)
  slist := alloc.vec.Vec.from [1#u32, 3#u32, 3#u32, 2#u32] (by scalar_tac)
  pstart := alloc.vec.Vec.from [0#u32, 0#u32, 1#u32, 2#u32, 4#u32] (by scalar_tac)
  plist := alloc.vec.Vec.from [0#u32, 1#u32, 0#u32, 1#u32] (by scalar_tac)
}

theorem intBranchUnbox_build_segments :
    ssa.verify.build_segments intBranchUnboxFn = ok intBranchUnboxSegGraph := by
  unfold ssa.verify.build_segments ssa.verify.build_segments_loop0 ssa.verify.build_segments_loop1
    ssa.verify.build_segments_loop2 ssa.verify.build_segments_loop3
    ssa.verify.build_segments_loop4 ssa.verify.build_segments_loop5
  simp only [intBranchUnboxFn, k_vec_len3, k_vec_cap, k_vec_new,
    k_usize_add 3#usize 1#usize 4#usize rfl, bind_ok]
  -- loop0: total instrs = 3 + 4 + 0 = 7
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop0.body,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, intBranchUnboxBlk0,
    k_vec_len3, k_usize_add 0#usize 3#usize 3#usize rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    intBranchUnboxBlk1, k_vec_len4, k_usize_add 3#usize 4#usize 7#usize rfl,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    intBranchUnboxBlk2, k_vec_len0, k_usize_add 7#usize 0#usize 7#usize rfl,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  -- loop1: blk0 (seg 0, 3 instrs), blk1 (seg 1..2, 4 instrs), blk2 (seg 3, 0 instrs)
  -- blk 0
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop1.body,
    show (0#usize < 3#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_vec_len0, lift, bind_ok, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, ssa.verify.build_segments_loop1_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop1_loop0.body, k_vec_idx0, bind_ok,
    k_vec_len3, show (0#usize < 3#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, bind_ok, ssa.verify.edge_count, ssa.verify.instr_edge,
    k_u32_add 0#u32 0#u32 0#u32 rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_vec_idx1, bind_ok,
    k_u32_add 0#u32 0#u32 0#u32 rfl, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_vec_idx2, bind_ok,
    k_u32_add 0#u32 0#u32 0#u32 rfl, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_u32_add 0#u32 1#u32 1#u32 rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  -- blk 1
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_vec_len3, bind_ok, k_cast_usize_u32 3#usize 3#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append]
  rw [loop.eq_1]; simp only [k_vec_idx1, bind_ok, k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_vec_idx0, bind_ok,
    k_u32_add 0#u32 0#u32 0#u32 rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_vec_idx1, bind_ok,
    k_u32_add 0#u32 1#u32 1#u32 rfl, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_vec_idx2, bind_ok,
    k_u32_add 1#u32 0#u32 1#u32 rfl, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_vec_idx3, bind_ok,
    k_u32_add 1#u32 0#u32 1#u32 rfl, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_u32_add 1#u32 1#u32 2#u32 rfl, k_u32_add 1#u32 2#u32 3#u32 rfl,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 2
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_vec_len7, bind_ok, k_cast_usize_u32 7#usize 7#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append]
  rw [loop.eq_1]; simp only [k_vec_idx2, bind_ok, k_vec_len0, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, k_prod_cases, k_u32_add 0#u32 1#u32 1#u32 rfl, k_u32_add 3#u32 1#u32 4#u32 rfl,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_vec_len7, k_cast_usize_u32 7#usize 7#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok, k_cast_u32_usize 4#u32 4#usize rfl,
    k_usize_add 4#usize 1#usize 5#usize rfl, k_vec_new]
  -- loop2: build sstart and slist
  -- blk 0: 3 non-failing instrs, Branch 2 1 [0] 2 [] -> slist = [1, 3]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop2.body,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, k_vec_len0, lift,
    k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, ssa.verify.build_segments_loop2_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop2_loop0.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, ssa.verify.instr_edge,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    ssa.verify.term_succs, k_vec_new, k_vec_push0, k_vec_push1, ssa.verify.build_segments_loop2_loop1]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop2_loop1.body, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 3#usize) by decide, k_vec_idx1,
    k_vec_push0, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_prod_cases, lift, k_cast_u32_usize 2#u32 2#usize rfl, show (2#usize < 3#usize) by decide,
    k_vec_idx2, k_vec_push1, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- blk 1: instr 1 UnboxI64 fails to blk2 -> slist += [3, 2], sstart += [2, 4]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_vec_len2, k_cast_usize_u32 2#usize 2#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append]
  rw [loop.eq_1]; simp only [k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_u32_add 1#u32 0#u32 1#u32 rfl, k_cast_u32_usize 2#u32 2#usize rfl,
    show (2#usize < 3#usize) by decide, k_vec_idx2, k_vec_push2, k_u32_add 1#u32 1#u32 2#u32 rfl,
    k_vec_push3, k_vec_len4, k_cast_usize_u32 4#usize 4#u32 rfl,
    k_u32_add 0#u32 1#u32 1#u32 rfl, k_usize_add 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_usize_add 3#usize 1#usize 4#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_vec_new]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 2: 0 instrs, Return [2]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_vec_len4, k_cast_usize_u32 4#usize 4#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, k_vec_new]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_vec_len4, k_cast_usize_u32 4#usize 4#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append]
  -- loop3: count preds for slist = [1, 3, 3, 2] -> pstart = [0, 0, 1, 1, 2]
  rw [k_vec_resize_u32 5#usize 0#u32 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop3.body, k_vec_len4,
    show (0#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_usize_add 1#usize 1#usize 2#usize rfl,
    k_vec_idx_mut2, k_prod_cases, k_u32_add 0#u32 1#u32 1#u32 rfl,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 3#u32 3#usize rfl, k_usize_add 3#usize 1#usize 4#usize rfl,
    k_vec_idx_mut4', k_prod_cases, k_u32_add 0#u32 1#u32 1#u32 rfl,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_cast_u32_usize 3#u32 3#usize rfl, k_usize_add 3#usize 1#usize 4#usize rfl,
    k_vec_idx_mut4', k_prod_cases, k_u32_add 1#u32 1#u32 2#u32 rfl,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, k_usize_add 2#usize 1#usize 3#usize rfl,
    k_vec_idx_mut3, k_prod_cases, k_u32_add 0#u32 1#u32 1#u32 rfl,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok]
  -- loop4: prefix sum -> pstart = [0, 0, 1, 2, 4]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop4.body, show (0#usize < 4#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_u32_add 0#u32 0#u32 0#u32 rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx_mut2, k_prod_cases,
    k_u32_add 1#u32 0#u32 1#u32 rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl, k_vec_idx_mut3, k_prod_cases,
    k_u32_add 1#u32 1#u32 2#u32 rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_usize_add 3#usize 1#usize 4#usize rfl, k_vec_idx_mut4', k_prod_cases,
    k_u32_add 2#u32 2#u32 4#u32 rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok]
  -- loop5: fill plist = [0, 1, 0, 1]
  rw [k_vec_resize_u32 4#usize 0#u32 (by scalar_tac), bind_ok, bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  -- node 0: slist[0..2) = [1, 3]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop5.body, show (0#usize < 4#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    ssa.verify.build_segments_loop5_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop5_loop0.body,
    k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1, lift,
    k_cast_u32_usize 2#u32 2#usize rfl, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_cast_u32_usize 1#u32 1#usize rfl, k_u32_add 0#u32 0#u32 0#u32 rfl,
    k_cast_u32_usize 0#u32 0#usize rfl, k_cast_usize_u32 0#usize 0#u32 rfl,
    k_vec_idx_mut0, k_vec_idx_mut1, k_prod_cases, k_u32_add 0#u32 1#u32 1#u32 rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_cast_u32_usize 3#u32 3#usize rfl, k_vec_idx3,
    k_u32_add 2#u32 0#u32 2#u32 rfl, k_cast_u32_usize 2#u32 2#usize rfl,
    k_cast_usize_u32 0#usize 0#u32 rfl, k_vec_idx_mut2, k_vec_idx_mut3, k_prod_cases,
    k_u32_add 0#u32 1#u32 1#u32 rfl, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- node 1: slist[2..4) = [3, 2]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2,
    k_cast_u32_usize 4#u32 4#usize rfl, show (2#usize < 4#usize) by decide, ↓reduceIte,
    k_cast_u32_usize 3#u32 3#usize rfl, k_vec_idx3, k_u32_add 2#u32 1#u32 3#u32 rfl,
    k_cast_usize_u32 1#usize 1#u32 rfl, k_vec_idx_mut3, k_prod_cases,
    k_u32_add 1#u32 1#u32 2#u32 rfl, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx2, k_u32_add 1#u32 0#u32 1#u32 rfl,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_usize_u32 1#usize 1#u32 rfl,
    k_vec_idx_mut1, k_vec_idx_mut2, k_prod_cases, k_u32_add 0#u32 1#u32 1#u32 rfl,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- node 2: slist[4..4) = []
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_cast_u32_usize 4#u32 4#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 2#usize 1#usize 3#usize rfl, bind_ok, k_vec_idx3,
    k_cast_u32_usize 4#u32 4#usize rfl, show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, k_prod_cases]
  -- node 3: slist[4..4) = []
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_cast_u32_usize 4#u32 4#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 3#usize 1#usize 4#usize rfl, bind_ok, k_vec_idx4',
    k_cast_u32_usize 4#u32 4#usize rfl, show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok]
  rfl

theorem intBranchUnbox_build_segments_edges :
    ∀ graph, ssa.verify.build_segments intBranchUnboxFn = ok graph → graph.slist.val.length < 2 ^ 32 := by
  intro graph hg
  rw [intBranchUnbox_build_segments, Result.ok.injEq] at hg
  subst hg
  decide

/-! ### 2. `collect_defs`, `dominators`, `dom_intervals` -/

private def intBranchUnboxVDefs : ssa.verify.Defs := {
  node := alloc.vec.Vec.from [0#u32, 0#u32, 0#u32, 1#u32, 1#u32, 2#u32, 2#u32, 2#u32] (by scalar_tac)
  pos := alloc.vec.Vec.from [0#i64, 1#i64, 2#i64, (-1)#i64, 0#i64, (-1)#i64, 2#i64, 3#i64] (by scalar_tac)
}

private theorem intBranchUnbox_collect_defs :
    ssa.verify.collect_defs intBranchUnboxFn intBranchUnboxSegGraph = ok (some intBranchUnboxVDefs) := by
  unfold ssa.verify.collect_defs ssa.verify.collect_defs_loop
  simp only [intBranchUnboxFn, intBranchUnboxSegGraph, k_vec_len8']
  rw [k_vec_resize_u32 8#usize ssa.verify.NONE (by scalar_tac), bind_ok]
  rw [k_vec_resize_i64 8#usize 0#i64 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_none_eq]
  -- blk 0: params=[], instrs=[ConstSmall 0 5, ConstSmall 1 10, CmpLt 2 0 1]
  rw [loop.eq_1]; simp only [ssa.verify.collect_defs_loop.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, ssa.verify.def_block, ssa.verify.set_defs,
    ssa.verify.set_defs_loop, k_vec_idx0, bind_ok, intBranchUnboxBlk0, k_vec_deref]
  rw [loop.eq_1]; simp only [ssa.verify.set_defs_loop.body, k_slice_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    ssa.verify.def_block_loop]
  -- blk0 instr 0: v0 -> node 0, pos 0
  rw [loop.eq_1]; simp only [ssa.verify.def_block_loop.body, k_vec_idx0, bind_ok,
    k_vec_len3, show (0#usize < 3#usize) by decide, ↓reduceIte, ssa.verify.def_instr,
    ssa.verify.instr_defs, k_vec_new, k_vec_push0, ssa.verify.SegGraph.seg_of,
    k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 0#usize 0#usize rfl,
    ssa.verify.instr_edge, k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref, lift,
    k_hcast_usize_i64 0#usize 0#i64 rfl (by decide), ssa.verify.set_defs, ssa.verify.set_defs_loop]
  rw [loop.eq_1]; simp only [ssa.verify.set_defs_loop.body, k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, ssa.verify.set_def, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, k_vec_len8', show ¬ (0#usize ≥ 8#usize) by decide,
    k_vec_idx0, k_none_eq, show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide,
    Bool.false_eq_true, k_vec_idx_mut0, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- blk0 instr 1: v1 -> node 0, pos 1
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref,
    k_hcast_usize_i64 1#usize 1#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len8',
    show ¬ (1#usize ≥ 8#usize) by decide, k_vec_idx1,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_vec_idx_mut1, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk0 instr 2: v2 -> node 0, pos 2
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_usize_add 0#usize 2#usize 2#usize rfl, k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref,
    k_hcast_usize_i64 2#usize 2#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 2#u32 2#usize rfl, k_vec_len8',
    show ¬ (2#usize ≥ 8#usize) by decide, k_vec_idx2,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_vec_idx_mut2, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- blk 1: params=[3], instrs=[BoxI64 4 3, UnboxI64 5 4 2, ConstSmall 6 1, Add 7 4 6 none]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    intBranchUnboxBlk1, k_vec_deref]
  -- param v3 -> node 1, pos -1
  rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 3#u32 3#usize rfl, k_vec_len8',
    show ¬ (3#usize ≥ 8#usize) by decide, k_vec_idx3,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_vec_idx_mut3, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- blk1 instr 0: v4 -> node 1, pos 0
  rw [loop.eq_1]; simp only [k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_cast_u32_usize 3#u32 3#usize rfl,
    k_usize_add 3#usize 0#usize 3#usize rfl, k_vec_idx3, k_u32_add 1#u32 0#u32 1#u32 rfl,
    k_vec_deref, k_hcast_usize_i64 0#usize 0#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 4#u32 4#usize rfl, k_vec_len8',
    show ¬ (4#usize ≥ 8#usize) by decide, k_vec_idx4',
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_vec_idx_mut4', k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- blk1 instr 1: UnboxI64 5 4 2 (has edge!) -> node 2, pos 1
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 3#u32 3#usize rfl, k_usize_add 3#usize 1#usize 4#usize rfl, k_vec_idx4',
    k_u32_add 1#u32 0#u32 1#u32 rfl, k_u32_add 1#u32 1#u32 2#u32 rfl, k_vec_deref,
    k_hcast_usize_i64 1#usize 1#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 5#u32 5#usize rfl, k_vec_len8',
    show ¬ (5#usize ≥ 8#usize) by decide, k_vec_idx5',
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_vec_idx_mut5', k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk1 instr 2: v6 -> node 2, pos 2
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_cast_u32_usize 3#u32 3#usize rfl, k_usize_add 3#usize 2#usize 5#usize rfl, k_vec_idx5',
    k_u32_add 1#u32 1#u32 2#u32 rfl, k_vec_deref, k_hcast_usize_i64 2#usize 2#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 6#u32 6#usize rfl, k_vec_len8',
    show ¬ (6#usize ≥ 8#usize) by decide, k_vec_idx6',
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_vec_idx_mut6', k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  -- blk1 instr 3: v7 -> node 2, pos 3
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_cast_u32_usize 3#u32 3#usize rfl, k_usize_add 3#usize 3#usize 6#usize rfl, k_vec_idx6',
    k_u32_add 1#u32 1#u32 2#u32 rfl, k_vec_deref, k_hcast_usize_i64 3#usize 3#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 7#u32 7#usize rfl, k_vec_len8',
    show ¬ (7#usize ≥ 8#usize) by decide, k_vec_idx7',
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_vec_idx_mut7', k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 2: params=[], instrs=[]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    intBranchUnboxBlk2, k_vec_deref]
  rw [loop.eq_1]; simp only [k_slice_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rfl

private theorem intBranchUnbox_dominators :
    ssa.verify.dominators intBranchUnboxSegGraph =
      ok (alloc.vec.Vec.from [0#u32, 0#u32, 1#u32, 0#u32] (by scalar_tac),
          alloc.vec.Vec.from [0#u32, 1#u32, 2#u32, 3#u32] (by scalar_tac)) := by
  have hinter10 : ∀ id3, ssa.verify.intersect
      (Slice.from [0#u32, 0#u32, 1#u32, id3] (by scalar_tac))
      (Slice.from [0#u32, 1#u32, 2#u32, 3#u32] (by scalar_tac)) 1#u32 0#u32 = ok 0#u32 := by
    intro id3
    unfold ssa.verify.intersect ssa.verify.intersect_loop0
    rw [loop.eq_1]; simp only [ssa.verify.intersect_loop0.body,
      show ((1#u32 : U32) != 0#u32) = true by decide, ↓reduceIte, ssa.verify.intersect_loop0_loop0,
      ssa.verify.intersect_loop0_loop1]
    rw [loop.eq_1]; simp only [ssa.verify.intersect_loop0_loop0.body, lift,
      k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl,
      k_slice_idx0, k_slice_idx1, bind_ok, show (1#u32 > 0#u32) by decide, ↓reduceIte]
    rw [loop.eq_1]; simp only [k_cast_u32_usize 0#u32 0#usize rfl,
      k_slice_idx0, bind_ok, show ¬ (0#u32 > 0#u32) by decide, ↓reduceIte]
    rw [loop.eq_1]; simp only [ssa.verify.intersect_loop0_loop1.body, lift,
      k_cast_u32_usize 0#u32 0#usize rfl, k_slice_idx0, bind_ok, show ¬ (0#u32 > 0#u32) by decide, ↓reduceIte]
    rw [loop.eq_1]; simp only [show ((0#u32 : U32) != 0#u32) = false by decide,
      Bool.false_eq_true, ↓reduceIte, bind_ok]
  unfold ssa.verify.dominators ssa.verify.SegGraph.nodes ssa.verify.dominators_loop0
    ssa.verify.dominators_loop1 ssa.verify.dominators_loop2
  simp only [intBranchUnboxSegGraph, k_vec_len5, k_usize_sub 5#usize 1#usize 4#usize rfl, bind_ok]
  rw [k_vec_resize_u32 4#usize ssa.verify.NONE (by scalar_tac), bind_ok]
  rw [k_vec_resize_bool 4#usize false (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_vec_cap, k_vec_new, k_vec_idx0, bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_vec_idx_mut0, bind_ok, k_prod_cases, k_none_eq]
  -- loop0 DFS: 0 -> [1, 3], 1 -> [3, 2], 3 -> [], 2 -> [] => post = [3, 2, 1, 0]
  -- iter 1: sp=1, (0, 0) < 2 -> succ=1, push (1, 2), top=(0, 1), sp=2
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop0.body, show (1#usize > 0#usize) by decide,
    ↓reduceIte, k_usize_sub 1#usize 1#usize 0#usize rfl, bind_ok, k_vec_idx0, k_prod_cases, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx1,
    show (0#u32 < 2#u32) by decide, k_u32_add 0#u32 1#u32 1#u32 rfl, k_vec_idx_mut0,
    k_cast_u32_usize 1#u32 1#usize rfl, Bool.false_eq_true, k_vec_idx_mut1, k_vec_len1,
    show ¬ (1#usize < 1#usize) by decide, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok, k_prod_cases]
  -- iter 2: sp=2, (1, 2) < 4 -> succ=3, push (3, 4), top=(1, 3), sp=3
  rw [loop.eq_1]; simp only [show (2#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1, k_prod_cases,
    k_cast_u32_usize 1#u32 1#usize rfl, k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx2,
    show (2#u32 < 4#u32) by decide, k_u32_add 2#u32 1#u32 3#u32 rfl, k_vec_idx_mut1,
    k_cast_u32_usize 2#u32 2#usize rfl, k_cast_u32_usize 3#u32 3#usize rfl, k_vec_idx3,
    Bool.false_eq_true, k_vec_idx_mut3, k_vec_len2, show ¬ (2#usize < 2#usize) by decide,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok, k_prod_cases]
  -- iter 3: sp=3, (3, 4) < 4 false -> pop 3, post=[3], sp=2
  rw [loop.eq_1]; simp only [show (3#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 3#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2, k_prod_cases,
    k_cast_u32_usize 3#u32 3#usize rfl, k_usize_add 3#usize 1#usize 4#usize rfl, k_vec_idx4',
    show ¬ (4#u32 < 4#u32) by decide]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, bind_ok]
  -- iter 4: sp=2, (1, 3) < 4 -> succ=2, stack[2] := (2, 4) (since 2 < 3!), top=(1, 4), sp=3
  rw [loop.eq_1]; simp only [show (2#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1, k_prod_cases,
    k_cast_u32_usize 1#u32 1#usize rfl, k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx2,
    show (3#u32 < 4#u32) by decide, k_u32_add 3#u32 1#u32 4#u32 rfl, k_vec_idx_mut1,
    k_cast_u32_usize 3#u32 3#usize rfl, k_vec_idx3, k_cast_u32_usize 2#u32 2#usize rfl,
    Bool.false_eq_true, k_vec_idx_mut2, k_vec_len3, show (2#usize < 3#usize) by decide,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  -- iter 5: sp=3, (2, 4) < 4 false -> pop 2, post=[3, 2]
  rw [loop.eq_1]; simp only [show (3#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 3#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2, k_prod_cases,
    k_cast_u32_usize 2#u32 2#usize rfl, k_usize_add 2#usize 1#usize 3#usize rfl, k_vec_idx3,
    show ¬ (4#u32 < 4#u32) by decide]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok]
  -- iter 6: sp=2, (1, 4) < 4 false -> pop 1, post=[3, 2, 1]
  rw [loop.eq_1]; simp only [show (2#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1, k_prod_cases,
    k_cast_u32_usize 1#u32 1#usize rfl, k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx2,
    show ¬ (4#u32 < 4#u32) by decide]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok]
  -- iter 7: sp=1, (0, 1) < 2 -> succ=3 (already visited!), top=(0, 2)
  rw [loop.eq_1]; simp only [show (1#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 1#usize 1#usize 0#usize rfl, bind_ok, k_vec_idx0, k_prod_cases,
    k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx1,
    show (1#u32 < 2#u32) by decide, k_u32_add 1#u32 1#u32 2#u32 rfl, k_vec_idx_mut0,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 3#u32 3#usize rfl, k_vec_idx3]
  -- iter 8: sp=1, (0, 2) < 2 false -> pop 0, post=[3, 2, 1, 0]
  rw [loop.eq_1]; simp only [show (1#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 1#usize 1#usize 0#usize rfl, bind_ok, k_vec_idx0, k_prod_cases,
    k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx1,
    show ¬ (2#u32 < 2#u32) by decide]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok]
  -- iter 9: sp=0 -> done
  rw [loop.eq_1]; simp only [show ¬ (0#usize > 0#usize) by decide, ↓reduceIte, bind_ok, k_vec_len4]
  -- loop1: reverse post=[3, 2, 1, 0] -> rpo=[0, 1, 2, 3], rpo_index=[0, 1, 2, 3]
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop1.body, show (4#usize > 0#usize) by decide,
    ↓reduceIte, k_usize_sub 4#usize 1#usize 3#usize rfl, bind_ok, k_vec_len0, k_vec_idx3, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut0, k_prod_cases, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]; simp only [List.nil_append, bind_ok]
  rw [loop.eq_1]; simp only [show (3#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 3#usize 1#usize 2#usize rfl, bind_ok, k_vec_len1, k_vec_idx2,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx_mut1, k_prod_cases, k_cast_usize_u32 1#usize 1#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]; simp only [List.cons_append, List.nil_append, bind_ok]
  rw [loop.eq_1]; simp only [show (2#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok, k_vec_len2, k_vec_idx1,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx_mut2, k_prod_cases, k_cast_usize_u32 2#usize 2#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]; simp only [List.cons_append, List.nil_append, bind_ok]
  rw [loop.eq_1]; simp only [show (1#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 1#usize 1#usize 0#usize rfl, bind_ok, k_vec_len3, k_vec_idx0,
    k_cast_u32_usize 3#u32 3#usize rfl, k_vec_idx_mut3, k_prod_cases, k_cast_usize_u32 3#usize 3#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]; simp only [List.cons_append, List.nil_append, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (0#usize > 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2: fixpoint idom = [0, 0, 1, 0]
  -- pass 1
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop2.body, ↓reduceIte,
    ssa.verify.dominators_loop2_loop0]
  -- i = 1 (node 1, plist[0..1) = [0]) -> idom[1] = 0
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop2_loop0.body, k_vec_len4,
    show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl,
    ssa.verify.dominators_loop2_loop0_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop2_loop0_loop0.body,
    k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx2, bind_ok, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_cast_u32_usize 0#u32 0#usize rfl, k_none_eq,
    show ((0#u32 : U32) != 4294967295#u32) = true by decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx2, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx1, show ((0#u32 : U32) != 4294967295#u32) = true by decide,
    show ((4294967295#u32 : U32) != 0#u32) = true by decide,
    k_vec_idx_mut1, k_prod_cases]
  -- i = 2 (node 2, plist[1..2) = [1]) -> idom[2] = 1
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 2#usize 1#usize 3#usize rfl, k_vec_idx3, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, k_cast_u32_usize 1#u32 1#usize rfl,
    show ((0#u32 : U32) != 4294967295#u32) = true by decide,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 2#usize 1#usize 3#usize rfl, k_vec_idx3, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, show ¬ (2#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx2, show ((1#u32 : U32) != 4294967295#u32) = true by decide,
    show ((4294967295#u32 : U32) != 1#u32) = true by decide,
    k_vec_idx_mut2, k_prod_cases]
  -- i = 3 (node 3, plist[2..4) = [0, 1]) -> idom[3] = intersect(1, 0) = 0
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_cast_u32_usize 3#u32 3#usize rfl, k_cast_u32_usize 2#u32 2#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 3#usize 1#usize 4#usize rfl, k_vec_idx4', bind_ok,
    k_cast_u32_usize 4#u32 4#usize rfl, show (2#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx2, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
    show ((0#u32 : U32) != 4294967295#u32) = true by decide, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 3#usize 1#usize 4#usize rfl, k_vec_idx4', bind_ok,
    k_cast_u32_usize 4#u32 4#usize rfl, show (3#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx3, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1,
    show ((0#u32 : U32) != 4294967295#u32) = true by decide,
    show ¬ (0#u32 = 4294967295#u32) by decide, k_vec_deref, hinter10 4294967295#u32,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 3#usize 1#usize 4#usize rfl, k_vec_idx4', bind_ok,
    k_cast_u32_usize 4#u32 4#usize rfl, show ¬ (4#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx3, show ((0#u32 : U32) != 4294967295#u32) = true by decide,
    show ((4294967295#u32 : U32) != 0#u32) = true by decide,
    k_vec_idx_mut3, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- pass 2: changed = false!
  rw [loop.eq_1]; simp only [↓reduceIte]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx2, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_cast_u32_usize 0#u32 0#usize rfl,
    show ((0#u32 : U32) != 4294967295#u32) = true by decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx2, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx1, show ((0#u32 : U32) != 4294967295#u32) = true by decide,
    show ((0#u32 : U32) != 0#u32) = false by decide, Bool.false_eq_true, k_prod_cases]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 2#usize 1#usize 3#usize rfl, k_vec_idx3, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, k_cast_u32_usize 1#u32 1#usize rfl,
    show ((0#u32 : U32) != 4294967295#u32) = true by decide,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 2#usize 1#usize 3#usize rfl, k_vec_idx3, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, show ¬ (2#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx2, show ((1#u32 : U32) != 4294967295#u32) = true by decide,
    show ((1#u32 : U32) != 1#u32) = false by decide, Bool.false_eq_true, k_prod_cases]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_cast_u32_usize 3#u32 3#usize rfl, k_cast_u32_usize 2#u32 2#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 3#usize 1#usize 4#usize rfl, k_vec_idx4', bind_ok,
    k_cast_u32_usize 4#u32 4#usize rfl, show (2#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx2, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
    show ((0#u32 : U32) != 4294967295#u32) = true by decide, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 3#usize 1#usize 4#usize rfl, k_vec_idx4', bind_ok,
    k_cast_u32_usize 4#u32 4#usize rfl, show (3#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx3, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1,
    show ((0#u32 : U32) != 4294967295#u32) = true by decide,
    show ¬ (0#u32 = 4294967295#u32) by decide, k_vec_deref, hinter10 0#u32,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 3#usize 1#usize 4#usize rfl, k_vec_idx4', bind_ok,
    k_cast_u32_usize 4#u32 4#usize rfl, show ¬ (4#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx3, show ((0#u32 : U32) != 4294967295#u32) = true by decide,
    show ((0#u32 : U32) != 0#u32) = false by decide, Bool.false_eq_true, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]

private theorem intBranchUnbox_dom_intervals :
    ssa.verify.dom_intervals (Slice.from [0#u32, 0#u32, 1#u32, 0#u32] (by scalar_tac)) =
      ok (alloc.vec.Vec.from [0#u32, 1#u32, 2#u32, 5#u32] (by scalar_tac),
          alloc.vec.Vec.from [7#u32, 4#u32, 3#u32, 6#u32] (by scalar_tac)) := by
  unfold ssa.verify.dom_intervals ssa.verify.dom_intervals_loop0 ssa.verify.dom_intervals_loop1
  simp only [k_slice_len4]
  rw [k_vec_resize_u32 4#usize ssa.verify.NONE (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_none_eq]
  -- loop0: u = 3, 2, 1 -> first_child = [1, 2, NONE, NONE], next_sib = [NONE, 3, NONE, NONE]
  rw [loop.eq_1]; simp only [ssa.verify.dom_intervals_loop0.body, show (4#usize > 1#usize) by decide,
    ↓reduceIte, k_usize_sub 4#usize 1#usize 3#usize rfl, bind_ok, k_slice_idx3, k_none_eq,
    show ((0#u32 : U32) != 4294967295#u32) = true by decide, lift,
    k_cast_u32_usize 0#u32 0#usize rfl,
    show ((0#usize : Usize) != 3#usize) = true by decide,
    k_vec_idx0, k_vec_idx_mut3, k_prod_cases,
    k_cast_usize_u32 3#usize 3#u32 rfl, k_vec_idx_mut0]
  rw [loop.eq_1]; simp only [show (3#usize > 1#usize) by decide, ↓reduceIte,
    k_usize_sub 3#usize 1#usize 2#usize rfl, bind_ok, k_slice_idx2,
    show ((1#u32 : U32) != 4294967295#u32) = true by decide,
    k_cast_u32_usize 1#u32 1#usize rfl,
    show ((1#usize : Usize) != 2#usize) = true by decide,
    k_vec_idx1, k_vec_idx_mut2, k_prod_cases,
    k_cast_usize_u32 2#usize 2#u32 rfl, k_vec_idx_mut1]
  rw [loop.eq_1]; simp only [show (2#usize > 1#usize) by decide, ↓reduceIte,
    k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok, k_slice_idx1,
    show ((0#u32 : U32) != 4294967295#u32) = true by decide,
    k_cast_u32_usize 0#u32 0#usize rfl,
    show ((0#usize : Usize) != 1#usize) = true by decide,
    k_vec_idx0, k_vec_idx_mut1, k_prod_cases,
    k_cast_usize_u32 1#usize 1#u32 rfl, k_vec_idx_mut0]
  rw [loop.eq_1]; simp only [show ¬ (1#usize > 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_vec_new, k_vec_idx0]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_u32_add 0#u32 1#u32 1#u32 rfl, k_vec_idx_mut0, k_prod_cases, bind_ok]
  -- loop1 DFS: stack starts [(0, 1)], pre=[0,_,_,_], clock=1
  -- iter 1: (0, 1) -> next_sib[1]=3, top=(0, 3), pre[1]=1, clock=2, push (1, 2), sp=2
  rw [loop.eq_1]; simp only [ssa.verify.dom_intervals_loop1.body, show (1#usize > 0#usize) by decide,
    ↓reduceIte, k_usize_sub 1#usize 1#usize 0#usize rfl, bind_ok, k_vec_idx0, k_prod_cases, k_none_eq,
    show ((1#u32 : U32) != 4294967295#u32) = true by decide, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1, k_vec_idx_mut0, k_vec_idx_mut1,
    k_u32_add 1#u32 1#u32 2#u32 rfl, k_vec_len1, show ¬ (1#usize < 1#usize) by decide,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok, k_prod_cases]
  -- iter 2: (1, 2) -> next_sib[2]=NONE, top=(1, NONE), pre[2]=2, clock=3, push (2, NONE), sp=3
  rw [loop.eq_1]; simp only [show (2#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1, k_prod_cases,
    show ((2#u32 : U32) != 4294967295#u32) = true by decide,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx2, k_vec_idx_mut1, k_vec_idx_mut2,
    k_u32_add 2#u32 1#u32 3#u32 rfl, k_vec_len2, show ¬ (2#usize < 2#usize) by decide,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok, k_prod_cases]
  -- iter 3: (2, NONE) -> post[2]=3, clock=4, pop
  rw [loop.eq_1]; simp only [show (3#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 3#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2, k_prod_cases,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx_mut2, k_u32_add 3#u32 1#u32 4#u32 rfl]
  -- iter 4: (1, NONE) -> post[1]=4, clock=5, pop
  rw [loop.eq_1]; simp only [show (2#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1, k_prod_cases,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx_mut1, k_u32_add 4#u32 1#u32 5#u32 rfl]
  -- iter 5: (0, 3) -> next_sib[3]=NONE, top=(0, NONE), pre[3]=5, clock=6, stack[1]:=(3, NONE) (1 < 3!), sp=2
  rw [loop.eq_1]; simp only [show (1#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 1#usize 1#usize 0#usize rfl, bind_ok, k_vec_idx0, k_prod_cases,
    show ((3#u32 : U32) != 4294967295#u32) = true by decide,
    k_cast_u32_usize 3#u32 3#usize rfl, k_vec_idx3, k_vec_idx_mut0, k_vec_idx_mut1, k_vec_idx_mut3,
    k_u32_add 5#u32 1#u32 6#u32 rfl, k_vec_len3, show (1#usize < 3#usize) by decide,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- iter 6: (3, NONE) -> post[3]=6, clock=7, pop
  rw [loop.eq_1]; simp only [show (2#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1, k_prod_cases,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_cast_u32_usize 3#u32 3#usize rfl, k_vec_idx_mut3, k_u32_add 6#u32 1#u32 7#u32 rfl]
  -- iter 7: (0, NONE) -> post[0]=7, clock=8, pop
  rw [loop.eq_1]; simp only [show (1#usize > 0#usize) by decide, ↓reduceIte,
    k_usize_sub 1#usize 1#usize 0#usize rfl, bind_ok, k_vec_idx0, k_prod_cases,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut0, k_u32_add 7#u32 1#u32 8#u32 rfl]
  -- iter 8: sp=0 -> done
  rw [loop.eq_1]; simp only [show ¬ (0#usize > 0#usize) by decide, ↓reduceIte, bind_ok]

/-! ### 3. `check_all_uses`, `check_dom_certificate`, `check_reductions`, `verify_code` -/

private def intBranchUnboxDomInfo : ssa.verify.DomInfo := {
  def_node := intBranchUnboxVDefs.node
  def_pos := intBranchUnboxVDefs.pos
  pre := alloc.vec.Vec.from [0#u32, 1#u32, 2#u32, 5#u32] (by scalar_tac)
  post := alloc.vec.Vec.from [7#u32, 4#u32, 3#u32, 6#u32] (by scalar_tac)
}

private theorem k_slice_update3 {α : Type} (a0 a1 a2 a3 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: l).length ≤ Usize.max) (x : α) :
    Slice.update (Slice.from (a0 :: a1 :: a2 :: a3 :: l) h) 3#usize x =
      ok (Slice.from (a0 :: a1 :: a2 :: x :: l) (by simpa using h)) := by
  simpa [List.set] using k_slice_update (a0 :: a1 :: a2 :: a3 :: l) h 3#usize 3 rfl x (by simp)

private theorem k_slice_update4 {α : Type} (a0 a1 a2 a3 a4 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: l).length ≤ Usize.max) (x : α) :
    Slice.update (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: l) h) 4#usize x =
      ok (Slice.from (a0 :: a1 :: a2 :: a3 :: x :: l) (by simpa using h)) := by
  simpa [List.set] using k_slice_update (a0 :: a1 :: a2 :: a3 :: a4 :: l) h 4#usize 4 rfl x (by simp)

private theorem k_slice_update5 {α : Type} (a0 a1 a2 a3 a4 a5 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l).length ≤ Usize.max) (x : α) :
    Slice.update (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l) h) 5#usize x =
      ok (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: x :: l) (by simpa using h)) := by
  simpa [List.set] using k_slice_update (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l) h 5#usize 5 rfl x (by simp)

private theorem k_slice_update6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l).length ≤ Usize.max) (x : α) :
    Slice.update (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l) h) 6#usize x =
      ok (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: x :: l) (by simpa using h)) := by
  simpa [List.set] using k_slice_update (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l) h 6#usize 6 rfl x (by simp)

private theorem k_slice_update7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l).length ≤ Usize.max) (x : α) :
    Slice.update (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l) h) 7#usize x =
      ok (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: x :: l) (by simpa using h)) := by
  simpa [List.set] using k_slice_update (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l) h 7#usize 7 rfl x (by simp)

private theorem k_extend_from_slice_valId (l1 l2 : List ssa.ValId) (h1 h2)
    (h : (l1 ++ l2).length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone
      (alloc.vec.Vec.from l1 h1) (alloc.vec.Vec.from l2 h2).deref =
      ok (alloc.vec.Vec.from (l1 ++ l2) h) := by
  unfold alloc.vec.Vec.extend_from_slice
  have h1' : (alloc.vec.Vec.from l1 h1).val = l1 := by simp [alloc.vec.Vec.from, alloc.vec.Vec.val]
  have h2' : (alloc.vec.Vec.from l2 h2).deref.val = l2 := by simp [alloc.vec.Vec.from, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hle : (alloc.vec.Vec.from l1 h1).length + (alloc.vec.Vec.from l2 h2).deref.length ≤ Usize.max := by
    change (alloc.vec.Vec.from l1 h1).val.length + (alloc.vec.Vec.from l2 h2).deref.val.length ≤ Usize.max
    rw [h1', h2']; simpa [List.length_append] using h
  simp only [hle, ↓reduceDIte, bind_tc_eq]
  have hclone : ∀ l : List ssa.ValId,
      List.clone ssa.ValId.Insts.CoreCloneClone.clone l = ok ⟨l, rfl⟩ := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.clone, List.mapM_with_length, ssa.ValId.Insts.CoreCloneClone.clone] at ih ⊢
      rw [ih]; simp only [bind_tc_eq, bind_ok]; rfl
  rw [hclone (alloc.vec.Vec.from l2 h2).deref.val, bind_ok]
  congr 1
  apply alloc.vec.Vec.ext
  simp [alloc.vec.Vec.from, alloc.vec.Vec.deref, alloc.vec.Vec.val]

set_option maxHeartbeats 800000 in
private theorem intBranchUnbox_check_all_uses :
    ssa.verify.check_all_uses intBranchUnboxFn intBranchUnboxSegGraph intBranchUnboxDomInfo = ok 0#u8 := by
  have k_slice_len8 : ∀ {α : Type} (a b c d e f g h' : α) (hl),
      Slice.len (Slice.from [a, b, c, d, e, f, g, h'] hl) = 8#usize := fun _ _ _ _ _ _ _ _ _ => rfl
  have hsameBool : ssa.verify.same_type .Bool .Bool = ok true := by
    unfold ssa.verify.same_type; simp
  have hsameI64 : ssa.verify.same_type .I64 .I64 = ok true := by
    unfold ssa.verify.same_type; simp
  have hsameTerm : ssa.verify.same_type .Term .Term = ok true := by
    unfold ssa.verify.same_type; simp
  unfold ssa.verify.check_all_uses ssa.verify.check_all_uses_loop
  simp only [ssa.verify.VERIFY_OK]
  -- blk 0: 3 instrs + Branch 2 1 [0] 2 []
  rw [loop.eq_1]; simp only [ssa.verify.check_all_uses_loop.body, intBranchUnboxFn, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, ssa.verify.check_block_uses,
    ssa.verify.check_block_uses_loop]
  -- blk0 instr 0: ConstSmall 0 5 (no uses)
  rw [loop.eq_1]; simp only [ssa.verify.check_block_uses_loop.body, k_vec_idx0, bind_ok,
    intBranchUnboxBlk0, k_vec_len3, show (0#usize < 3#usize) by decide, ↓reduceIte,
    ssa.verify.VERIFY_OK, ssa.verify.check_instr_uses, ssa.verify.instr_uses, k_vec_new,
    intBranchUnboxSegGraph, ssa.verify.SegGraph.seg_of, k_cast_u32_usize 0#u32 0#usize rfl,
    k_usize_add 0#usize 0#usize 0#usize rfl, k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref, lift,
    k_hcast_usize_i64 0#usize 0#i64 rfl (by decide), ssa.verify.check_uses, ssa.verify.check_uses_loop]
  rw [loop.eq_1]; simp only [ssa.verify.check_uses_loop.body, k_slice_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, ssa.verify.VERIFY_OK,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, ssa.verify.instr_edge,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- blk0 instr 1: ConstSmall 1 10 (no uses)
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref,
    k_hcast_usize_i64 1#usize 1#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk0 instr 2: CmpLt 2 0 1 (uses [0, 1])
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_vec_push0, k_vec_push1, k_usize_add 0#usize 2#usize 2#usize rfl,
    k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref, k_hcast_usize_i64 2#usize 2#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, ssa.verify.check_use, intBranchUnboxDomInfo, intBranchUnboxVDefs, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, k_vec_len8', show ¬ (0#usize ≥ 8#usize) by decide,
    k_vec_idx0, k_none_eq, show ¬ (0#u32 = 4294967295#u32) by decide,
    show ¬ (0#i64 ≥ 2#i64) by decide, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok,
    ssa.verify.VERIFY_OK, k_cast_u32_usize 1#u32 1#usize rfl, show ¬ (1#usize ≥ 8#usize) by decide,
    k_vec_idx1, show ¬ (0#u32 = 4294967295#u32) by decide, show ¬ (1#i64 ≥ 2#i64) by decide,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  -- blk0 term: Branch 2 1 [0] 2 [] (uses [2, 0])
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, k_vec_idx0,
    ssa.verify.term_uses, k_vec_push0]
  rw [k_extend_from_slice_valId _ _ _ _ (by simp; scalar_tac), bind_ok,
    k_extend_from_slice_valId _ _ _ _ (by simp; scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, List.append_nil,
    k_vec_deref, ssa.verify.term_node, k_vec_len3, show ¬ (3#usize = 0#usize) by decide,
    ↓reduceIte, bind_ok, lift, k_usize_sub 3#usize 1#usize 2#usize rfl, k_vec_idx0, k_vec_idx2,
    ssa.verify.instr_edge, ssa.verify.SegGraph.seg_of, k_cast_u32_usize 0#u32 0#usize rfl,
    k_usize_add 0#usize 2#usize 2#usize rfl, k_u32_add 0#u32 0#u32 0#u32 rfl,
    k_hcast_usize_i64 3#usize 3#i64 rfl (by decide), ssa.verify.check_uses, ssa.verify.check_uses_loop]
  rw [loop.eq_1]; simp only [k_slice_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 2#u32 2#usize rfl, show ¬ (2#usize ≥ 8#usize) by decide,
    k_vec_idx2, show ¬ (0#u32 = 4294967295#u32) by decide, show ¬ (2#i64 ≥ 3#i64) by decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok,
    ssa.verify.VERIFY_OK, k_cast_u32_usize 0#u32 0#usize rfl, show ¬ (0#usize ≥ 8#usize) by decide,
    k_vec_idx0, show ¬ (0#u32 = 4294967295#u32) by decide, show ¬ (0#i64 ≥ 3#i64) by decide,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, ssa.verify.check_term_edges,
    lift, k_cast_u32_usize 2#u32 2#usize rfl, k_vec_len8', show ¬ (2#usize ≥ 8#usize) by decide, k_vec_idx2,
    hsameBool, ssa.verify.check_edge_args, ssa.verify.check_args_types,
    ssa.verify.check_args_types_loop, intBranchUnboxBlk1, intBranchUnboxBlk2,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len3, show ¬ (1#usize ≥ 3#usize) by decide, k_vec_idx1,
    k_vec_deref, k_slice_len1, show ((1#usize : Usize) != 1#usize) = false by decide]
  rw [loop.eq_1]; simp only [ssa.verify.check_args_types_loop.body, k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 3#u32 3#usize rfl,
    k_slice_len8, show ¬ (0#usize ≥ 8#usize) by decide,
    show ¬ (3#usize ≥ 8#usize) by decide, k_slice_idx3, hsameI64,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [k_slice_len1, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    ssa.verify.VERIFY_OK, show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_len3, show ¬ (2#usize ≥ 3#usize) by decide, k_vec_idx2,
    k_vec_deref, k_slice_len0, show ((0#usize : Usize) != 0#usize) = false by decide]
  rw [loop.eq_1]; simp only [k_slice_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    ssa.verify.VERIFY_OK, show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- blk 1: 4 instrs + Return [7]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte]
  -- blk1 instr 0: BoxI64 4 3 (uses [3], node 1, pos 0; v3 at node 1 pos -1)
  rw [loop.eq_1]; simp only [k_vec_idx1, bind_ok, k_vec_len4, show (0#usize < 4#usize) by decide,
    ↓reduceIte, k_vec_idx0, k_vec_push0, k_cast_u32_usize 3#u32 3#usize rfl,
    k_usize_add 3#usize 0#usize 3#usize rfl, k_vec_idx3, k_u32_add 1#u32 0#u32 1#u32 rfl,
    k_vec_deref, k_hcast_usize_i64 0#usize 0#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 3#u32 3#usize rfl, show ¬ (3#usize ≥ 8#usize) by decide,
    k_vec_idx3, show ¬ (1#u32 = 4294967295#u32) by decide, show ¬ ((-1)#i64 ≥ 0#i64) by decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- blk1 instr 1: UnboxI64 5 4 2 (uses [4], node 1, pos 1; v4 at node 1 pos 0; fail=blk2)
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_vec_push0, k_cast_u32_usize 3#u32 3#usize rfl, k_usize_add 3#usize 1#usize 4#usize rfl,
    k_vec_idx4', k_u32_add 1#u32 0#u32 1#u32 rfl, k_vec_deref,
    k_hcast_usize_i64 1#usize 1#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 4#u32 4#usize rfl, show ¬ (4#usize ≥ 8#usize) by decide,
    k_vec_idx4', show ¬ (1#u32 = 4294967295#u32) by decide, show ¬ (0#i64 ≥ 1#i64) by decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_cast_u32_usize 2#u32 2#usize rfl, show ¬ (2#usize ≥ 3#usize) by decide, k_vec_idx2,
    show alloc.vec.Vec.is_empty (alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)) = ok true by rfl,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk1 instr 2: ConstSmall 6 1 (no uses)
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, k_vec_idx2,
    bind_ok, k_cast_u32_usize 3#u32 3#usize rfl, k_usize_add 3#usize 2#usize 5#usize rfl,
    k_vec_idx5', k_u32_add 1#u32 1#u32 2#u32 rfl, k_vec_deref,
    k_hcast_usize_i64 2#usize 2#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  -- blk1 instr 3: Add 7 4 6 none (uses [4, 6], node 2, pos 3; v4 at node 1 doms 2; v6 at node 2 pos 2)
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, k_vec_idx3,
    bind_ok, k_vec_push0, k_vec_push1, k_cast_u32_usize 3#u32 3#usize rfl,
    k_usize_add 3#usize 3#usize 6#usize rfl, k_vec_idx6', k_u32_add 1#u32 1#u32 2#u32 rfl,
    k_vec_deref, k_hcast_usize_i64 3#usize 3#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 4#u32 4#usize rfl, show ¬ (4#usize ≥ 8#usize) by decide,
    k_vec_idx4', show ¬ (1#u32 = 4294967295#u32) by decide, show ¬ (1#u32 = 2#u32) by decide,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx1, k_vec_idx2,
    show ¬ (2#u32 = 4294967295#u32) by decide, show ¬ (1#u32 ≥ 2#u32) by decide,
    show ¬ (3#u32 ≥ 4#u32) by decide, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok,
    ssa.verify.VERIFY_OK, k_cast_u32_usize 6#u32 6#usize rfl, show ¬ (6#usize ≥ 8#usize) by decide,
    k_vec_idx6', show ¬ (2#u32 = 4294967295#u32) by decide, show ¬ (2#i64 ≥ 3#i64) by decide,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  -- blk1 term: Return [7] (uses [7], node 2, pos 4)
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, k_vec_idx1,
    BeamcProofs.Opt.Extracted.Bsm.extend_from_slice_valId_new_eq, k_vec_deref,
    k_vec_len4, show ¬ (4#usize = 0#usize) by decide, k_usize_sub 4#usize 1#usize 3#usize rfl,
    k_vec_idx3, k_cast_u32_usize 3#u32 3#usize rfl, k_usize_add 3#usize 3#usize 6#usize rfl,
    k_vec_idx6', k_u32_add 1#u32 1#u32 2#u32 rfl, k_hcast_usize_i64 4#usize 4#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 7#u32 7#usize rfl, show ¬ (7#usize ≥ 8#usize) by decide,
    k_vec_idx7', show ¬ (2#u32 = 4294967295#u32) by decide, show ¬ (3#i64 ≥ 4#i64) by decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 2: 0 instrs + Unreachable (no uses)
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]; simp only [k_vec_idx2, bind_ok, k_vec_len0, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, k_prod_cases, show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_vec_deref, k_hcast_usize_i64 0#usize 0#i64 rfl (by decide)]
  rw [loop.eq_1]; simp only [k_slice_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]

private theorem intBranchUnbox_check_dom_certificate :
    ssa.verify.check_dom_certificate intBranchUnboxSegGraph
      (Slice.from [0#u32, 0#u32, 1#u32, 0#u32] (by scalar_tac))
      (Slice.from [0#u32, 1#u32, 2#u32, 5#u32] (by scalar_tac))
      (Slice.from [7#u32, 4#u32, 3#u32, 6#u32] (by scalar_tac)) = ok true := by
  unfold ssa.verify.check_dom_certificate ssa.verify.SegGraph.nodes ssa.verify.check_dom_tree
    ssa.verify.check_dom_tree_loop0 ssa.verify.check_dom_tree_loop1
    ssa.verify.check_dom_certificate_loop
  simp only [intBranchUnboxSegGraph, k_slice_len4, k_vec_len5,
    k_usize_sub 5#usize 1#usize 4#usize rfl, bind_ok,
    show ((4#usize : Usize) != 4#usize) = false by decide, Bool.false_eq_true, ↓reduceIte,
    show ¬ (4#usize = 0#usize) by decide, lift, k_none_eq,
    show ¬ (4#usize > UScalar.cast .Usize 4294967295#u32) by scalar_tac, k_slice_idx0,
    show ((0#u32 : U32) != 0#u32) = false by decide, k_usize_add 4#usize 4#usize 8#usize rfl]
  rw [k_vec_resize_u32 8#usize 4294967295#u32 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  -- loop0: record intervals for nodes 0, 1, 2, 3 -> events = [0, 1, 2, 2, 1, 3, 3, 0]
  -- node 0: pre=0, post=7
  rw [loop.eq_1]; simp only [ssa.verify.check_dom_tree_loop0.body, show (0#usize < 4#usize) by decide,
    ↓reduceIte, lift, bind_ok, k_vec_deref_mut, k_prod_cases, ssa.verify.record_dom_interval,
    k_slice_idx0, k_none_eq, show ¬ (0#u32 = 4294967295#u32) by decide,
    show ¬ (7#u32 = 4294967295#u32) by decide, show ¬ (0#u32 ≥ 7#u32) by decide,
    k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 7#u32 7#usize rfl,
    k_slice_len8', show ¬ (7#usize ≥ 8#usize) by decide,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_slice_idx7', k_cast_usize_u32 0#usize 0#u32 rfl,
    k_slice_update0, k_slice_update7,
    k_usize_add 0#usize 1#usize 1#usize rfl, Bool.true_and, Slice.from_val]
  -- node 1: pre=1, post=4
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_deref_mut, k_prod_cases, k_slice_idx1, show ¬ (1#u32 = 4294967295#u32) by decide,
    show ¬ (4#u32 = 4294967295#u32) by decide, show ¬ (1#u32 ≥ 4#u32) by decide,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 4#u32 4#usize rfl,
    k_slice_len8', show ¬ (4#usize ≥ 8#usize) by decide,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_slice_idx4', k_cast_usize_u32 1#usize 1#u32 rfl,
    k_slice_update1, k_slice_update4,
    k_usize_add 1#usize 1#usize 2#usize rfl, Bool.true_and, Slice.from_val]
  -- node 2: pre=2, post=3
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_deref_mut, k_prod_cases, k_slice_idx2, show ¬ (2#u32 = 4294967295#u32) by decide,
    show ¬ (3#u32 = 4294967295#u32) by decide, show ¬ (2#u32 ≥ 3#u32) by decide,
    k_cast_u32_usize 2#u32 2#usize rfl, k_cast_u32_usize 3#u32 3#usize rfl,
    k_slice_len8', show ¬ (3#usize ≥ 8#usize) by decide,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_slice_idx3, k_cast_usize_u32 2#usize 2#u32 rfl,
    k_slice_update2, k_slice_update3,
    k_usize_add 2#usize 1#usize 3#usize rfl, Bool.true_and, Slice.from_val]
  -- node 3: pre=5, post=6
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_deref_mut, k_prod_cases, k_slice_idx3, show ¬ (5#u32 = 4294967295#u32) by decide,
    show ¬ (6#u32 = 4294967295#u32) by decide, show ¬ (5#u32 ≥ 6#u32) by decide,
    k_cast_u32_usize 5#u32 5#usize rfl, k_cast_u32_usize 6#u32 6#usize rfl,
    k_slice_len8', show ¬ (6#usize ≥ 8#usize) by decide,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_slice_idx5', k_slice_idx6', k_cast_usize_u32 3#usize 3#u32 rfl,
    k_slice_update5, k_slice_update6,
    k_usize_add 3#usize 1#usize 4#usize rfl, Bool.true_and, Slice.from_val]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop1: replay events [0, 1, 2, 2, 1, 3, 3, 0]
  rw [loop.eq_1]; simp only [ssa.verify.check_dom_tree_loop1.body, k_vec_len8',
    show (0#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, ssa.verify.check_dom_event,
    k_none_eq, show ¬ (0#u32 = 4294967295#u32) by decide, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_slice_idx0, decide_true, k_prod_cases, Bool.true_and, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    show ¬ (1#u32 = 4294967295#u32) by decide, show ¬ (0#u32 = 4294967295#u32) by decide,
    k_cast_u32_usize 1#u32 1#usize rfl, k_slice_idx1,
    show ((1#u32 : U32) != 0#u32) = true by decide, decide_true, k_prod_cases, Bool.true_and,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    show ¬ (2#u32 = 4294967295#u32) by decide, show ¬ (1#u32 = 4294967295#u32) by decide,
    k_cast_u32_usize 2#u32 2#usize rfl, k_slice_idx2,
    show ((2#u32 : U32) != 0#u32) = true by decide,
    show ((2#u32 : U32) != 1#u32) = true by decide, decide_true, k_prod_cases, Bool.true_and,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    show ¬ (2#u32 = 4294967295#u32) by decide, show ¬ (2#u32 = 0#u32) by decide,
    k_cast_u32_usize 2#u32 2#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl,
    k_cast_u32_usize 4#u32 4#usize rfl, k_slice_idx2, k_slice_idx1, k_slice_len4,
    show (1#usize < 4#usize) by decide, show (3#usize < 4#usize) by decide, decide_true,
    show ¬ (2#usize = 3#usize) by decide, show ((2#u32 : U32) != 2#u32) = false by decide,
    Bool.false_eq_true, k_prod_cases, Bool.true_and, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show (4#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx4', bind_ok,
    show ¬ (1#u32 = 4294967295#u32) by decide, show ¬ (1#u32 = 0#u32) by decide,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl,
    k_cast_u32_usize 7#u32 7#usize rfl, k_slice_idx1, k_slice_idx0, k_slice_len4,
    show (0#usize < 4#usize) by decide, show (4#usize < 7#usize) by decide, decide_true,
    show ¬ (1#usize = 4#usize) by decide, show ((1#u32 : U32) != 1#u32) = false by decide,
    Bool.false_eq_true, k_prod_cases, Bool.true_and, k_usize_add 4#usize 1#usize 5#usize rfl]
  rw [loop.eq_1]; simp only [show (5#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx5', bind_ok,
    show ¬ (3#u32 = 4294967295#u32) by decide, show ¬ (0#u32 = 4294967295#u32) by decide,
    k_cast_u32_usize 3#u32 3#usize rfl, k_cast_u32_usize 5#u32 5#usize rfl, k_slice_idx3,
    show ((3#u32 : U32) != 0#u32) = true by decide, decide_true, k_prod_cases, Bool.true_and,
    k_usize_add 5#usize 1#usize 6#usize rfl]
  rw [loop.eq_1]; simp only [show (6#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx6', bind_ok,
    show ¬ (3#u32 = 4294967295#u32) by decide, show ¬ (3#u32 = 0#u32) by decide,
    k_cast_u32_usize 3#u32 3#usize rfl, k_cast_u32_usize 5#u32 5#usize rfl,
    k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 7#u32 7#usize rfl,
    k_slice_idx3, k_slice_idx0, k_slice_len4,
    show (0#usize < 4#usize) by decide, show (6#usize < 7#usize) by decide, decide_true,
    show ¬ (5#usize = 6#usize) by decide, show ((3#u32 : U32) != 3#u32) = false by decide,
    Bool.false_eq_true, k_prod_cases, Bool.true_and, k_usize_add 6#usize 1#usize 7#usize rfl]
  rw [loop.eq_1]; simp only [show (7#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx7', bind_ok,
    show ¬ (0#u32 = 4294967295#u32) by decide, k_cast_u32_usize 0#u32 0#usize rfl, k_slice_idx0,
    show ¬ (0#usize = 7#usize) by decide, show ((0#u32 : U32) != 0#u32) = false by decide,
    Bool.false_eq_true, k_prod_cases, Bool.true_and, k_usize_add 7#usize 1#usize 8#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (8#usize < 8#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    decide_true]
  -- check_dom_certificate_loop: nodes 0, 1, 2, 3
  -- node 0: succs [1, 3] (idom[1]=0 doms 0, idom[3]=0 doms 0)
  rw [loop.eq_1]; simp only [ssa.verify.check_dom_certificate_loop.body, k_slice_len4,
    show (0#usize < 4#usize) by decide, ↓reduceIte, ssa.verify.check_dom_successors, k_slice_idx0,
    bind_ok, k_none_eq, show ¬ (0#u32 = 4294967295#u32) by decide, k_vec_idx0, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, ssa.verify.check_dom_successors_loop]
  rw [loop.eq_1]; simp only [ssa.verify.check_dom_successors_loop.body,
    k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1, lift,
    k_cast_u32_usize 2#u32 2#usize rfl, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, ssa.verify.check_dom_edge, k_none_eq, k_cast_u32_usize 1#u32 1#usize rfl, k_slice_len4,
    show ¬ (1#usize ≥ 4#usize) by decide, k_slice_idx1,
    show ¬ (1#u32 = 4294967295#u32) by decide, show ¬ (1#usize = 0#usize) by decide,
    k_cast_u32_usize 0#u32 0#usize rfl, show ¬ (0#usize ≥ 4#usize) by decide, Bool.true_and]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 3#u32 3#usize rfl, show ¬ (3#usize ≥ 4#usize) by decide, k_slice_idx3,
    show ¬ (5#u32 = 4294967295#u32) by decide, show ¬ (3#usize = 0#usize) by decide,
    k_cast_u32_usize 0#u32 0#usize rfl, show ¬ (0#usize ≥ 4#usize) by decide, Bool.true_and,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, Bool.true_and]
  -- node 1: succs [3, 2] (idom[3]=0 doms 1, idom[2]=1 doms 1)
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok,
    show ¬ (1#u32 = 4294967295#u32) by decide, k_vec_idx1, k_cast_u32_usize 2#u32 2#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2,
    k_cast_u32_usize 4#u32 4#usize rfl, show (2#usize < 4#usize) by decide, ↓reduceIte,
    k_cast_u32_usize 3#u32 3#usize rfl, show ¬ (3#usize ≥ 4#usize) by decide, k_slice_idx3,
    show ¬ (5#u32 = 4294967295#u32) by decide, show ¬ (3#usize = 0#usize) by decide,
    k_cast_u32_usize 0#u32 0#usize rfl, show ¬ (0#usize ≥ 4#usize) by decide,
    show ¬ (0#usize = 1#usize) by decide, k_slice_idx0, k_slice_idx1,
    show (0#u32 < 1#u32) by decide, show decide (4#u32 < 7#u32) = true by decide, Bool.true_and,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, show ¬ (2#usize ≥ 4#usize) by decide, k_slice_idx2,
    show ¬ (2#u32 = 4294967295#u32) by decide, show ¬ (2#usize = 0#usize) by decide,
    k_cast_u32_usize 1#u32 1#usize rfl, show ¬ (1#usize ≥ 4#usize) by decide, Bool.true_and,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, Bool.true_and]
  -- node 2: succs []
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_slice_idx2, bind_ok,
    show ¬ (2#u32 = 4294967295#u32) by decide, k_vec_idx2, k_cast_u32_usize 4#u32 4#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 2#usize 1#usize 3#usize rfl, bind_ok, k_vec_idx3,
    k_cast_u32_usize 4#u32 4#usize rfl, show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, Bool.true_and]
  -- node 3: succs []
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_slice_idx3, bind_ok,
    show ¬ (5#u32 = 4294967295#u32) by decide, k_vec_idx3, k_cast_u32_usize 4#u32 4#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 3#usize 1#usize 4#usize rfl, bind_ok, k_vec_idx4',
    k_cast_u32_usize 4#u32 4#usize rfl, show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, Bool.true_and]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok]

private theorem intBranchUnbox_uncharged_succs_blk0 :
    ssa.verify.uncharged_succs intBranchUnboxBlk0 (alloc.vec.Vec.new U32) =
      ok (alloc.vec.Vec.from [1#u32, 2#u32] (by scalar_tac)) := by
  unfold ssa.verify.uncharged_succs ssa.verify.first_charge ssa.verify.first_charge_loop
    ssa.verify.uncharged_succs_loop0
  simp only [intBranchUnboxBlk0, k_vec_len3, k_vec_new]
  rw [loop.eq_1]; simp only [ssa.verify.first_charge_loop.body, show (0#usize < 3#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]; simp only [ssa.verify.uncharged_succs_loop0.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, show (3#usize ≥ 0#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, ssa.verify.instr_edge, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, show (3#usize ≥ 1#usize) by decide,
    ↓reduceIte, k_vec_idx1, bind_ok, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, show (3#usize ≥ 2#usize) by decide,
    ↓reduceIte, k_vec_idx2, bind_ok, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_vec_len3, show (3#usize ≥ 3#usize) by decide, ssa.verify.term_succs, k_vec_push0, k_vec_push1,
    ssa.verify.uncharged_succs_loop1]
  rw [loop.eq_1]; simp only [ssa.verify.uncharged_succs_loop1.body, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases,
    k_vec_push0, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_prod_cases, k_vec_push1, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]

private theorem intBranchUnbox_uncharged_succs_blk1 :
    ssa.verify.uncharged_succs intBranchUnboxBlk1 (alloc.vec.Vec.new U32) =
      ok (alloc.vec.Vec.from [2#u32] (by scalar_tac)) := by
  unfold ssa.verify.uncharged_succs ssa.verify.first_charge ssa.verify.first_charge_loop
    ssa.verify.uncharged_succs_loop0
  simp only [intBranchUnboxBlk1, k_vec_len4, k_vec_new]
  rw [loop.eq_1]; simp only [ssa.verify.first_charge_loop.body, show (0#usize < 4#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]; simp only [ssa.verify.uncharged_succs_loop0.body, k_vec_len4,
    show (0#usize < 4#usize) by decide, show (4#usize ≥ 0#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, ssa.verify.instr_edge, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, show (4#usize ≥ 1#usize) by decide,
    ↓reduceIte, k_vec_idx1, bind_ok, k_vec_push0, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, show (4#usize ≥ 2#usize) by decide,
    ↓reduceIte, k_vec_idx2, bind_ok, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, show (4#usize ≥ 3#usize) by decide,
    ↓reduceIte, k_vec_idx3, bind_ok, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_vec_len4, show (4#usize ≥ 4#usize) by decide, ssa.verify.term_succs, ssa.verify.uncharged_succs_loop1]
  rw [loop.eq_1]; simp only [ssa.verify.uncharged_succs_loop1.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]

private theorem intBranchUnbox_uncharged_succs_blk2 :
    ssa.verify.uncharged_succs intBranchUnboxBlk2 (alloc.vec.Vec.new U32) =
      ok (alloc.vec.Vec.from ([] : List U32) (by scalar_tac)) := by
  unfold ssa.verify.uncharged_succs ssa.verify.first_charge ssa.verify.first_charge_loop
    ssa.verify.uncharged_succs_loop0
  simp only [intBranchUnboxBlk2, k_vec_len0, k_vec_new]
  rw [loop.eq_1]; simp only [ssa.verify.first_charge_loop.body, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, bind_ok]
  rw [loop.eq_1]; simp only [ssa.verify.uncharged_succs_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    show (0#usize ≥ 0#usize) by decide, ssa.verify.term_succs, ssa.verify.uncharged_succs_loop1]
  rw [loop.eq_1]; simp only [ssa.verify.uncharged_succs_loop1.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]

private theorem intBranchUnbox_check_reductions :
    ssa.verify.check_reductions intBranchUnboxFn = ok 0#u8 := by
  unfold ssa.verify.check_reductions ssa.verify.check_reductions_loop0
    ssa.verify.check_reductions_loop1 ssa.verify.check_reductions_loop2
    ssa.verify.check_positions ssa.verify.check_positions_loop0
  simp only [intBranchUnboxFn, k_vec_len3, k_vec_cap]
  rw [k_vec_resize_u32 3#usize 0#u32 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_vec_new]
  -- loop0: indeg = [0, 1, 2], adj = [[1, 2], [2], []]
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop0.body, show (0#usize < 3#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, intBranchUnbox_uncharged_succs_blk0,
    ssa.verify.check_reductions_loop0_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop0_loop0.body, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 3#usize) by decide, k_vec_idx_mut1,
    k_prod_cases, k_u32_add 0#u32 1#u32 1#u32 rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, show (2#usize < 3#usize) by decide, k_vec_idx_mut2,
    k_prod_cases, k_u32_add 0#u32 1#u32 1#u32 rfl, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    intBranchUnbox_uncharged_succs_blk1]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0,
    bind_ok, k_cast_u32_usize 2#u32 2#usize rfl, show (2#usize < 3#usize) by decide, k_vec_idx_mut2,
    k_prod_cases, k_u32_add 1#u32 1#u32 2#u32 rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    intBranchUnbox_uncharged_succs_blk2]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_usize_add 2#usize 1#usize 3#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop1: seed queue with indeg 0 -> q = [0], pos = [0, NONE, NONE]
  rw [k_vec_resize_u32 3#usize ssa.verify.NONE (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_none_eq]
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop1.body, show (0#usize < 3#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, lift, k_cast_usize_u32 0#usize 0#u32 rfl, k_vec_idx_mut0, k_prod_cases]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_usize_add 0#usize 1#usize 1#usize rfl, k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    show ¬ (1#u32 = 0#u32) by decide, k_usize_add 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    show ¬ (2#u32 = 0#u32) by decide, k_usize_add 2#usize 1#usize 3#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_vec_len1, k_cast_usize_u32 1#usize 1#u32 rfl]
  -- loop2: Kahn topo sort -> pos = [0, 1, 2]
  -- head=0 (u=0, adj=[1, 2]): indeg[1] 1->0 (push 1, pos[1]=1), indeg[2] 2->1
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop2.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, ssa.verify.check_reductions_loop2_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop2_loop0.body, k_vec_idx0, bind_ok,
    k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 3#usize) by decide, k_vec_idx_mut1,
    k_vec_idx1, k_vec_len1, k_cast_usize_u32 1#usize 1#u32 rfl,
    k_prod_cases, k_sub_u32 1#u32 1#u32 0#u32 (by decide) rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [k_vec_idx0, bind_ok, k_vec_len2, show (1#usize < 2#usize) by decide,
    ↓reduceIte, k_vec_idx1, k_vec_idx2, k_cast_u32_usize 2#u32 2#usize rfl,
    show (2#usize < 3#usize) by decide, k_vec_idx_mut2, k_prod_cases,
    k_sub_u32 2#u32 1#u32 1#u32 (by decide) rfl, show ¬ (1#u32 = 0#u32) by decide,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx0, bind_ok, k_vec_len2, show ¬ (2#usize < 2#usize) by decide,
    ↓reduceIte, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  -- head=1 (u=1, adj=[2]): indeg[2] 1->0 (push 2, pos[2]=2)
  rw [loop.eq_1]; simp only [k_vec_len2, show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx1, bind_ok, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, k_vec_idx2, k_vec_len2, k_cast_u32_usize 2#u32 2#usize rfl,
    k_cast_usize_u32 2#usize 2#u32 rfl, show (2#usize < 3#usize) by decide,
    k_vec_idx_mut2, k_prod_cases, k_sub_u32 1#u32 1#u32 0#u32 (by decide) rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_usize_add 0#usize 1#usize 1#usize rfl, k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [k_vec_idx1, bind_ok, k_vec_len1, show ¬ (1#usize < 1#usize) by decide,
    ↓reduceIte, k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
  -- head=2 (u=2, adj=[]): done!
  rw [loop.eq_1]; simp only [k_vec_len3, show (2#usize < 3#usize) by decide, ↓reduceIte,
    k_vec_idx2, bind_ok, k_cast_u32_usize 2#u32 2#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx2, bind_ok, k_vec_len0, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_len3, show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok,
    ssa.verify.VERIFY_OK]
  -- check_positions: 0 < 1, 0 < 2, 1 < 2
  rw [loop.eq_1]; simp only [ssa.verify.check_positions_loop0.body, show (0#usize < 3#usize) by decide,
    ↓reduceIte, k_vec_deref, k_slice_idx0, k_vec_idx0, bind_ok, k_none_eq,
    k_cast_usize_u32 0#usize 0#u32 rfl,
    show ¬ (0#u32 = 4294967295#u32) by decide, intBranchUnbox_uncharged_succs_blk0,
    ssa.verify.check_positions_loop0_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.check_positions_loop0_loop0.body, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 3#usize) by decide, k_slice_idx0, k_slice_idx1,
    show ¬ (1#u32 = 4294967295#u32) by decide, show ¬ (0#u32 ≥ 1#u32) by decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, show (2#usize < 3#usize) by decide, k_slice_idx0, k_slice_idx2,
    show ¬ (2#u32 = 4294967295#u32) by decide, show ¬ (0#u32 ≥ 2#u32) by decide,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_slice_idx1,
    k_vec_idx1, bind_ok, show ¬ (1#u32 = 4294967295#u32) by decide,
    intBranchUnbox_uncharged_succs_blk1]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0,
    bind_ok, k_cast_u32_usize 2#u32 2#usize rfl, show (2#usize < 3#usize) by decide,
    k_slice_idx1, k_slice_idx2, show ¬ (2#u32 = 4294967295#u32) by decide,
    show ¬ (1#u32 ≥ 2#u32) by decide, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_slice_idx2,
    k_vec_idx2, bind_ok, show ¬ (2#u32 = 4294967295#u32) by decide,
    intBranchUnbox_uncharged_succs_blk2]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]

/-- Pure-Lean kernel proof that the production SSA verifier accepts `intBranchUnboxFn`. -/
theorem intBranchUnbox_verify_code :
    ssa.verify.verify_code intBranchUnboxFn = ok 0#u8 := by
  unfold ssa.verify.verify_code
  rw [intBranchUnbox_check_header, bind_ok]
  simp only [ssa.verify.VERIFY_OK, show ((0#u8 : U8) != 0#u8) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  rw [intBranchUnbox_build_segments, bind_ok]
  rw [intBranchUnbox_collect_defs, bind_ok]
  dsimp only
  rw [intBranchUnbox_dominators, bind_ok]
  rw [k_prod_cases, k_vec_deref]
  rw [intBranchUnbox_dom_intervals, bind_ok]
  rw [k_prod_cases]
  have hdom : ∀ h1 h2,
      (ssa.verify.DomInfo.mk intBranchUnboxVDefs.node intBranchUnboxVDefs.pos
        (alloc.vec.Vec.from [0#u32, 1#u32, 2#u32, 5#u32] h1)
        (alloc.vec.Vec.from [7#u32, 4#u32, 3#u32, 6#u32] h2)) =
      intBranchUnboxDomInfo := fun _ _ => rfl
  rw [hdom, intBranchUnbox_check_all_uses, bind_ok]
  simp only [show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [k_vec_deref, k_vec_deref, intBranchUnbox_check_dom_certificate, bind_ok]
  simp only [↓reduceIte]
  exact intBranchUnbox_check_reductions

end BeamcProofs.Opt.Extracted.UnboxScalar
