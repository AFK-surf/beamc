/-
  End-to-end non-vacuous kernel witness (`0 native_decide`, `0 cbv`):

  Constructs a concrete 2-block `arity = 1` CoreSSA function `twoBlockArity1Fn` with a real
  `.Jump 1#u32 [0#u32]` edge (`blk0 → blk1`, `blk0.params = [0#u32]`, `blk1.params = [1#u32]`,
  `blk1.term = .Unreachable`), proves `ssa.verify.verify_code twoBlockArity1Fn = ok 0#u8`
  purely in the Lean kernel, and applies `HoistSsaAvailability.ofVerifyCode'` to obtain a
  concrete `HoistSsaAvailability twoBlockArity1Fn` with `avail.blkDef 0 0#u32` and
  `∀ v, avail.blkDef 0 v → v = 0#u32`.
-/
import BeamcProofs.Opt.Extracted.BsmAvailabilityChain
import BeamcProofs.Opt.Extracted.KernelEvalHelpers

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Extracted.KernelEval

namespace BeamcProofs.Opt.Extracted.Bsm

/-! ### 1. Concrete 2-block `arity = 1` witness function -/

def twoBlockArity1Blk0 : ssa.SsaBlock := {
  id := 0#u32
  params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
  instrs := alloc.vec.Vec.from ([] : List ssa.SsaInstr) (by scalar_tac)
  term := .Jump 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac))
}

def twoBlockArity1Blk1 : ssa.SsaBlock := {
  id := 1#u32
  params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
  instrs := alloc.vec.Vec.from ([] : List ssa.SsaInstr) (by scalar_tac)
  term := .Unreachable
}

def twoBlockArity1Fn : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 1#u32
  fun_atom := 2#u32
  arity := 1#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [twoBlockArity1Blk0, twoBlockArity1Blk1] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac)
}

/-! ### 2. Local witness constant (shared kernel eval lemmas live in `KernelEvalHelpers`) -/

private theorem k_none_eq : ssa.verify.NONE = 4294967295#u32 := by
  unfold ssa.verify.NONE core.num.U32.MAX
  apply UScalar.eq_of_val_eq; decide

/-! ### 3. Step-by-step kernel evaluation of `ssa.verify.verify_code twoBlockArity1Fn` -/

private theorem twoBlock_check_header :
    ssa.verify.check_header twoBlockArity1Fn = ok 0#u8 := by
  unfold ssa.verify.check_header ssa.has_dense_block_ids ssa.has_dense_block_ids_loop
    ssa.check_entry_structure ssa.check_entry_param_types ssa.check_entry_param_types_loop
  simp only [twoBlockArity1Fn, k_vec_is_empty_cons, bind_ok, Bool.false_eq_true, ↓reduceIte,
    ssa.verify.VERIFY_OK, ssa.ENTRY_OK]
  rw [loop.eq_1]; simp only [ssa.has_dense_block_ids_loop.body, ssa.block_id_matches_index,
    k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    twoBlockArity1Blk0, lift, k_cast_u32_usize 0#u32 0#usize rfl, decide_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    twoBlockArity1Blk1, k_cast_u32_usize 1#u32 1#usize rfl, decide_true,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_len1, k_vec_deref, k_cast_u16_usize 1#u16 1#usize rfl,
    show ((1#usize : Usize) != 1#usize) = false by decide, Bool.false_eq_true,
    show ((0#u8 : U8) != 0#u8) = false by decide]
  rw [loop.eq_1]; simp only [ssa.check_entry_param_types_loop.body,
    k_vec_idx0, twoBlockArity1Blk0, k_vec_len1, k_vec_len2, k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, k_slice_len2, show ¬ (0#usize ≥ 2#usize) by decide,
    ssa.ENTRY_OK, ssa.entry_param_type_ok, ssa.verify.same_type, ssa.same_val_type,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx0, twoBlockArity1Blk0, k_vec_len1,
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private def twoBlockSegGraph : ssa.verify.SegGraph := {
  base := alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac)
  ibase := alloc.vec.Vec.from [0#u32, 0#u32, 0#u32] (by scalar_tac)
  seg := alloc.vec.Vec.from ([] : List U32) (by scalar_tac)
  sstart := alloc.vec.Vec.from [0#u32, 1#u32, 1#u32] (by scalar_tac)
  slist := alloc.vec.Vec.from [1#u32] (by scalar_tac)
  pstart := alloc.vec.Vec.from [0#u32, 0#u32, 1#u32] (by scalar_tac)
  plist := alloc.vec.Vec.from [0#u32] (by scalar_tac)
}

private theorem twoBlock_build_segments :
    ssa.verify.build_segments twoBlockArity1Fn = ok twoBlockSegGraph := by
  unfold ssa.verify.build_segments ssa.verify.build_segments_loop0 ssa.verify.build_segments_loop1
    ssa.verify.build_segments_loop2 ssa.verify.build_segments_loop3
    ssa.verify.build_segments_loop4 ssa.verify.build_segments_loop5
  simp only [twoBlockArity1Fn, k_vec_len2, k_vec_cap, k_vec_new,
    k_usize_add 2#usize 1#usize 3#usize rfl, bind_ok]
  -- loop0: 2 blocks, 0 instrs
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop0.body,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, twoBlockArity1Blk0,
    k_vec_len0, k_usize_add 0#usize 0#usize 0#usize rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, twoBlockArity1Blk1,
    k_vec_len0, k_usize_add 0#usize 0#usize 0#usize rfl, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop1: blk0
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop1.body,
    show (0#usize < 2#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_vec_len0, lift, bind_ok, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, ssa.verify.build_segments_loop1_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop1_loop0.body, k_vec_idx0, bind_ok,
    k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_prod_cases,
    k_u32_add 0#u32 1#u32 1#u32 rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  -- loop1: blk1
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_vec_len0, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append]
  rw [loop.eq_1]; simp only [k_vec_idx1, bind_ok,
    k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_prod_cases,
    k_u32_add 0#u32 1#u32 1#u32 rfl, k_u32_add 1#u32 1#u32 2#u32 rfl,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases, k_vec_len0, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok, k_cast_u32_usize 2#u32 2#usize rfl,
    k_usize_add 2#usize 1#usize 3#usize rfl, k_vec_new]
  -- loop2: blk0 (Jump 1)
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop2.body,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, k_vec_len0, lift, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, ssa.verify.build_segments_loop2_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop2_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases, ssa.verify.term_succs,
    k_vec_new, k_vec_len1]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, ssa.verify.build_segments_loop2_loop1]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop2_loop1.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 2#usize) by decide, k_vec_idx1]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- loop2: blk1 (Unreachable)
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, k_vec_len1, k_cast_usize_u32 1#usize 1#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append]
  rw [loop.eq_1]; simp only [k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases, k_vec_len1, k_cast_usize_u32 1#usize 1#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append]
  -- loop3
  rw [k_vec_resize_u32 3#usize 0#u32 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop3.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx_mut2,
    k_prod_cases, k_u32_add 0#u32 1#u32 1#u32 rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- loop4
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop4.body,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx_mut1, k_prod_cases,
    k_u32_add 0#u32 0#u32 0#u32 rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx_mut2, k_prod_cases,
    k_u32_add 1#u32 0#u32 1#u32 rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- fill, plist, loop5
  rw [k_vec_resize_u32 2#usize 0#u32 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  rw [k_vec_resize_u32 1#usize 0#u32 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  -- loop5: v = 0
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop5.body,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, ssa.verify.build_segments_loop5_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop5_loop0.body,
    k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_u32_add 0#u32 0#u32 0#u32 rfl, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_idx_mut0, k_prod_cases, k_cast_usize_u32 0#usize 0#u32 rfl, k_vec_idx_mut1,
    k_u32_add 0#u32 1#u32 1#u32 rfl]
  rw [loop.eq_1]; simp only [bind_ok, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    k_prod_cases]
  -- loop5: v = 1
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2, k_cast_u32_usize 1#u32 1#usize rfl, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private def twoBlockDefs : ssa.verify.Defs := {
  node := alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac)
  pos := alloc.vec.Vec.from [(-1)#i64, (-1)#i64] (by scalar_tac)
}

private theorem twoBlock_collect_defs :
    ssa.verify.collect_defs twoBlockArity1Fn twoBlockSegGraph = ok (some twoBlockDefs) := by
  unfold ssa.verify.collect_defs ssa.verify.collect_defs_loop
  simp only [twoBlockArity1Fn, twoBlockSegGraph, k_vec_len2]
  rw [k_vec_resize_u32 2#usize ssa.verify.NONE (by scalar_tac), bind_ok]
  rw [k_vec_resize_i64 2#usize 0#i64 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_none_eq]
  -- b = 0
  rw [loop.eq_1]; simp only [ssa.verify.collect_defs_loop.body, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, ssa.verify.def_block, ssa.verify.set_defs,
    ssa.verify.set_defs_loop, k_vec_idx0, bind_ok, twoBlockArity1Blk0, k_vec_deref]
  rw [loop.eq_1]; simp only [ssa.verify.set_defs_loop.body, k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, ssa.verify.set_def,
    lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_len2, show ¬ (0#usize ≥ 2#usize) by decide,
    k_vec_idx0, k_none_eq, show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide,
    Bool.false_eq_true, k_vec_idx_mut0, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    ssa.verify.def_block_loop]
  rw [loop.eq_1]; simp only [ssa.verify.def_block_loop.body, k_vec_idx0, bind_ok,
    k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- b = 1
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, twoBlockArity1Blk1, k_vec_deref]
  rw [loop.eq_1]; simp only [k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len2, show ¬ (1#usize ≥ 2#usize) by decide,
    k_vec_idx1, show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide,
    Bool.false_eq_true, k_vec_idx_mut1, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [bind_ok,
    k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_prod_cases,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- b = 2
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rfl

private theorem twoBlock_dominators :
    ssa.verify.dominators twoBlockSegGraph =
      ok (alloc.vec.Vec.from [0#u32, 0#u32] (by scalar_tac),
          alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac)) := by
  unfold ssa.verify.dominators ssa.verify.SegGraph.nodes ssa.verify.dominators_loop0
    ssa.verify.dominators_loop1 ssa.verify.dominators_loop2
  simp only [twoBlockSegGraph, k_vec_len3, k_usize_sub 3#usize 1#usize 2#usize rfl, bind_ok]
  rw [k_vec_resize_u32 2#usize ssa.verify.NONE (by scalar_tac), bind_ok]
  rw [k_vec_resize_bool 2#usize false (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_vec_cap, k_vec_new, k_vec_idx0, bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_vec_idx_mut0, bind_ok, k_prod_cases, k_none_eq]
  -- loop0 iter 1: sp=1, (0, 0) -> push (1, 1)
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop0.body,
    show (1#usize > 0#usize) by decide, ↓reduceIte, k_usize_sub 1#usize 1#usize 0#usize rfl,
    bind_ok, k_vec_idx0, k_prod_cases, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx1, show (0#u32 < 1#u32) by decide,
    k_u32_add 0#u32 1#u32 1#u32 rfl, k_vec_idx_mut0, k_cast_u32_usize 1#u32 1#usize rfl,
    Bool.false_eq_true, k_vec_idx_mut1, k_vec_len1, show ¬ (1#usize < 1#usize) by decide]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl,
    bind_ok]
  -- loop0 iter 2: sp=2, (1, 1) -> pop, post=[1]
  rw [loop.eq_1]; simp only [show (2#usize > 0#usize) by decide, ↓reduceIte, k_usize_sub 2#usize 1#usize 1#usize rfl,
    bind_ok, k_vec_idx1, k_prod_cases, k_cast_u32_usize 1#u32 1#usize rfl,
    k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx2, show ¬ (1#u32 < 1#u32) by decide]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, bind_ok]
  -- loop0 iter 3: sp=1, (0, 1) -> pop, post=[1, 0]
  rw [loop.eq_1]; simp only [show (1#usize > 0#usize) by decide, ↓reduceIte, k_usize_sub 1#usize 1#usize 0#usize rfl,
    bind_ok, k_vec_idx0, k_prod_cases, k_cast_u32_usize 0#u32 0#usize rfl,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx1, show ¬ (1#u32 < 1#u32) by decide]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok]
  -- loop0 iter 4: sp=0 -> done
  rw [loop.eq_1]; simp only [show ¬ (0#usize > 0#usize) by decide, ↓reduceIte, bind_ok, k_vec_len2]
  -- loop1 iter 1: i=2
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop1.body,
    show (2#usize > 0#usize) by decide, ↓reduceIte, k_usize_sub 2#usize 1#usize 1#usize rfl,
    bind_ok, k_vec_len0, k_vec_idx1, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut0,
    k_prod_cases, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, bind_ok]
  -- loop1 iter 2: i=1
  rw [loop.eq_1]; simp only [show (1#usize > 0#usize) by decide, ↓reduceIte, k_usize_sub 1#usize 1#usize 0#usize rfl,
    bind_ok, k_vec_len1, k_vec_idx0, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx_mut1,
    k_prod_cases, k_cast_usize_u32 1#usize 1#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok]
  -- loop1 iter 3: i=0 -> done
  rw [loop.eq_1]; simp only [show ¬ (0#usize > 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2 iter 1: changed = true
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop2.body, ↓reduceIte,
    ssa.verify.dominators_loop2_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop2_loop0.body, k_vec_len2,
    show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl,
    ssa.verify.dominators_loop2_loop0_loop0, k_none_eq]
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop2_loop0_loop0.body,
    k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_cast_u32_usize 0#u32 0#usize rfl, k_none_eq,
    show (0#u32 != 4294967295#u32) by decide, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [bind_ok, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    show (0#u32 != 4294967295#u32) by decide, k_vec_idx_mut1, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2 iter 2: changed = true -> no change
  rw [loop.eq_1]; simp only [↓reduceIte]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2, k_cast_u32_usize 1#u32 1#usize rfl, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_cast_u32_usize 0#u32 0#usize rfl, show (0#u32 != 4294967295#u32) by decide, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [bind_ok, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    show ((0#u32 : U32) != 0#u32) = false by decide, Bool.false_eq_true, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2 iter 3: changed = false -> done
  rw [loop.eq_1]; simp only [Bool.false_eq_true, ↓reduceIte,
    bind_ok]

private theorem twoBlock_dom_intervals :
    ssa.verify.dom_intervals (Slice.from [0#u32, 0#u32] (by scalar_tac)) =
      ok (alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac),
          alloc.vec.Vec.from [3#u32, 2#u32] (by scalar_tac)) := by
  unfold ssa.verify.dom_intervals ssa.verify.dom_intervals_loop0 ssa.verify.dom_intervals_loop1
  simp only [k_slice_len2]
  rw [k_vec_resize_u32 2#usize ssa.verify.NONE (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_none_eq]
  -- loop0: v=2
  rw [loop.eq_1]; simp only [ssa.verify.dom_intervals_loop0.body,
    show (2#usize > 1#usize) by decide, ↓reduceIte, k_usize_sub 2#usize 1#usize 1#usize rfl,
    bind_ok, k_slice_idx1, k_none_eq, show (0#u32 != 4294967295#u32) by decide, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, show (0#usize != 1#usize) by decide, k_vec_idx0,
    k_vec_idx_mut1, k_vec_idx_mut0, k_prod_cases, k_cast_usize_u32 1#usize 1#u32 rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize > 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- pre, stack init (already resized by first k_vec_resize_u32)
  simp only [k_vec_new, k_vec_idx0, bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_u32_add 0#u32 1#u32 1#u32 rfl, bind_ok]
  -- loop1 iter 1: sp=1, (0, 1) -> push (1, NONE), pre=[0, 1], clock=2
  rw [loop.eq_1]; simp only [ssa.verify.dom_intervals_loop1.body,
    show (1#usize > 0#usize) by decide, ↓reduceIte, k_usize_sub 1#usize 1#usize 0#usize rfl,
    bind_ok, k_vec_idx0, k_prod_cases, k_none_eq, show (1#u32 != 4294967295#u32) by decide, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1, k_vec_idx_mut0, k_vec_idx_mut1,
    k_u32_add 1#u32 1#u32 2#u32 rfl, k_vec_len1, show ¬ (1#usize < 1#usize) by decide]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl,
    bind_ok]
  -- loop1 iter 2: sp=2, (1, NONE) -> postn[1]:=2, clock=3
  rw [loop.eq_1]; simp only [show (2#usize > 0#usize) by decide, ↓reduceIte, k_usize_sub 2#usize 1#usize 1#usize rfl,
    bind_ok, k_vec_idx1, k_prod_cases, show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx_mut1, k_u32_add 2#u32 1#u32 3#u32 rfl]
  -- loop1 iter 3: sp=1, (0, NONE) -> postn[0]:=3, clock=4
  rw [loop.eq_1]; simp only [show (1#usize > 0#usize) by decide, ↓reduceIte, k_usize_sub 1#usize 1#usize 0#usize rfl,
    bind_ok, k_vec_idx0, k_prod_cases, show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut0, k_u32_add 3#u32 1#u32 4#u32 rfl]
  -- loop1 iter 4: sp=0 -> done
  rw [loop.eq_1]; simp only [show ¬ (0#usize > 0#usize) by decide, ↓reduceIte, bind_ok]

private def twoBlockDomInfo : ssa.verify.DomInfo := {
  def_node := twoBlockDefs.node
  def_pos := twoBlockDefs.pos
  pre := alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac)
  post := alloc.vec.Vec.from [3#u32, 2#u32] (by scalar_tac)
}

private theorem twoBlock_check_all_uses :
    ssa.verify.check_all_uses twoBlockArity1Fn twoBlockSegGraph twoBlockDomInfo = ok 0#u8 := by
  unfold ssa.verify.check_all_uses ssa.verify.check_all_uses_loop
  simp only [ssa.verify.VERIFY_OK]
  -- b = 0
  rw [loop.eq_1]; simp only [ssa.verify.check_all_uses_loop.body, twoBlockArity1Fn, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, ssa.verify.check_block_uses,
    ssa.verify.check_block_uses_loop]
  rw [loop.eq_1]; simp only [ssa.verify.check_block_uses_loop.body, k_vec_idx0, bind_ok,
    twoBlockArity1Blk0, k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_prod_cases,
    ssa.verify.VERIFY_OK, show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    ssa.verify.term_uses, ssa.verify.extend_vals, k_vec_new, k_vec_deref, extend_from_slice_valId_new_eq, ssa.verify.term_node, twoBlockSegGraph, lift,
    k_hcast_usize_i64_zero, ssa.verify.check_uses, ssa.verify.check_uses_loop]
  rw [loop.eq_1]; simp only [ssa.verify.check_uses_loop.body, k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, ssa.verify.check_use,
    twoBlockDomInfo, twoBlockDefs, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_len2,
    show ¬ (0#usize ≥ 2#usize) by decide, k_vec_idx0, k_none_eq, ssa.verify.VERIFY_OK,
    show ¬ (0#u32 = 4294967295#u32) by decide, show ¬ ((-1)#i64 ≥ 0#i64) by decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [k_slice_len1,
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, ssa.verify.VERIFY_OK,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, ssa.verify.check_term_edges,
    k_vec_deref, ssa.verify.check_edge_args, lift, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len2,
    show ¬ (1#usize ≥ 2#usize) by decide, k_vec_idx1, twoBlockArity1Blk1,
    ssa.verify.check_args_types, k_slice_len1, show ((1#usize : Usize) != 1#usize) = false by decide,
    ssa.verify.check_args_types_loop]
  rw [loop.eq_1]; simp only [ssa.verify.check_args_types_loop.body, k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl, k_slice_len2,
    show ¬ (0#usize ≥ 2#usize) by decide, show ¬ (1#usize ≥ 2#usize) by decide, k_slice_idx1,
    ssa.verify.same_type, ssa.same_val_type, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- b = 1
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]; simp only [k_vec_idx1, bind_ok,
    k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_prod_cases,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_vec_new, k_vec_deref, k_hcast_usize_i64_zero]
  rw [loop.eq_1]; simp only [k_slice_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  -- b = 2
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]

private theorem twoBlock_check_dom_certificate :
    ssa.verify.check_dom_certificate twoBlockSegGraph
      (Slice.from [0#u32, 0#u32] (by scalar_tac))
      (Slice.from [0#u32, 1#u32] (by scalar_tac))
      (Slice.from [3#u32, 2#u32] (by scalar_tac)) = ok true := by
  unfold ssa.verify.check_dom_certificate ssa.verify.SegGraph.nodes ssa.verify.check_dom_tree
    ssa.verify.check_dom_tree_loop0 ssa.verify.check_dom_tree_loop1
    ssa.verify.check_dom_certificate_loop
  simp only [twoBlockSegGraph, k_slice_len2, k_vec_len3, k_usize_sub 3#usize 1#usize 2#usize rfl,
    bind_ok, show ((2#usize : Usize) != 2#usize) = false by decide, Bool.false_eq_true, ↓reduceIte,
    show ¬ (2#usize = 0#usize) by decide, lift, k_none_eq,
    show ¬ (2#usize > UScalar.cast .Usize 4294967295#u32) by scalar_tac, k_slice_idx0,
    show ((0#u32 : U32) != 0#u32) = false by decide, k_usize_add 2#usize 2#usize 4#usize rfl]
  rw [k_vec_resize_u32 4#usize 4294967295#u32 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  -- check_dom_tree_loop0: node = 0
  rw [loop.eq_1]; simp only [ssa.verify.check_dom_tree_loop0.body,
    show (0#usize < 2#usize) by decide, ↓reduceIte, lift, bind_ok, k_vec_deref_mut, k_prod_cases,
    ssa.verify.record_dom_interval, k_slice_idx0, k_none_eq,
    show ¬ (0#u32 = 4294967295#u32) by decide, show ¬ (3#u32 = 4294967295#u32) by decide,
    show ¬ (0#u32 ≥ 3#u32) by decide, k_cast_u32_usize 3#u32 3#usize rfl,
    k_cast_u32_usize 0#u32 0#usize rfl, k_slice_len4, show ¬ (3#usize ≥ 4#usize) by decide,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_slice_idx3, k_cast_usize_u32 0#usize 0#u32 rfl, k_slice_update0, k_slice_update3,
    k_usize_add 0#usize 1#usize 1#usize rfl, Bool.true_and, Slice.from_val]
  -- check_dom_tree_loop0: node = 1
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_vec_deref_mut, k_prod_cases,
    k_slice_idx1, show ¬ (1#u32 = 4294967295#u32) by decide, show ¬ (2#u32 = 4294967295#u32) by decide,
    show ¬ (1#u32 ≥ 2#u32) by decide, k_cast_u32_usize 2#u32 2#usize rfl,
    k_cast_u32_usize 1#u32 1#usize rfl, k_slice_len4, show ¬ (2#usize ≥ 4#usize) by decide,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_slice_idx2, k_cast_usize_u32 1#usize 1#u32 rfl, k_slice_update1, k_slice_update2,
    k_usize_add 1#usize 1#usize 2#usize rfl, Bool.true_and, Slice.from_val]
  -- check_dom_tree_loop0: node = 2
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- check_dom_tree_loop1: time = 0
  rw [loop.eq_1]; simp only [ssa.verify.check_dom_tree_loop1.body, k_vec_len4,
    show (0#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    ssa.verify.check_dom_event, k_none_eq, show ¬ (0#u32 = 4294967295#u32) by decide, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, k_slice_idx0, decide_true, k_prod_cases, Bool.true_and,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- time = 1
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    show ¬ (1#u32 = 4294967295#u32) by decide, k_cast_u32_usize 1#u32 1#usize rfl, k_slice_idx1, show ¬ (0#u32 = 4294967295#u32) by decide,
    show (1#u32 != 0#u32) by decide, decide_true, k_prod_cases, Bool.true_and,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- time = 2
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    show ¬ (1#u32 = 4294967295#u32) by decide, k_cast_u32_usize 1#u32 1#usize rfl, k_slice_idx1, show ¬ (1#usize = 2#usize) by decide,
    show ((1#u32 : U32) != 1#u32) = false by decide, Bool.false_eq_true,
    show ¬ (1#u32 = 0#u32) by decide, k_cast_u32_usize 0#u32 0#usize rfl, k_slice_len2,
    show (0#usize < 2#usize) by decide, k_slice_idx0, k_cast_u32_usize 3#u32 3#usize rfl,
    show (2#usize < 3#usize) by decide, decide_true, k_prod_cases, Bool.true_and,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  -- time = 3
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    show ¬ (0#u32 = 4294967295#u32) by decide, k_cast_u32_usize 0#u32 0#usize rfl, k_slice_idx0, show ¬ (0#usize = 3#usize) by decide,
    show ((0#u32 : U32) != 0#u32) = false by decide, Bool.false_eq_true, k_prod_cases,
    Bool.true_and, k_usize_add 3#usize 1#usize 4#usize rfl]
  -- time = 4
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases, decide_true]
  -- check_dom_certificate_loop: node = 0
  rw [loop.eq_1]; simp only [ssa.verify.check_dom_certificate_loop.body, k_slice_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, ssa.verify.check_dom_successors, k_slice_idx0,
    bind_ok, k_none_eq, show ¬ (0#u32 = 4294967295#u32) by decide, k_vec_idx0, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, ssa.verify.check_dom_successors_loop]
  rw [loop.eq_1]; simp only [ssa.verify.check_dom_successors_loop.body,
    k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, ssa.verify.check_dom_edge, k_slice_len2, show ¬ (1#usize ≥ 2#usize) by decide,
    k_slice_idx1, k_none_eq, show ¬ (1#u32 = 4294967295#u32) by decide,
    show ¬ (1#usize = 0#usize) by decide, k_cast_u32_usize 0#u32 0#usize rfl,
    show ¬ (0#usize ≥ 2#usize) by decide, Bool.true_and]
  rw [loop.eq_1]; simp only [bind_ok, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte]
  -- node = 1
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_slice_idx1,
    bind_ok, show ¬ (1#u32 = 4294967295#u32) by decide, k_vec_idx1, k_cast_u32_usize 1#u32 1#usize rfl]
  rw [loop.eq_1]; simp only [k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2, k_cast_u32_usize 1#u32 1#usize rfl, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    Bool.true_and]
  -- node = 2
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]

private theorem twoBlock_uncharged_succs_blk0 :
    ssa.verify.uncharged_succs twoBlockArity1Blk0 (alloc.vec.Vec.new U32) =
      ok (alloc.vec.Vec.from [1#u32] (by scalar_tac)) := by
  unfold ssa.verify.uncharged_succs ssa.verify.first_charge ssa.verify.first_charge_loop
    ssa.verify.uncharged_succs_loop0
  simp only [twoBlockArity1Blk0, k_vec_len0, k_vec_new]
  rw [loop.eq_1]; simp only [ssa.verify.first_charge_loop.body,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]; simp only [ssa.verify.uncharged_succs_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    show (0#usize ≥ 0#usize) by decide, ssa.verify.term_succs, k_vec_len1]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, ssa.verify.uncharged_succs_loop1]
  rw [loop.eq_1]; simp only [ssa.verify.uncharged_succs_loop1.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]

private theorem twoBlock_uncharged_succs_blk1 :
    ssa.verify.uncharged_succs twoBlockArity1Blk1 (alloc.vec.Vec.new U32) =
      ok (alloc.vec.Vec.from ([] : List U32) (by scalar_tac)) := by
  unfold ssa.verify.uncharged_succs ssa.verify.first_charge ssa.verify.first_charge_loop
    ssa.verify.uncharged_succs_loop0
  simp only [twoBlockArity1Blk1, k_vec_len0, k_vec_new]
  rw [loop.eq_1]; simp only [ssa.verify.first_charge_loop.body,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]; simp only [ssa.verify.uncharged_succs_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    show (0#usize ≥ 0#usize) by decide, ssa.verify.term_succs, ssa.verify.uncharged_succs_loop1]
  rw [loop.eq_1]; simp only [ssa.verify.uncharged_succs_loop1.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]

private theorem twoBlock_check_reductions :
    ssa.verify.check_reductions twoBlockArity1Fn = ok 0#u8 := by
  unfold ssa.verify.check_reductions ssa.verify.check_reductions_loop0
    ssa.verify.check_reductions_loop1 ssa.verify.check_reductions_loop2
    ssa.verify.check_positions ssa.verify.check_positions_loop0
  simp only [twoBlockArity1Fn, k_vec_len2, k_vec_cap]
  rw [k_vec_resize_u32 2#usize 0#u32 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  -- loop0: b = 0
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop0.body,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    twoBlock_uncharged_succs_blk0, ssa.verify.check_reductions_loop0_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop0_loop0.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 2#usize) by decide, k_vec_idx_mut1,
    k_prod_cases, k_u32_add 0#u32 1#u32 1#u32 rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, bind_ok]
  -- loop0: b = 1
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    twoBlock_uncharged_succs_blk1]
  rw [loop.eq_1]; simp only [k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok]
  -- loop0: b = 2
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- pos init
  rw [k_vec_resize_u32 2#usize ssa.verify.NONE (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_none_eq, k_vec_new]
  -- loop1: b = 0
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop1.body,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, k_vec_len0,
    k_vec_idx_mut0, k_prod_cases, lift, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  -- loop1: b = 1
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    show ¬ (1#u32 = 0#u32) by decide, k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
  -- loop1: b = 2
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2: qi = 0
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop2.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 1#usize 1#usize rfl,
    ssa.verify.check_reductions_loop2_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop2_loop0.body, k_vec_idx0, bind_ok,
    k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 2#usize) by decide, k_vec_idx_mut1,
    k_prod_cases, k_u32_sub 1#u32 1#u32 0#u32 rfl, k_vec_idx1, k_cast_usize_u32 1#usize 1#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl,
    bind_ok]
  rw [loop.eq_1]; simp only [bind_ok,
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, k_prod_cases]
  -- loop2: qi = 1
  rw [loop.eq_1]; simp only [k_vec_len2,
    show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [bind_ok,
    k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_prod_cases]
  -- loop2: qi = 2
  rw [loop.eq_1]; simp only [k_vec_len2,
    show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_vec_deref, ssa.verify.VERIFY_OK]
  -- check_positions: b = 0
  rw [loop.eq_1]; simp only [ssa.verify.check_positions_loop0.body,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, k_none_eq,
    show ¬ (0#u32 = 4294967295#u32) by decide, k_vec_idx0, twoBlock_uncharged_succs_blk0,
    ssa.verify.check_positions_loop0_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.check_positions_loop0_loop0.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 2#usize) by decide, k_slice_idx0,
    k_slice_idx1, show ¬ (0#u32 ≥ 1#u32) by decide, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- check_positions: b = 1
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok, show ¬ (1#u32 = 4294967295#u32) by decide, k_vec_idx1, twoBlock_uncharged_succs_blk1]
  rw [loop.eq_1]; simp only [k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- check_positions: b = 2
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]

/-! ### 4. Public kernel witness theorems -/

/-- Pure Lean kernel proof (`0 native_decide`, `0 cbv`) that the real extracted verifier
    `ssa.verify.verify_code` accepts `twoBlockArity1Fn` (2 blocks, `arity = 1`, real `.Jump` edge). -/
theorem twoBlock_arity1_verify_code_ok :
    ssa.verify.verify_code twoBlockArity1Fn = ok 0#u8 := by
  unfold ssa.verify.verify_code
  rw [twoBlock_check_header, bind_ok]
  simp only [ssa.verify.VERIFY_OK, show ((0#u8 : U8) != 0#u8) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  rw [twoBlock_build_segments, bind_ok]
  rw [twoBlock_collect_defs, bind_ok]
  simp only [twoBlock_dominators, bind_ok, k_prod_cases, k_vec_deref, twoBlock_dom_intervals]
  change (do
    let e1 ← ssa.verify.check_all_uses twoBlockArity1Fn twoBlockSegGraph twoBlockDomInfo
    if e1 != 0#u8 then ok e1 else
      let s1 := alloc.vec.Vec.deref (alloc.vec.Vec.from [0#u32, 0#u32] (by scalar_tac))
      let s2 := alloc.vec.Vec.deref (alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac))
      let s3 := alloc.vec.Vec.deref (alloc.vec.Vec.from [3#u32, 2#u32] (by scalar_tac))
      let b ← ssa.verify.check_dom_certificate twoBlockSegGraph s1 s2 s3
      if b then ssa.verify.check_reductions twoBlockArity1Fn else ok ssa.verify.VERIFY_DOM_CERTIFICATE) =
    ok 0#u8
  rw [twoBlock_check_all_uses, bind_ok]
  simp only [show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, ↓reduceIte, k_vec_deref]
  rw [twoBlock_check_dom_certificate, bind_ok]
  simp only [↓reduceIte]
  exact twoBlock_check_reductions

/-- Non-vacuous end-to-end instantiation of `HoistSsaAvailability.ofVerifyCode'` directly from
    `ssa.verify.verify_code twoBlockArity1Fn = ok 0#u8` (zero manual `SegGraphSound`, zero
    `native_decide`, zero `cbv`): proves both that `0#u32` is available at entry block `0`
    (via `jumpUseDef` on `.Jump 1#u32 [0#u32]`) and that no other value is available at entry
    (via `entryDef`). -/
theorem twoBlock_arity1_avail_ofVerifyCode :
    ∃ avail : HoistSsaAvailability twoBlockArity1Fn,
      avail.blkDef 0 0#u32 ∧ (∀ v, avail.blkDef 0 v → v = 0#u32) := by
  let avail := HoistSsaAvailability.ofVerifyCode' twoBlock_arity1_verify_code_ok (by
    have h0 : twoBlockArity1Blk0.instrs.val.length = 0 := rfl
    have h1 : twoBlockArity1Blk1.instrs.val.length = 0 := rfl
    change ([twoBlockArity1Blk0, twoBlockArity1Blk1].map (fun blk => blk.instrs.val.length)).sum <
      2 ^ 32
    simp [h0, h1])
  refine ⟨avail, ?_, ?_⟩
  · have huse := avail.jumpUseDef 0 twoBlockArity1Blk0 1#u32
      (alloc.vec.Vec.from [0#u32] (by scalar_tac)) rfl rfl 0#u32 (by simp)
    rcases huse with h | ⟨k, _, hk, _, _⟩
    · exact h
    · have : twoBlockArity1Blk0.instrs.val.length = 0 := rfl
      omega
  · intro v hv
    have hmem := avail.entryDef twoBlockArity1Blk0 v rfl hv
    simpa [twoBlockArity1Blk0] using hmem

end BeamcProofs.Opt.Extracted.Bsm
