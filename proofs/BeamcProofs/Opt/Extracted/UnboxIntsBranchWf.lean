/-
  Pure-Lean kernel proof of `opt.cfg.build_seg intBranchUnboxFn`,
  `opt.wf.check_program intBranchUnboxProg = ok (.Ok ())`, and
  `FactReadScope.IndexBounds intBranchUnboxProg` (`0 cbv`, `0 native_decide`, `0 sorry`).
-/
import BeamcProofs.Opt.Extracted.UnboxIntsBranchVerify

set_option linter.unusedSimpArgs false

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Extracted.KernelEval
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Opt.FullPassSound.Gvn (SegmentEdgesFit instructionCount)

/-! ### 1. Exact `opt.cfg.SegCfg` and `opt.cfg.build_seg` -/

def intBranchUnboxSegCfg : opt.cfg.SegCfg := {
  seg_start := alloc.vec.Vec.from [0#u32, 1#u32, 3#u32] (by scalar_tac)
  ibase := alloc.vec.Vec.from [0#u32, 3#u32, 7#u32, 7#u32] (by scalar_tac)
  seg := alloc.vec.Vec.from [0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 1#u32, 1#u32] (by scalar_tac)
  total := 4#u32
  dom_pre := alloc.vec.Vec.from [0#u32, 1#u32, 2#u32, 5#u32] (by scalar_tac)
  dom_last := alloc.vec.Vec.from [7#u32, 4#u32, 3#u32, 6#u32] (by scalar_tac)
}

private theorem k_cfg_none : opt.cfg.NONE = 4294967295#u32 := by unfold opt.cfg.NONE; decide

private theorem k_vec_idx4_u32 {α : Type} (a0 a1 a2 a3 a4 : α) (h) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from [a0, a1, a2, a3, a4] h) 4#usize = ok a4 := rfl

private theorem k_vec_idx4_7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) (h) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6] h) 4#usize = ok a4 := rfl

private theorem k_vec_idx5_7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) (h) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6] h) 5#usize = ok a5 := rfl

private theorem k_vec_idx6_7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) (h) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6] h) 6#usize = ok a6 := rfl

private theorem k_vec_idx4_8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6, a7] h) 4#usize = ok a4 := rfl

private theorem k_vec_idx5_8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6, a7] h) 5#usize = ok a5 := rfl

private theorem k_vec_idx6_8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6, a7] h) 6#usize = ok a6 := rfl

private theorem k_vec_idx7_8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6, a7] h) 7#usize = ok a7 := rfl

private theorem k_vec_idx_mut3 {α : Type} (a0 a1 a2 a3 : α) (l : List α) (h) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: l) h) 3#usize =
      ok (a3, fun x => alloc.vec.Vec.from (a0 :: a1 :: a2 :: x :: l) (by simpa using h)) :=
  k_vec_idx_mut (a0 :: a1 :: a2 :: a3 :: l) h 3#usize 3 rfl (by simp)

private theorem k_vec_idx_mut4_5 {α : Type} (a0 a1 a2 a3 a4 : α) (h) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from [a0, a1, a2, a3, a4] h) 4#usize =
      ok (a4, fun x => alloc.vec.Vec.from [a0, a1, a2, a3, x] h) :=
  k_vec_idx_mut [a0, a1, a2, a3, a4] h 4#usize 4 rfl (by simp)

private theorem k_slice_idx4_u32 {α : Type} (a0 a1 a2 a3 a4 : α) (h) :
    Slice.index_usize (Slice.from [a0, a1, a2, a3, a4] h) 4#usize = ok a4 := rfl

private theorem k_slice_len3_wf {α : Type} (a0 a1 a2 : α) (h) :
    Slice.len (Slice.from [a0, a1, a2] h) = 3#usize := rfl

private theorem k_vec_len7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) (h) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6] h) = 7#usize := rfl

private theorem k_vec_len8_wf {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6, a7] h) = 8#usize := rfl

private theorem k_slice_len8_wf {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h) :
    Slice.len (Slice.from [a0, a1, a2, a3, a4, a5, a6, a7] h) = 8#usize := rfl

private theorem k_vec_push4 {α : Type} (a0 a1 a2 a3 x : α) (h1) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a0, a1, a2, a3] h1) x =
      ok (alloc.vec.Vec.from [a0, a1, a2, a3, x] (by scalar_tac)) :=
  k_vec_push [a0, a1, a2, a3] h1 x (by scalar_tac)

private theorem k_vec_push5 {α : Type} (a0 a1 a2 a3 a4 x : α) (h1) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a0, a1, a2, a3, a4] h1) x =
      ok (alloc.vec.Vec.from [a0, a1, a2, a3, a4, x] (by scalar_tac)) :=
  k_vec_push [a0, a1, a2, a3, a4] h1 x (by scalar_tac)

private theorem k_vec_push6 {α : Type} (a0 a1 a2 a3 a4 a5 x : α) (h1) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5] h1) x =
      ok (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, x] (by scalar_tac)) :=
  k_vec_push [a0, a1, a2, a3, a4, a5] h1 x (by scalar_tac)

private theorem k_vec_resize3_u32 (v : U32) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) 3#usize v =
      ok (alloc.vec.Vec.from [v, v, v] (by scalar_tac)) := by
  rw [k_vec_resize_u32 3#usize v (by simp; scalar_tac)]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]

private theorem k_vec_resize4_u32 (v : U32) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) 4#usize v =
      ok (alloc.vec.Vec.from [v, v, v, v] (by scalar_tac)) := by
  rw [k_vec_resize_u32 4#usize v (by simp; scalar_tac)]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]

private theorem k_vec_resize5_u32 (v : U32) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) 5#usize v =
      ok (alloc.vec.Vec.from [v, v, v, v, v] (by scalar_tac)) := by
  rw [k_vec_resize_u32 5#usize v (by simp; scalar_tac)]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]

private theorem k_stack_new_pair :
    opt.util.Stack.new (BuiltinCopy (U32 × U32)) =
      ok ({ items := alloc.vec.Vec.from ([] : List (U32 × U32)) (by scalar_tac), len := 0#usize } :
        opt.util.Stack (U32 × U32)) := by
  unfold opt.util.Stack.new; simp [k_vec_new]

private theorem k_stack_push_pair0 (x : U32 × U32) :
    opt.util.Stack.push (BuiltinCopy (U32 × U32))
      { items := alloc.vec.Vec.from ([] : List (U32 × U32)) (by scalar_tac), len := 0#usize } x =
      ok { items := alloc.vec.Vec.from [x] (by scalar_tac), len := 1#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_vec_push0, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl]

private theorem k_stack_push_pair1 (x y : U32 × U32) :
    opt.util.Stack.push (BuiltinCopy (U32 × U32))
      { items := alloc.vec.Vec.from [x] (by scalar_tac), len := 1#usize } y =
      ok { items := alloc.vec.Vec.from [x, y] (by scalar_tac), len := 2#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len1, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, k_vec_push1, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]

private theorem k_stack_push_pair1_reuse (x y z : U32 × U32) :
    opt.util.Stack.push (BuiltinCopy (U32 × U32))
      { items := alloc.vec.Vec.from [x, y] (by scalar_tac), len := 1#usize } z =
      ok { items := alloc.vec.Vec.from [x, z] (by scalar_tac), len := 2#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len2, show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx_mut1, bind_ok,
    k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]

private theorem k_stack_push_pair1_reuse3 (x y z w : U32 × U32) :
    opt.util.Stack.push (BuiltinCopy (U32 × U32))
      { items := alloc.vec.Vec.from [x, y, z] (by scalar_tac), len := 1#usize } w =
      ok { items := alloc.vec.Vec.from [x, w, z] (by scalar_tac), len := 2#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len3, show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx_mut1, bind_ok,
    k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]

private theorem k_stack_push_pair2 (x y z : U32 × U32) :
    opt.util.Stack.push (BuiltinCopy (U32 × U32))
      { items := alloc.vec.Vec.from [x, y] (by scalar_tac), len := 2#usize } z =
      ok { items := alloc.vec.Vec.from [x, y, z] (by scalar_tac), len := 3#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len2, show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, k_vec_push2, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl]

private theorem k_stack_push_pair2_reuse3 (x y z w : U32 × U32) :
    opt.util.Stack.push (BuiltinCopy (U32 × U32))
      { items := alloc.vec.Vec.from [x, y, z] (by scalar_tac), len := 2#usize } w =
      ok { items := alloc.vec.Vec.from [x, y, w] (by scalar_tac), len := 3#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len3, show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx_mut2, bind_ok,
    k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]

private theorem k_stack_is_empty_pair0 (v : alloc.vec.Vec (U32 × U32)) :
    opt.util.Stack.is_empty (BuiltinCopy (U32 × U32)) { items := v, len := 0#usize } = ok true := rfl

private theorem k_stack_is_empty_pair1 (v : alloc.vec.Vec (U32 × U32)) :
    opt.util.Stack.is_empty (BuiltinCopy (U32 × U32)) { items := v, len := 1#usize } = ok false := rfl

private theorem k_stack_is_empty_pair2 (v : alloc.vec.Vec (U32 × U32)) :
    opt.util.Stack.is_empty (BuiltinCopy (U32 × U32)) { items := v, len := 2#usize } = ok false := rfl

private theorem k_stack_is_empty_pair3 (v : alloc.vec.Vec (U32 × U32)) :
    opt.util.Stack.is_empty (BuiltinCopy (U32 × U32)) { items := v, len := 3#usize } = ok false := rfl

private theorem k_stack_top_mut_pair1 (x : U32 × U32) (hl) :
    opt.util.Stack.top_mut (BuiltinCopy (U32 × U32)) { items := alloc.vec.Vec.from [x] hl, len := 1#usize } =
      ok (x, fun x' => { items := alloc.vec.Vec.from [x'] hl, len := 1#usize }) := by
  unfold opt.util.Stack.top_mut
  simp only [k_usize_sub 1#usize 1#usize 0#usize rfl, bind_ok, k_vec_idx_mut0, k_prod_cases]

private theorem k_stack_top_mut_pair1_2 (x y : U32 × U32) (hl) :
    opt.util.Stack.top_mut (BuiltinCopy (U32 × U32)) { items := alloc.vec.Vec.from [x, y] hl, len := 1#usize } =
      ok (x, fun x' => { items := alloc.vec.Vec.from [x', y] hl, len := 1#usize }) := by
  unfold opt.util.Stack.top_mut
  simp only [k_usize_sub 1#usize 1#usize 0#usize rfl, bind_ok, k_vec_idx_mut0, k_prod_cases]

private theorem k_stack_top_mut_pair1_3 (x y z : U32 × U32) (hl) :
    opt.util.Stack.top_mut (BuiltinCopy (U32 × U32)) { items := alloc.vec.Vec.from [x, y, z] hl, len := 1#usize } =
      ok (x, fun x' => { items := alloc.vec.Vec.from [x', y, z] hl, len := 1#usize }) := by
  unfold opt.util.Stack.top_mut
  simp only [k_usize_sub 1#usize 1#usize 0#usize rfl, bind_ok, k_vec_idx_mut0, k_prod_cases]

private theorem k_stack_top_mut_pair2 (x y : U32 × U32) (hl) :
    opt.util.Stack.top_mut (BuiltinCopy (U32 × U32)) { items := alloc.vec.Vec.from [x, y] hl, len := 2#usize } =
      ok (y, fun y' => { items := alloc.vec.Vec.from [x, y'] hl, len := 2#usize }) := by
  unfold opt.util.Stack.top_mut
  simp only [k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx_mut1, k_prod_cases]

private theorem k_stack_top_mut_pair2_3 (x y z : U32 × U32) (hl) :
    opt.util.Stack.top_mut (BuiltinCopy (U32 × U32)) { items := alloc.vec.Vec.from [x, y, z] hl, len := 2#usize } =
      ok (y, fun y' => { items := alloc.vec.Vec.from [x, y', z] hl, len := 2#usize }) := by
  unfold opt.util.Stack.top_mut
  simp only [k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx_mut1, k_prod_cases]

private theorem k_stack_top_mut_pair3 (x y z : U32 × U32) (hl) :
    opt.util.Stack.top_mut (BuiltinCopy (U32 × U32)) { items := alloc.vec.Vec.from [x, y, z] hl, len := 3#usize } =
      ok (z, fun z' => { items := alloc.vec.Vec.from [x, y, z'] hl, len := 3#usize }) := by
  unfold opt.util.Stack.top_mut
  simp only [k_usize_sub 3#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx_mut2, k_prod_cases]

private theorem k_stack_take_pair1_3 (x y z : U32 × U32) (hl) :
    opt.util.Stack.take (BuiltinCopy (U32 × U32)) { items := alloc.vec.Vec.from [x, y, z] hl, len := 1#usize } =
      ok (x, { items := alloc.vec.Vec.from [x, y, z] hl, len := 0#usize }) := by
  unfold opt.util.Stack.take
  simp only [k_usize_sub 1#usize 1#usize 0#usize rfl, bind_ok, k_vec_idx0]

private theorem k_stack_take_pair2_3 (x y z : U32 × U32) (hl) :
    opt.util.Stack.take (BuiltinCopy (U32 × U32)) { items := alloc.vec.Vec.from [x, y, z] hl, len := 2#usize } =
      ok (y, { items := alloc.vec.Vec.from [x, y, z] hl, len := 1#usize }) := by
  unfold opt.util.Stack.take
  simp only [k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1]

private theorem k_stack_take_pair3 (x y z : U32 × U32) (hl) :
    opt.util.Stack.take (BuiltinCopy (U32 × U32)) { items := alloc.vec.Vec.from [x, y, z] hl, len := 3#usize } =
      ok (z, { items := alloc.vec.Vec.from [x, y, z] hl, len := 2#usize }) := by
  unfold opt.util.Stack.take
  simp only [k_usize_sub 3#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2]

theorem intBranchUnbox_build_seg :
    opt.cfg.build_seg intBranchUnboxFn = ok intBranchUnboxSegCfg := by
  unfold opt.cfg.build_seg
  have hnonempty : alloc.vec.Vec.is_empty intBranchUnboxFn.blocks = ok false := rfl
  simp only [hnonempty, bind_ok, Bool.false_eq_true, ↓reduceIte,
    intBranchUnbox_build_segments, intBranchUnbox_dominators, k_prod_cases, k_vec_deref,
    intBranchUnbox_dom_intervals]
  have hnodes : ssa.verify.SegGraph.nodes intBranchUnboxSegGraph = ok 4#usize := by
    unfold ssa.verify.SegGraph.nodes
    simp only [show intBranchUnboxSegGraph.sstart.len = 5#usize from rfl,
      k_usize_sub 5#usize 1#usize 4#usize rfl]
  simp only [hnodes, bind_ok, lift, k_cast_usize_u32 4#usize 4#u32 rfl]
  rfl

/-! ### 2. `opt.wf.check_program intBranchUnboxProg = ok (.Ok ())` -/

private theorem intBranchUnbox_check_blocks :
    opt.wf.check_blocks intBranchUnboxProg intBranchUnboxFn 0#u32 = ok (.Ok ()) := by
  have hvalEqI64 : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .I64 .I64 = ok true := by
    unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq ssa.ValType.read_discriminant; simp
  have hvalEqTerm : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .Term .Term = ok true := by
    unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq ssa.ValType.read_discriminant; simp
  have hvalEqBool : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .Bool .Bool = ok true := by
    unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq ssa.ValType.read_discriminant; simp
  have hvalNeI64I64 : core.cmp.PartialEq.ne.trait_default
      ssa.ValType.Insts.CoreCmpPartialEqValType .I64 .I64 = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      ssa.ValType.Insts.CoreCmpPartialEqValType; simp [hvalEqI64]
  have hvalNeTermTerm : core.cmp.PartialEq.ne.trait_default
      ssa.ValType.Insts.CoreCmpPartialEqValType .Term .Term = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      ssa.ValType.Insts.CoreCmpPartialEqValType; simp [hvalEqTerm]
  have hvalNeBoolBool : core.cmp.PartialEq.ne.trait_default
      ssa.ValType.Insts.CoreCmpPartialEqValType .Bool .Bool = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      ssa.ValType.Insts.CoreCmpPartialEqValType; simp [hvalEqBool]
  have hvalEqI64Term : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .I64 .Term = ok false := by
    unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq ssa.ValType.read_discriminant; simp
  have hvalEqTermI64 : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .Term .I64 = ok false := by
    unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq ssa.ValType.read_discriminant; simp
  have hintLikeI64 : opt.wf.Ctx.int_like { p := intBranchUnboxProg, f := intBranchUnboxFn, fid := 0#u32 } .I64 = ok true := by
    unfold opt.wf.Ctx.int_like; simp [hvalEqI64, hvalEqI64Term]
  have hintLikeTerm : opt.wf.Ctx.int_like { p := intBranchUnboxProg, f := intBranchUnboxFn, fid := 0#u32 } .Term = ok true := by
    unfold opt.wf.Ctx.int_like; simp [hvalEqTermI64, hvalEqTerm]
  have hvalEqI64Raw : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .I64 .RawHeapPtr = ok false := by
    unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq ssa.ValType.read_discriminant; simp
  have he1 : (1#i64 <<< 59#i32 : Result I64) = ok 576460752303423488#i64 := rfl
  have he2 : (-. 576460752303423488#i64 : Result I64) = ok (-576460752303423488)#i64 := rfl
  have he3 : (576460752303423488#i64 - 1#i64 : Result I64) = ok 576460752303423487#i64 := rfl
  have henc5 : abi.encode_small 5#i64 = ok (some 95#u64) := by
    unfold abi.encode_small abi.SMALL_SHIFT abi.TAG_SMALL
    rw [he1, bind_ok, he2, bind_ok, he3, bind_ok]
    rw [ite_eq_right (fun h => absurd h (by decide)), ite_eq_right (fun h => absurd h (by decide))]
    simp only [lift, show ((IScalar.hcast .U64 5#i64) <<< 4#u32 : Result U64) = ok 80#u64 from rfl, bind_ok]
    rfl
  have henc10 : abi.encode_small 10#i64 = ok (some 175#u64) := by
    unfold abi.encode_small abi.SMALL_SHIFT abi.TAG_SMALL
    rw [he1, bind_ok, he2, bind_ok, he3, bind_ok]
    rw [ite_eq_right (fun h => absurd h (by decide)), ite_eq_right (fun h => absurd h (by decide))]
    simp only [lift, show ((IScalar.hcast .U64 10#i64) <<< 4#u32 : Result U64) = ok 160#u64 from rfl, bind_ok]
    rfl
  have henc1 : abi.encode_small 1#i64 = ok (some 31#u64) := by
    unfold abi.encode_small abi.SMALL_SHIFT abi.TAG_SMALL
    rw [he1, bind_ok, he2, bind_ok, he3, bind_ok]
    rw [ite_eq_right (fun h => absurd h (by decide)), ite_eq_right (fun h => absurd h (by decide))]
    simp only [lift, show ((IScalar.hcast .U64 1#i64) <<< 4#u32 : Result U64) = ok 16#u64 from rfl, bind_ok]
    rfl
  have hnone5 : core.option.Option.is_none (some 95#u64) = false := rfl
  have hnone10 : core.option.Option.is_none (some 175#u64) = false := rfl
  have hnone1 : core.option.Option.is_none (some 31#u64) = false := rfl
  have hty0 : opt.wf.Ctx.ty { p := intBranchUnboxProg, f := intBranchUnboxFn, fid := 0#u32 } 0#u32 = ok (.Ok .I64) := by
    unfold opt.wf.Ctx.ty
    simp only [intBranchUnboxFn, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_len8_wf,
      show (0#usize < 8#usize) by decide, show ¬ (0#usize ≥ 8#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok]
  have hty1 : opt.wf.Ctx.ty { p := intBranchUnboxProg, f := intBranchUnboxFn, fid := 0#u32 } 1#u32 = ok (.Ok .I64) := by
    unfold opt.wf.Ctx.ty
    simp only [intBranchUnboxFn, lift, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len8_wf,
      show (1#usize < 8#usize) by decide, show ¬ (1#usize ≥ 8#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok]
  have hty2 : opt.wf.Ctx.ty { p := intBranchUnboxProg, f := intBranchUnboxFn, fid := 0#u32 } 2#u32 = ok (.Ok .Bool) := by
    unfold opt.wf.Ctx.ty
    simp only [intBranchUnboxFn, lift, k_cast_u32_usize 2#u32 2#usize rfl, k_vec_len8_wf,
      show (2#usize < 8#usize) by decide, show ¬ (2#usize ≥ 8#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok]
  have hty3 : opt.wf.Ctx.ty { p := intBranchUnboxProg, f := intBranchUnboxFn, fid := 0#u32 } 3#u32 = ok (.Ok .I64) := by
    unfold opt.wf.Ctx.ty
    simp only [intBranchUnboxFn, lift, k_cast_u32_usize 3#u32 3#usize rfl, k_vec_len8_wf,
      show (3#usize < 8#usize) by decide, show ¬ (3#usize ≥ 8#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok]
  have hty4 : opt.wf.Ctx.ty { p := intBranchUnboxProg, f := intBranchUnboxFn, fid := 0#u32 } 4#u32 = ok (.Ok .Term) := by
    unfold opt.wf.Ctx.ty
    simp only [intBranchUnboxFn, lift, k_cast_u32_usize 4#u32 4#usize rfl, k_vec_len8_wf,
      show (4#usize < 8#usize) by decide, show ¬ (4#usize ≥ 8#usize) by decide, ↓reduceIte, k_vec_idx4_8, bind_ok]
  have hty5 : opt.wf.Ctx.ty { p := intBranchUnboxProg, f := intBranchUnboxFn, fid := 0#u32 } 5#u32 = ok (.Ok .I64) := by
    unfold opt.wf.Ctx.ty
    simp only [intBranchUnboxFn, lift, k_cast_u32_usize 5#u32 5#usize rfl, k_vec_len8_wf,
      show (5#usize < 8#usize) by decide, show ¬ (5#usize ≥ 8#usize) by decide, ↓reduceIte, k_vec_idx5_8, bind_ok]
  have hty6 : opt.wf.Ctx.ty { p := intBranchUnboxProg, f := intBranchUnboxFn, fid := 0#u32 } 6#u32 = ok (.Ok .Term) := by
    unfold opt.wf.Ctx.ty
    simp only [intBranchUnboxFn, lift, k_cast_u32_usize 6#u32 6#usize rfl, k_vec_len8_wf,
      show (6#usize < 8#usize) by decide, show ¬ (6#usize ≥ 8#usize) by decide, ↓reduceIte, k_vec_idx6_8, bind_ok]
  have hty7 : opt.wf.Ctx.ty { p := intBranchUnboxProg, f := intBranchUnboxFn, fid := 0#u32 } 7#u32 = ok (.Ok .Term) := by
    unfold opt.wf.Ctx.ty
    simp only [intBranchUnboxFn, lift, k_cast_u32_usize 7#u32 7#usize rfl, k_vec_len8_wf,
      show (7#usize < 8#usize) by decide, show ¬ (7#usize ≥ 8#usize) by decide, ↓reduceIte, k_vec_idx7_8, bind_ok]
  have htryOk : ∀ {α : Type} (x : α),
      core.result.Result.Insts.CoreOpsTry.branch (E := CompileError) (core.result.Result.Ok x) =
        ok (core.ops.control_flow.ControlFlow.Continue x) := fun _ => rfl
  have hside2 : opt.wf.Ctx.side_target { p := intBranchUnboxProg, f := intBranchUnboxFn, fid := 0#u32 } 2#u32 = ok (.Ok ()) := by
    unfold opt.wf.Ctx.side_target
    simp only [intBranchUnboxFn, lift, k_cast_u32_usize 2#u32 2#usize rfl, k_vec_len3,
      show ¬ (2#usize ≥ 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
      intBranchUnboxBlk2, show alloc.vec.Vec.is_empty (alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)) = ok true by rfl]
  have hblksLen : intBranchUnboxFn.blocks.len = 3#usize := rfl
  have hblks0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) intBranchUnboxFn.blocks 0#usize = ok intBranchUnboxBlk0 := rfl
  have hblks1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) intBranchUnboxFn.blocks 1#usize = ok intBranchUnboxBlk1 := rfl
  have hblks2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) intBranchUnboxFn.blocks 2#usize = ok intBranchUnboxBlk2 := rfl
  have hretsLen : intBranchUnboxFn.ret_types.len = 1#usize := rfl
  have hretsDeref : intBranchUnboxFn.ret_types.deref = Slice.from [.Term] (by scalar_tac) := rfl
  unfold opt.wf.check_blocks opt.wf.check_blocks_loop
  -- blk 0
  rw [loop.eq_1]; simp only [opt.wf.check_blocks_loop.body, hblksLen,
    show (0#usize < 3#usize) by decide, ↓reduceIte, hblks0, bind_ok, opt.wf.check_block,
    ssa.block_id_matches_index,
    intBranchUnboxBlk0, lift, k_cast_u32_usize 0#u32 0#usize rfl, decide_true,
    k_vec_deref, opt.wf.check_instructions, opt.wf.check_instructions_loop]
  rw [loop.eq_1]; simp only [opt.wf.check_instructions_loop.body, k_slice_len3_wf,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, opt.wf.Ctx.instr,
    opt.ir.instr_side_exit, hty0, htryOk, hintLikeI64, henc5, hnone5, Bool.false_eq_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok,
    hty1, htryOk, hintLikeI64, henc10, hnone10, Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_slice_idx2, bind_ok,
    opt.wf.Ctx.want, opt.wf.Ctx.want_type, hty2, hty0, hty1, htryOk, hvalNeBoolBool, hvalNeI64I64,
    hvalEqI64Raw, hvalEqI64, hintLikeI64, Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, htryOk,
    opt.wf.Ctx.term, hty2, hvalNeBoolBool, Bool.false_eq_true, k_vec_deref, opt.wf.Ctx.edge, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, hblksLen, show ¬ (1#usize ≥ 3#usize) by decide,
    hblks1, intBranchUnboxBlk1, k_slice_len1, k_vec_len1,
    show ((1#usize : Usize) != 1#usize) = false by decide, opt.wf.Ctx.edge_loop]
  have hvtLen : intBranchUnboxFn.val_types.len = 8#usize := rfl
  have hvt0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValType) intBranchUnboxFn.val_types 0#usize = ok .I64 := rfl
  have hvt3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValType) intBranchUnboxFn.val_types 3#usize = ok .I64 := rfl
  rw [loop.eq_1]; simp only [opt.wf.Ctx.edge_loop.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_slice_idx0, k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_cast_u32_usize 3#u32 3#usize rfl, hvtLen, show ¬ (0#usize ≥ 8#usize) by decide,
    show ¬ (3#usize ≥ 8#usize) by decide, hvt0, hvt3, hvalEqI64, hvalNeI64I64, Bool.false_eq_true, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_len1, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, Bool.false_eq_true, htryOk,
    k_cast_u32_usize 2#u32 2#usize rfl, show ¬ (2#usize ≥ 3#usize) by decide, hblks2,
    intBranchUnboxBlk2, k_slice_len0, k_vec_len0, show ((0#usize : Usize) != 0#usize) = false by decide]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, Bool.false_eq_true, htryOk, k_usize_add 0#usize 1#usize 1#usize rfl]
  -- blk 1
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, hblks1, bind_ok,
    intBranchUnboxBlk1, k_cast_u32_usize 1#u32 1#usize rfl, decide_true, k_vec_deref]
  rw [loop.eq_1]; simp only [k_slice_len4, show (0#usize < 4#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, hty4, hty3, htryOk, hvalEqTerm, hvalEqI64, hvalNeTermTerm, hvalNeI64I64, Bool.false_eq_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok,
    hside2, hty5, hty4, htryOk, hvalEqI64, hvalEqTerm, hvalNeI64I64, hvalNeTermTerm, Bool.false_eq_true,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_slice_idx2, bind_ok,
    hty6, htryOk, hintLikeTerm, henc1, hnone1, Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_slice_idx3, bind_ok,
    hty7, hty4, hty6, htryOk, hintLikeTerm, hvalEqTerm, hvalNeTermTerm, Bool.false_eq_true,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, htryOk,
    k_vec_len1, hretsLen, show ((1#usize : Usize) != 1#usize) = false by decide, Bool.false_eq_true,
    k_vec_deref, hretsDeref, opt.wf.Ctx.want_types, opt.wf.Ctx.want_types_loop]
  have hvt7 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValType) intBranchUnboxFn.val_types 7#usize = ok .Term := rfl
  rw [loop.eq_1]; simp only [opt.wf.Ctx.want_types_loop.body, k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, lift,
    k_cast_u32_usize 7#u32 7#usize rfl, hvtLen, show ¬ (7#usize ≥ 8#usize) by decide,
    hvt7, hty7, htryOk, hvalEqTerm, hvalNeTermTerm, Bool.false_eq_true, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true, htryOk, k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 2
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, hblks2, bind_ok,
    intBranchUnboxBlk2, k_cast_u32_usize 2#u32 2#usize rfl, decide_true, k_vec_deref]
  rw [loop.eq_1]; simp only [k_slice_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, htryOk, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]

private theorem intBranchUnbox_has_bs_start_match :
    opt.wf.has_bs_start_match intBranchUnboxFn = ok false := by
  unfold opt.wf.has_bs_start_match opt.wf.has_bs_start_match_loop0
  rw [loop.eq_1]; simp only [opt.wf.has_bs_start_match_loop0.body, intBranchUnboxFn, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true, k_vec_idx0, bind_ok,
    intBranchUnboxBlk0, opt.wf.has_bs_start_match_loop0_loop0]
  rw [loop.eq_1]; simp only [opt.wf.has_bs_start_match_loop0_loop0.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true, k_vec_idx0, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true,
    k_vec_idx1, bind_ok, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true,
    k_vec_idx2, bind_ok, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok,
    Bool.false_eq_true, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true,
    k_vec_idx1, bind_ok, intBranchUnboxBlk1]
  rw [loop.eq_1]; simp only [k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte,
    Bool.false_eq_true, k_vec_idx0, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, Bool.false_eq_true,
    k_vec_idx1, bind_ok, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, Bool.false_eq_true,
    k_vec_idx2, bind_ok, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, Bool.false_eq_true,
    k_vec_idx3, bind_ok, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok,
    Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true,
    k_vec_idx2, bind_ok, intBranchUnboxBlk2]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]

private theorem intBranchUnbox_address_taken :
    ∃ bs, opt.callgraph.address_taken intBranchUnboxProg = ok bs ∧
      opt.util.BitSet.contains bs 0#usize = ok true := by
  obtain ⟨bs0, hbs0, hbs0m⟩ := BeamcCore.Opt.InterfProofs.new_spec 1#usize
  obtain ⟨bs1, hbs1, hbs1m⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs0 0#usize
  refine ⟨bs1, ?_, ?_⟩
  · unfold opt.callgraph.address_taken
    simp only [intBranchUnboxProg, k_vec_len1, hbs0, bind_ok, opt.callgraph.address_taken_loop0]
    rw [loop.eq_1]; simp only [opt.callgraph.address_taken_loop0.body, k_vec_len1,
      show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
      k_cast_u32_usize 0#u32 0#usize rfl, hbs1, k_prod_cases,
      k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
      opt.callgraph.address_taken_loop1]
    rw [loop.eq_1]; simp only [opt.callgraph.address_taken_loop1.body, k_vec_len0,
      show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, opt.callgraph.address_taken_loop2]
    rw [loop.eq_1]; simp only [opt.callgraph.address_taken_loop2.body, k_vec_len1,
      show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, intBranchUnboxFn,
      opt.callgraph.address_taken_loop2_loop0]
    -- blk 0
    rw [loop.eq_1]; simp only [opt.callgraph.address_taken_loop2_loop0.body, k_vec_len3,
      show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, intBranchUnboxBlk0,
      opt.callgraph.address_taken_loop2_loop0_loop0]
    rw [loop.eq_1]; simp only [opt.callgraph.address_taken_loop2_loop0_loop0.body, k_vec_len3,
      show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
      ssa.instr_func_refs, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
      k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
      k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok,
      k_usize_add 0#usize 1#usize 1#usize rfl]
    -- blk 1
    rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
      intBranchUnboxBlk1]
    rw [loop.eq_1]; simp only [k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte,
      k_vec_idx0, bind_ok, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
      k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
      k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]
    rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
      k_prod_cases, k_usize_add 3#usize 1#usize 4#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok,
      k_usize_add 1#usize 1#usize 2#usize rfl]
    -- blk 2
    rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
      intBranchUnboxBlk2]
    rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
      bind_ok, k_usize_add 2#usize 1#usize 3#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok,
      k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  · rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have hmem : bmem bs1 0 = true := by rw [hbs1m]; simp
    simpa using congrArg Result.ok hmem

/-- The atom-bound sweep of `check_program_globals` (every BIF atom below the table size):
the fixture has no BIF call, so every row passes. -/
private theorem intBranchUnbox_atoms_below :
    opt.wf.check_program_globals_loop2 intBranchUnboxProg.functions
      intBranchUnboxProg.atom_table.len 0#usize = ok (.Ok ()) := by
  have h0 : opt.wf.block_atoms_below intBranchUnboxBlk0 3#usize = ok true := by
    simp only [opt.wf.block_atoms_below, intBranchUnboxBlk0, opt.wf.term_atoms_below, bind_ok,
      opt.wf.block_atoms_below_loop]
    rw [loop.eq_1]; simp only [opt.wf.block_atoms_below_loop.body, ↓reduceIte, k_vec_len3,
      show (0#usize < 3#usize) by decide, k_vec_idx0, opt.wf.instr_atoms_below, bind_ok,
      k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [opt.wf.block_atoms_below_loop.body, ↓reduceIte, k_vec_len3,
      show (1#usize < 3#usize) by decide, k_vec_idx1, opt.wf.instr_atoms_below, bind_ok,
      k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [opt.wf.block_atoms_below_loop.body, ↓reduceIte, k_vec_len3,
      show (2#usize < 3#usize) by decide, k_vec_idx2, opt.wf.instr_atoms_below, bind_ok,
      k_usize_add 2#usize 1#usize 3#usize rfl]
    rw [loop.eq_1]; simp only [opt.wf.block_atoms_below_loop.body, ↓reduceIte, k_vec_len3,
      show ¬ (3#usize < 3#usize) by decide, bind_ok]
  have h1 : opt.wf.block_atoms_below intBranchUnboxBlk1 3#usize = ok true := by
    simp only [opt.wf.block_atoms_below, intBranchUnboxBlk1, opt.wf.term_atoms_below, bind_ok,
      opt.wf.block_atoms_below_loop]
    rw [loop.eq_1]; simp only [opt.wf.block_atoms_below_loop.body, ↓reduceIte, k_vec_len4,
      show (0#usize < 4#usize) by decide, k_vec_idx0, opt.wf.instr_atoms_below, bind_ok,
      k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [opt.wf.block_atoms_below_loop.body, ↓reduceIte, k_vec_len4,
      show (1#usize < 4#usize) by decide, k_vec_idx1, opt.wf.instr_atoms_below, bind_ok,
      k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [opt.wf.block_atoms_below_loop.body, ↓reduceIte, k_vec_len4,
      show (2#usize < 4#usize) by decide, k_vec_idx2, opt.wf.instr_atoms_below, bind_ok,
      k_usize_add 2#usize 1#usize 3#usize rfl]
    rw [loop.eq_1]; simp only [opt.wf.block_atoms_below_loop.body, ↓reduceIte, k_vec_len4,
      show (3#usize < 4#usize) by decide, k_vec_idx3, opt.wf.instr_atoms_below, bind_ok,
      k_usize_add 3#usize 1#usize 4#usize rfl]
    rw [loop.eq_1]; simp only [opt.wf.block_atoms_below_loop.body, ↓reduceIte, k_vec_len4,
      show ¬ (4#usize < 4#usize) by decide, bind_ok]
  have h2 : opt.wf.block_atoms_below intBranchUnboxBlk2 3#usize = ok true := by
    simp only [opt.wf.block_atoms_below, intBranchUnboxBlk2, opt.wf.term_atoms_below, bind_ok,
      opt.wf.block_atoms_below_loop]
    rw [loop.eq_1]; simp only [opt.wf.block_atoms_below_loop.body, ↓reduceIte, k_vec_len0,
      show ¬ (0#usize < 0#usize) by decide, bind_ok]
  have hatoms : intBranchUnboxProg.atom_table.len = 3#usize := rfl
  have hfns : intBranchUnboxProg.functions.len = 1#usize := rfl
  have hfn0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      intBranchUnboxProg.functions 0#usize = ok intBranchUnboxFn := rfl
  have hblks : intBranchUnboxFn.blocks.len = 3#usize := rfl
  have hblk0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      intBranchUnboxFn.blocks 0#usize = ok intBranchUnboxBlk0 := rfl
  have hblk1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      intBranchUnboxFn.blocks 1#usize = ok intBranchUnboxBlk1 := rfl
  have hblk2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      intBranchUnboxFn.blocks 2#usize = ok intBranchUnboxBlk2 := rfl
  rw [hatoms]
  unfold opt.wf.check_program_globals_loop2
  rw [loop.eq_1]; simp only [opt.wf.check_program_globals_loop2.body, hfns,
    show (0#usize < 1#usize) by decide, ↓reduceIte, hfn0, bind_ok, opt.wf.function_atoms_below,
    opt.wf.function_atoms_below_loop]
  rw [loop.eq_1]; simp only [opt.wf.function_atoms_below_loop.body, ↓reduceIte, hblks,
    show (0#usize < 3#usize) by decide, hblk0, h0, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [opt.wf.function_atoms_below_loop.body, ↓reduceIte, hblks,
    show (1#usize < 3#usize) by decide, hblk1, h1, bind_ok, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [opt.wf.function_atoms_below_loop.body, ↓reduceIte, hblks,
    show (2#usize < 3#usize) by decide, hblk2, h2, bind_ok, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [opt.wf.function_atoms_below_loop.body, ↓reduceIte, hblks,
    show ¬ (3#usize < 3#usize) by decide, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [opt.wf.check_program_globals_loop2.body, hfns,
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]

set_option maxHeartbeats 800000 in
theorem intBranchUnbox_wf :
    opt.wf.check_program intBranchUnboxProg = ok (.Ok ()) := by
  obtain ⟨bsAt, hbsAt, hbsAt0⟩ := intBranchUnbox_address_taken
  have htryOk : ∀ {α : Type} (x : α),
      core.result.Result.Insts.CoreOpsTry.branch (E := CompileError) (core.result.Result.Ok x) =
        ok (core.ops.control_flow.ControlFlow.Continue x) := fun _ => rfl
  have hccBoxed : ssa.CallConv.Insts.CoreCmpPartialEqCallConv.eq .Boxed .Boxed = ok true := by
    unfold ssa.CallConv.Insts.CoreCmpPartialEqCallConv.eq ssa.CallConv.read_discriminant; simp
  have hps0_0 : opt.cfg.SegCfg.point_seg intBranchUnboxSegCfg 0#u32 0#u32 = ok 0#u32 := by
    unfold opt.cfg.SegCfg.point_seg opt.cfg.SegCfg.instr_seg
    simp only [intBranchUnboxSegCfg, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
      k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1,
      k_u32_sub 3#u32 0#u32 3#u32 rfl, show (0#u32 < 3#u32) by decide, ↓reduceIte,
      k_u32_add 0#u32 0#u32 0#u32 rfl]
  have hps0_1 : opt.cfg.SegCfg.point_seg intBranchUnboxSegCfg 0#u32 1#u32 = ok 0#u32 := by
    unfold opt.cfg.SegCfg.point_seg opt.cfg.SegCfg.instr_seg
    simp only [intBranchUnboxSegCfg, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
      k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1,
      k_u32_sub 3#u32 0#u32 3#u32 rfl, show (1#u32 < 3#u32) by decide, ↓reduceIte,
      k_u32_add 0#u32 1#u32 1#u32 rfl, k_cast_u32_usize 1#u32 1#usize rfl,
      k_u32_add 0#u32 0#u32 0#u32 rfl]
  have hps0_2 : opt.cfg.SegCfg.point_seg intBranchUnboxSegCfg 0#u32 2#u32 = ok 0#u32 := by
    unfold opt.cfg.SegCfg.point_seg opt.cfg.SegCfg.instr_seg
    simp only [intBranchUnboxSegCfg, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
      k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1,
      k_u32_sub 3#u32 0#u32 3#u32 rfl, show (2#u32 < 3#u32) by decide, ↓reduceIte,
      k_u32_add 0#u32 2#u32 2#u32 rfl, k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx2,
      k_u32_add 0#u32 0#u32 0#u32 rfl]
  have hps0_t : opt.cfg.SegCfg.point_seg intBranchUnboxSegCfg 0#u32 3#u32 = ok 0#u32 := by
    unfold opt.cfg.SegCfg.point_seg opt.cfg.SegCfg.last_seg
    simp only [intBranchUnboxSegCfg, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
      k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1,
      k_u32_sub 3#u32 0#u32 3#u32 rfl, show ¬ (3#u32 < 3#u32) by decide,
      show ¬ (3#u32 = 0#u32) by decide, ↓reduceIte, k_vec_len3, show (1#usize < 3#usize) by decide,
      k_u32_sub 1#u32 1#u32 0#u32 rfl]
  have hps1_0 : opt.cfg.SegCfg.point_seg intBranchUnboxSegCfg 1#u32 0#u32 = ok 1#u32 := by
    unfold opt.cfg.SegCfg.point_seg opt.cfg.SegCfg.instr_seg
    simp only [intBranchUnboxSegCfg, lift, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1,
      k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2,
      k_u32_sub 7#u32 3#u32 4#u32 rfl, show (0#u32 < 4#u32) by decide, ↓reduceIte,
      k_u32_add 3#u32 0#u32 3#u32 rfl, k_cast_u32_usize 3#u32 3#usize rfl, k_vec_idx3,
      k_u32_add 1#u32 0#u32 1#u32 rfl]
  have hps1_1 : opt.cfg.SegCfg.point_seg intBranchUnboxSegCfg 1#u32 1#u32 = ok 1#u32 := by
    unfold opt.cfg.SegCfg.point_seg opt.cfg.SegCfg.instr_seg
    simp only [intBranchUnboxSegCfg, lift, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1,
      k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2,
      k_u32_sub 7#u32 3#u32 4#u32 rfl, show (1#u32 < 4#u32) by decide, ↓reduceIte,
      k_u32_add 3#u32 1#u32 4#u32 rfl, k_cast_u32_usize 4#u32 4#usize rfl, k_vec_idx4_7,
      k_u32_add 1#u32 0#u32 1#u32 rfl]
  have hps1_2 : opt.cfg.SegCfg.point_seg intBranchUnboxSegCfg 1#u32 2#u32 = ok 2#u32 := by
    unfold opt.cfg.SegCfg.point_seg opt.cfg.SegCfg.instr_seg
    simp only [intBranchUnboxSegCfg, lift, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1,
      k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2,
      k_u32_sub 7#u32 3#u32 4#u32 rfl, show (2#u32 < 4#u32) by decide, ↓reduceIte,
      k_u32_add 3#u32 2#u32 5#u32 rfl, k_cast_u32_usize 5#u32 5#usize rfl, k_vec_idx5_7,
      k_u32_add 1#u32 1#u32 2#u32 rfl]
  have hps1_3 : opt.cfg.SegCfg.point_seg intBranchUnboxSegCfg 1#u32 3#u32 = ok 2#u32 := by
    unfold opt.cfg.SegCfg.point_seg opt.cfg.SegCfg.instr_seg
    simp only [intBranchUnboxSegCfg, lift, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1,
      k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2,
      k_u32_sub 7#u32 3#u32 4#u32 rfl, show (3#u32 < 4#u32) by decide, ↓reduceIte,
      k_u32_add 3#u32 3#u32 6#u32 rfl, k_cast_u32_usize 6#u32 6#usize rfl, k_vec_idx6_7,
      k_u32_add 1#u32 1#u32 2#u32 rfl]
  have hps1_t : opt.cfg.SegCfg.point_seg intBranchUnboxSegCfg 1#u32 4#u32 = ok 2#u32 := by
    unfold opt.cfg.SegCfg.point_seg opt.cfg.SegCfg.last_seg
    simp only [intBranchUnboxSegCfg, lift, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1,
      k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok, k_vec_idx2,
      k_u32_sub 7#u32 3#u32 4#u32 rfl, show ¬ (4#u32 < 4#u32) by decide,
      show ¬ (4#u32 = 0#u32) by decide, ↓reduceIte, k_vec_len3, show (2#usize < 3#usize) by decide,
      k_u32_sub 3#u32 1#u32 2#u32 rfl]
  have hdom0 : opt.cfg.SegCfg.available intBranchUnboxSegCfg intBranchUnboxFn (.Instr 0#u32 0#u32) 0#u32 2#u32 = ok true := by
    unfold opt.cfg.SegCfg.available opt.cfg.SegCfg.instr_seg; rw [hps0_2, bind_ok]
    simp only [intBranchUnboxFn, intBranchUnboxBlk0, intBranchUnboxSegCfg, lift,
      k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0, bind_ok, opt.ir.instr_side_exit,
      k_u32_add 0#u32 0#u32 0#u32 rfl, core.option.Option.is_some, Option.isSome_none,
      Bool.false_eq_true, show decide (0#u32 < 2#u32) = true by decide, ↓reduceIte]
  have hdom1 : opt.cfg.SegCfg.available intBranchUnboxSegCfg intBranchUnboxFn (.Instr 0#u32 1#u32) 0#u32 2#u32 = ok true := by
    unfold opt.cfg.SegCfg.available opt.cfg.SegCfg.instr_seg; rw [hps0_2, bind_ok]
    simp only [intBranchUnboxFn, intBranchUnboxBlk0, intBranchUnboxSegCfg, lift,
      k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl,
      k_vec_idx0, k_vec_idx1, bind_ok, opt.ir.instr_side_exit, k_u32_add 0#u32 1#u32 1#u32 rfl,
      k_u32_add 0#u32 0#u32 0#u32 rfl,
      core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
      show decide (1#u32 < 2#u32) = true by decide, ↓reduceIte]
  have hdom2t : opt.cfg.SegCfg.available intBranchUnboxSegCfg intBranchUnboxFn (.Instr 0#u32 2#u32) 0#u32 3#u32 = ok true := by
    unfold opt.cfg.SegCfg.available opt.cfg.SegCfg.instr_seg; rw [hps0_t, bind_ok]
    simp only [intBranchUnboxFn, intBranchUnboxBlk0, intBranchUnboxSegCfg, lift,
      k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 2#u32 2#usize rfl,
      k_vec_idx0, k_vec_idx2, bind_ok, opt.ir.instr_side_exit, k_u32_add 0#u32 2#u32 2#u32 rfl,
      k_u32_add 0#u32 0#u32 0#u32 rfl,
      core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
      show decide (2#u32 < 3#u32) = true by decide, ↓reduceIte]
  have hdom0t : opt.cfg.SegCfg.available intBranchUnboxSegCfg intBranchUnboxFn (.Instr 0#u32 0#u32) 0#u32 3#u32 = ok true := by
    unfold opt.cfg.SegCfg.available opt.cfg.SegCfg.instr_seg; rw [hps0_t, bind_ok]
    simp only [intBranchUnboxFn, intBranchUnboxBlk0, intBranchUnboxSegCfg, lift,
      k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0, bind_ok, opt.ir.instr_side_exit,
      k_u32_add 0#u32 0#u32 0#u32 rfl, core.option.Option.is_some, Option.isSome_none,
      Bool.false_eq_true, show decide (0#u32 < 3#u32) = true by decide, ↓reduceIte]
  have hdom3_0 : opt.cfg.SegCfg.available intBranchUnboxSegCfg intBranchUnboxFn (.Param 1#u32 0#u32) 1#u32 0#u32 = ok true := by
    unfold opt.cfg.SegCfg.available; rw [hps1_0, bind_ok]; unfold opt.cfg.SegCfg.dominates
    simp only [intBranchUnboxSegCfg, lift, k_cast_u32_usize 1#u32 1#usize rfl,
      k_vec_idx1, bind_ok, k_cfg_none, show ¬ (1#u32 = 4294967295#u32) by decide, ↓reduceIte,
      show (1#u32 ≤ 1#u32) by decide, show decide (1#u32 ≤ 4#u32) = true by decide]
  have hdom4_1 : opt.cfg.SegCfg.available intBranchUnboxSegCfg intBranchUnboxFn (.Instr 1#u32 0#u32) 1#u32 1#u32 = ok true := by
    unfold opt.cfg.SegCfg.available opt.cfg.SegCfg.instr_seg; rw [hps1_1, bind_ok]
    simp only [intBranchUnboxFn, intBranchUnboxBlk1, intBranchUnboxSegCfg, lift,
      k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl,
      k_cast_u32_usize 3#u32 3#usize rfl, k_vec_idx1, k_vec_idx0, k_vec_idx3, bind_ok,
      opt.ir.instr_side_exit, k_u32_add 3#u32 0#u32 3#u32 rfl,
      k_u32_add 1#u32 0#u32 1#u32 rfl,
      core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
      show decide (0#u32 < 1#u32) = true by decide, ↓reduceIte]
  have hdom4_3 : opt.cfg.SegCfg.available intBranchUnboxSegCfg intBranchUnboxFn (.Instr 1#u32 0#u32) 1#u32 3#u32 = ok true := by
    unfold opt.cfg.SegCfg.available opt.cfg.SegCfg.instr_seg; rw [hps1_3, bind_ok]; unfold opt.cfg.SegCfg.dominates
    simp only [intBranchUnboxFn, intBranchUnboxBlk1, intBranchUnboxSegCfg,
      lift, k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl,
      k_cast_u32_usize 3#u32 3#usize rfl, k_cast_u32_usize 2#u32 2#usize rfl,
      k_vec_idx1, k_vec_idx0, k_vec_idx3, k_vec_idx2, bind_ok, opt.ir.instr_side_exit,
      k_u32_add 3#u32 0#u32 3#u32 rfl, k_u32_add 1#u32 0#u32 1#u32 rfl,
      core.option.Option.is_some, Option.isSome_none,
      Bool.false_eq_true, show ¬ (1#u32 = 2#u32) by decide, k_cfg_none,
      show ¬ (1#u32 = 4294967295#u32) by decide, show ¬ (2#u32 = 4294967295#u32) by decide,
      ↓reduceIte, show (1#u32 ≤ 2#u32) by decide, show decide (2#u32 ≤ 4#u32) = true by decide]
  have hdom6_3 : opt.cfg.SegCfg.available intBranchUnboxSegCfg intBranchUnboxFn (.Instr 1#u32 2#u32) 1#u32 3#u32 = ok true := by
    unfold opt.cfg.SegCfg.available opt.cfg.SegCfg.instr_seg; rw [hps1_3, bind_ok]
    simp only [intBranchUnboxFn, intBranchUnboxBlk1, intBranchUnboxSegCfg, lift,
      k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 2#u32 2#usize rfl,
      k_cast_u32_usize 5#u32 5#usize rfl, k_vec_idx1, k_vec_idx2, k_vec_idx5_7, bind_ok,
      opt.ir.instr_side_exit, k_u32_add 3#u32 2#u32 5#u32 rfl,
      k_u32_add 1#u32 1#u32 2#u32 rfl,
      core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
      show decide (2#u32 < 3#u32) = true by decide, ↓reduceIte]
  have hdom7t : opt.cfg.SegCfg.available intBranchUnboxSegCfg intBranchUnboxFn (.Instr 1#u32 3#u32) 1#u32 4#u32 = ok true := by
    unfold opt.cfg.SegCfg.available opt.cfg.SegCfg.instr_seg; rw [hps1_t, bind_ok]
    simp only [intBranchUnboxFn, intBranchUnboxBlk1, intBranchUnboxSegCfg, lift,
      k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 3#u32 3#usize rfl,
      k_cast_u32_usize 6#u32 6#usize rfl, k_vec_idx1, k_vec_idx3, k_vec_idx6_7, bind_ok,
      opt.ir.instr_side_exit, k_u32_add 3#u32 3#u32 6#u32 rfl,
      k_u32_add 1#u32 1#u32 2#u32 rfl,
      core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
      show decide (3#u32 < 4#u32) = true by decide, ↓reduceIte]
  have hfnId : intBranchUnboxFn.id = 0#u32 := rfl
  have hfnValTypesLen : intBranchUnboxFn.val_types.len = 8#usize := rfl
  have hprogFnsLen : intBranchUnboxProg.functions.len = 1#usize := rfl
  have hprogFns0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) intBranchUnboxProg.functions 0#usize = ok intBranchUnboxFn := rfl
  have hcheck : opt.wf.check_function intBranchUnboxProg 0#usize =
      ok (core.result.Result.Ok ()) := by
    unfold opt.wf.check_function
    simp only [hprogFns0, bind_ok, hfnId, lift, k_cast_usize_u32 0#usize 0#u32 rfl,
      show ((0#u32 : U32) != 0#u32) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [intBranchUnbox_check_entry_structure, bind_ok]
    rw [intBranchUnbox_check_blocks, bind_ok]
    simp only [htryOk]
    rw [intBranchUnbox_def_sites, bind_ok]
    simp only [intBranchUnboxDefs, bind_ok, k_vec_len8_wf, hfnValTypesLen,
      show ((8#usize : Usize) != 8#usize) = false by decide,
      Bool.false_eq_true, ↓reduceIte, opt.wf.check_function_loop0]
    have hdsNeMulti_instr : ∀ b i,
        core.cmp.PartialEq.ne.trait_default opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite
          (.Instr b i) .Multi = ok true := by
      intro b i
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
        opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq
        opt.cfg.DefSite.read_discriminant
      simp
    have hdsNeMulti_param : ∀ b i,
        core.cmp.PartialEq.ne.trait_default opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite
          (.Param b i) .Multi = ok true := by
      intro b i
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
        opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq
        opt.cfg.DefSite.read_discriminant
      simp
    -- check_function_loop0: 8 non-Multi defs
    rw [loop.eq_1]; simp only [opt.wf.check_function_loop0.body, k_vec_len8_wf,
      show (0#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, hdsNeMulti_instr,
      k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show (1#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
      hdsNeMulti_instr, k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [show (2#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
      hdsNeMulti_instr, k_usize_add 2#usize 1#usize 3#usize rfl]
    rw [loop.eq_1]; simp only [show (3#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
      hdsNeMulti_param, k_usize_add 3#usize 1#usize 4#usize rfl]
    rw [loop.eq_1]; simp only [show (4#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx4_8, bind_ok,
      hdsNeMulti_instr, k_usize_add 4#usize 1#usize 5#usize rfl]
    rw [loop.eq_1]; simp only [show (5#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx5_8, bind_ok,
      hdsNeMulti_instr, k_usize_add 5#usize 1#usize 6#usize rfl]
    rw [loop.eq_1]; simp only [show (6#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx6_8, bind_ok,
      hdsNeMulti_instr, k_usize_add 6#usize 1#usize 7#usize rfl]
    rw [loop.eq_1]; simp only [show (7#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx7_8, bind_ok,
      hdsNeMulti_instr, k_usize_add 7#usize 1#usize 8#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (8#usize < 8#usize) by decide, ↓reduceIte, bind_ok]
    rw [intBranchUnbox_build_seg, bind_ok]
    -- check_function_loop1: block_dominance on 3 blocks
    have hdomNoneEq : opt.wf.DominanceIssue.Insts.CoreCmpPartialEqDominanceIssue.eq .None .None = ok true := by
      unfold opt.wf.DominanceIssue.Insts.CoreCmpPartialEqDominanceIssue.eq opt.wf.DominanceIssue.read_discriminant; simp
    have hreach0 : opt.cfg.SegCfg.block_reachable intBranchUnboxSegCfg 0#usize = ok true := by
      unfold opt.cfg.SegCfg.block_reachable intBranchUnboxSegCfg
      simp only [k_vec_len3, show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
        k_cast_u32_usize 0#u32 0#usize rfl, k_cfg_none, show ((0#u32 : U32) != 4294967295#u32) = true by decide]
    have hreach1 : opt.cfg.SegCfg.block_reachable intBranchUnboxSegCfg 1#usize = ok true := by
      unfold opt.cfg.SegCfg.block_reachable intBranchUnboxSegCfg
      simp only [k_vec_len3, show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, lift,
        k_cast_u32_usize 1#u32 1#usize rfl, k_cfg_none, show ((1#u32 : U32) != 4294967295#u32) = true by decide]
    have hreach2 : opt.cfg.SegCfg.block_reachable intBranchUnboxSegCfg 2#usize = ok true := by
      unfold opt.cfg.SegCfg.block_reachable intBranchUnboxSegCfg
      simp only [k_vec_len3, show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok, lift,
        k_cast_u32_usize 3#u32 3#usize rfl, k_vec_idx3, k_cfg_none, show ((5#u32 : U32) != 4294967295#u32) = true by decide]
    have hblksLen : intBranchUnboxFn.blocks.len = 3#usize := rfl
    have hblks0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        intBranchUnboxFn.blocks 0#usize = ok intBranchUnboxBlk0 := rfl
    have hblks1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        intBranchUnboxFn.blocks 1#usize = ok intBranchUnboxBlk1 := rfl
    have hblks2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        intBranchUnboxFn.blocks 2#usize = ok intBranchUnboxBlk2 := rfl
    unfold opt.wf.check_function_loop1
    -- blk 0
    rw [loop.eq_1]; simp only [opt.wf.check_function_loop1.body, hblksLen,
      show (0#usize < 3#usize) by decide, ↓reduceIte, hdomNoneEq, bind_ok, k_vec_deref,
      opt.wf.block_dominance, hreach0, hblks0, intBranchUnboxBlk0, opt.wf.block_dominance_loop]
    rw [loop.eq_1]; simp only [opt.wf.block_dominance_loop.body, k_vec_len3,
      show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
      opt.ir.instr_uses, alloc.vec.Vec.clear, k_vec_new, k_vec_deref, lift,
      k_cast_usize_u32 0#usize 0#u32 rfl, opt.wf.all_dominated, opt.wf.all_dominated_loop]
    rw [loop.eq_1]; simp only [opt.wf.all_dominated_loop.body, k_slice_len0,
      show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
      k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
      k_vec_deref, k_cast_usize_u32 1#usize 1#u32 rfl]
    rw [loop.eq_1]; simp only [k_slice_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
      bind_ok, k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
      k_vec_push0, k_vec_push1, k_vec_deref, k_cast_usize_u32 2#usize 2#u32 rfl]
    have hfnEta : ({
      id := 0#u32
      mod_atom := intBranchUnboxFn.mod_atom
      fun_atom := intBranchUnboxFn.fun_atom
      arity := intBranchUnboxFn.arity
      conv := intBranchUnboxFn.conv
      param_types := intBranchUnboxFn.param_types
      ret_types := intBranchUnboxFn.ret_types
      blocks := intBranchUnboxFn.blocks
      val_types := intBranchUnboxFn.val_types
    } : ssa.SsaFunction) = intBranchUnboxFn := rfl
    rw [loop.eq_1]; simp only [k_slice_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
      k_slice_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_slice_len8_wf,
      show ¬ (0#usize ≥ 8#usize) by decide, hfnEta, hdom0, k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok,
      lift, k_cast_u32_usize 1#u32 1#usize rfl, show ¬ (1#usize ≥ 8#usize) by decide, hfnEta, hdom1,
      k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
      k_usize_add 2#usize 1#usize 3#usize rfl]
    have hpushAll0 : ∀ (out : alloc.vec.Vec ssa.ValId) (h : ([] : List ssa.ValId).length ≤ Usize.max),
        opt.ir.push_all out (Slice.from ([] : List ssa.ValId) h) = ok out := by
      intro out h
      unfold opt.ir.push_all opt.ir.push_all_loop
      rw [loop.eq_1]; simp only [opt.ir.push_all_loop.body, k_slice_len0,
        show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]
    have hpushAll1_0 : ∀ (x : ssa.ValId) (h : [x].length ≤ Usize.max),
        opt.ir.push_all (alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)) (Slice.from [x] h) =
        ok (alloc.vec.Vec.from [x] (by scalar_tac)) := by
      intro x h
      unfold opt.ir.push_all opt.ir.push_all_loop
      rw [loop.eq_1]; simp only [opt.ir.push_all_loop.body, k_slice_len1,
        show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, k_vec_push0,
        k_usize_add 0#usize 1#usize 1#usize rfl]
      rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
    have hpushAll1_1 : ∀ (a x : ssa.ValId) (h : [x].length ≤ Usize.max),
        opt.ir.push_all (alloc.vec.Vec.from [a] (by scalar_tac)) (Slice.from [x] h) =
        ok (alloc.vec.Vec.from [a, x] (by scalar_tac)) := by
      intro a x h
      unfold opt.ir.push_all opt.ir.push_all_loop
      rw [loop.eq_1]; simp only [opt.ir.push_all_loop.body, k_slice_len1,
        show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, k_vec_push1,
        k_usize_add 0#usize 1#usize 1#usize rfl]
      rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
    rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok,
      k_prod_cases, opt.ir.term_uses, k_vec_push0, k_vec_push1, k_vec_deref, hpushAll1_1, hpushAll0,
      k_vec_len3, lift, k_cast_usize_u32 0#usize 0#u32 rfl, k_cast_usize_u32 3#usize 3#u32 rfl]
    rw [loop.eq_1]; simp only [k_slice_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
      k_slice_idx0, bind_ok, lift, k_cast_u32_usize 2#u32 2#usize rfl, show ¬ (2#usize ≥ 8#usize) by decide,
      k_slice_idx2, hdom2t, k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok,
      lift, k_cast_u32_usize 0#u32 0#usize rfl, show ¬ (0#usize ≥ 8#usize) by decide, k_slice_idx0,
      hdom0t, k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
      k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
    -- blk 1
    rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, hdomNoneEq, bind_ok,
      hreach1, hblks1, intBranchUnboxBlk1]
    rw [loop.eq_1]; simp only [k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte,
      k_vec_idx0, bind_ok, k_vec_push0, k_vec_deref, lift, k_cast_usize_u32 1#usize 1#u32 rfl,
      k_cast_usize_u32 0#usize 0#u32 rfl]
    rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
      k_slice_idx0, bind_ok, lift, k_cast_u32_usize 3#u32 3#usize rfl, show ¬ (3#usize ≥ 8#usize) by decide,
      k_slice_idx3, hfnEta, hdom3_0, k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
      k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
      k_vec_push0, k_vec_deref, lift, k_cast_usize_u32 1#usize 1#u32 rfl]
    rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
      k_slice_idx0, bind_ok, lift, k_cast_u32_usize 4#u32 4#usize rfl, show ¬ (4#usize ≥ 8#usize) by decide,
      k_slice_idx4, hfnEta, hdom4_1, k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
      k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
      k_vec_deref, lift, k_cast_usize_u32 2#usize 2#u32 rfl]
    rw [loop.eq_1]; simp only [k_slice_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
      bind_ok, k_usize_add 2#usize 1#usize 3#usize rfl]
    rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
      k_vec_push0, k_vec_push1, k_vec_deref, lift, k_cast_usize_u32 3#usize 3#u32 rfl]
    rw [loop.eq_1]; simp only [k_slice_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
      k_slice_idx0, bind_ok, lift, k_cast_u32_usize 4#u32 4#usize rfl, show ¬ (4#usize ≥ 8#usize) by decide,
      k_slice_idx4, hfnEta, hdom4_3, k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok,
      lift, k_cast_u32_usize 6#u32 6#usize rfl, show ¬ (6#usize ≥ 8#usize) by decide, k_slice_idx6,
      hfnEta, hdom6_3, k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
      k_usize_add 3#usize 1#usize 4#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok,
      k_prod_cases, k_vec_push0, k_vec_deref, hpushAll1_0, k_vec_len4, lift,
      k_cast_usize_u32 1#usize 1#u32 rfl, k_cast_usize_u32 4#usize 4#u32 rfl]
    rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
      k_slice_idx0, bind_ok, lift, k_cast_u32_usize 7#u32 7#usize rfl, show ¬ (7#usize ≥ 8#usize) by decide,
      k_slice_idx7, hdom7t, k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
      k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
    -- blk 2
    rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, hdomNoneEq, bind_ok,
      hreach2, hblks2, intBranchUnboxBlk2]
    rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
      bind_ok, k_prod_cases, k_vec_deref, lift, k_cast_usize_u32 2#usize 2#u32 rfl,
      k_cast_usize_u32 0#usize 0#u32 rfl]
    rw [loop.eq_1]; simp only [k_slice_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
      bind_ok, k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
    -- check_bs_ctx_no_escape
    unfold opt.wf.check_bs_ctx_no_escape
    rw [intBranchUnbox_has_bs_start_match, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, htryOk]
    rfl
  unfold opt.wf.check_program opt.wf.check_program_loop
  rw [loop.eq_1]; simp only [opt.wf.check_program_loop.body, hprogFnsLen,
    show (0#usize < 1#usize) by decide, ↓reduceIte, hcheck, bind_ok, htryOk,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- loop end -> check_program_globals
  have hfnConv : intBranchUnboxFn.conv = .Boxed := rfl
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    opt.wf.check_program_globals, hbsAt, opt.wf.check_program_globals_loop0]
  rw [loop.eq_1]; simp only [opt.wf.check_program_globals_loop0.body, hprogFnsLen,
    show (0#usize < 1#usize) by decide, ↓reduceIte, hbsAt0, bind_ok, hprogFns0, hfnConv, hccBoxed,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, opt.wf.check_program_globals_loop1]
  have hprogExpLen : intBranchUnboxProg.exports.len = 1#usize := rfl
  have hprogExp0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U32 × U32 × U32 × U32))
      intBranchUnboxProg.exports 0#usize = ok (1#u32, 2#u32, 0#u32, 0#u32) := rfl
  rw [loop.eq_1]; simp only [opt.wf.check_program_globals_loop1.body, hprogExpLen,
    show (0#usize < 1#usize) by decide, ↓reduceIte, hprogExp0, bind_ok, k_prod_cases,
    opt.wf.boxed_export, lift, k_cast_u32_usize 0#u32 0#usize rfl, hprogFnsLen,
    hprogFns0, hfnConv, hccBoxed, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    intBranchUnbox_atoms_below]

/-! ### 3. `FactReadScope.IndexBounds intBranchUnboxProg` -/

theorem intBranchUnbox_indexBounds :
    FactReadScope.IndexBounds intBranchUnboxProg where
  functions := by simp [intBranchUnboxProg]; scalar_tac
  instructions := by
    intro f hf
    simp [intBranchUnboxProg] at hf; subst hf
    simp [instructionCount, intBranchUnboxFn, intBranchUnboxBlk0, intBranchUnboxBlk1, intBranchUnboxBlk2]
  edges := by
    intro f hf _cfg _hcfg g hg
    simp [intBranchUnboxProg] at hf; subst hf
    rw [intBranchUnbox_build_segments] at hg
    cases Result.ok_injective hg
    change 4 < 2 ^ 32
    decide

end BeamcProofs.Opt.Extracted.UnboxScalar
