/-
  Front A-25 End-to-End Branch-Refinement + Narrow-Unbox Production Stage Witness
  (`0 native_decide`, `0 cbv`, `0 sorry`):

  Completes the pure-Lean kernel witness for `intBranchUnboxProg` (defined in
  `UnboxIntsBranchWitness`, verified in `UnboxIntsBranchVerify`, and proved structurally
  well-formed in `UnboxIntsBranchWf`):
  1. `intBranchUnbox_check_function` — production `opt.facts.check_function` accepting
     `intBranchUnboxProg` with nontrivial `opt.facts.refine_edge` interval narrowing
     (`SmallInt 0 20` → `SmallInt 0 9` across `Branch 2 blk1([0]) blk2([])`), `BoxI64`
     forwarding, narrow-interval `UnboxI64` forwarding (`SmallInt 0 9`), and `Add` interval
     transfer (`[0, 9] + [1, 1] = [1, 10]`);
  2. `intBranchUnbox_facts_check` — full production `opt.facts.check intBranchUnboxProg intBranchUnboxWitness = ok intBranchUnboxFacts`;
  3. `intBranchUnbox_runtimeReplayInputs` — `FactSoundness.RuntimeReplayInputs` for any
     runtime satisfying `contract`;
  4. `intBranchUnbox_productionOptStage_verified` — full `ProductionOptStage` instantiation
     through the upgraded `ProductionOptStage.ofUnboxIntsVerified` with ZERO `hbranchUnref`
     and ZERO `hi64*` residual premises.
-/
import BeamcProofs.Opt.Extracted.UnboxIntsBranchWf

set_option linter.unusedSimpArgs false

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa BeamcProofs.Spec.FullMachine
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcProofs.Opt.Extracted.KernelEval
open BeamcProofs.Opt.Extracted.Unbox (allInstrOperands allTermOperands)
open BeamcCore.Opt.InterfProofs (bmem)

private def noExtBranch : Exports := fun _ _ _ => .undefined

/-! ### 1. Small kernel evaluation helpers -/

private theorem k_slice_len3_st {α : Type} (a b c : α)
    (h : [a, b, c].length ≤ Usize.max) :
    Slice.len (Slice.from [a, b, c] h) = 3#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem k_slice_len8_st {α : Type} (a b c d e f g x : α)
    (h : [a, b, c, d, e, f, g, x].length ≤ Usize.max) :
    Slice.len (Slice.from [a, b, c, d, e, f, g, x] h) = 8#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem k_vec_len8_st {α : Type} (a b c d e f g x : α)
    (h : [a, b, c, d, e, f, g, x].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a, b, c, d, e, f, g, x] h) = 8#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem k_slice_idx4_st {α : Type} (a b c d e : α) (l : List α)
    (h : (a :: b :: c :: d :: e :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a :: b :: c :: d :: e :: l) h) 4#usize = ok e :=
  k_slice_idx (a :: b :: c :: d :: e :: l) h 4#usize 4 rfl (by simp)

private theorem k_slice_idx5_st {α : Type} (a b c d e f : α) (l : List α)
    (h : (a :: b :: c :: d :: e :: f :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a :: b :: c :: d :: e :: f :: l) h) 5#usize = ok f :=
  k_slice_idx (a :: b :: c :: d :: e :: f :: l) h 5#usize 5 rfl (by simp)

private theorem k_slice_idx6_st {α : Type} (a b c d e f g : α) (l : List α)
    (h : (a :: b :: c :: d :: e :: f :: g :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a :: b :: c :: d :: e :: f :: g :: l) h) 6#usize = ok g :=
  k_slice_idx (a :: b :: c :: d :: e :: f :: g :: l) h 6#usize 6 rfl (by simp)

private theorem k_slice_idx7_st {α : Type} (a b c d e f g x : α) (l : List α)
    (h : (a :: b :: c :: d :: e :: f :: g :: x :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a :: b :: c :: d :: e :: f :: g :: x :: l) h) 7#usize = ok x :=
  k_slice_idx (a :: b :: c :: d :: e :: f :: g :: x :: l) h 7#usize 7 rfl (by simp)

private theorem k_vec_idx4_st {α : Type} (a b c d e : α) (l : List α)
    (h : (a :: b :: c :: d :: e :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: c :: d :: e :: l) h) 4#usize = ok e :=
  k_vec_idx (a :: b :: c :: d :: e :: l) h 4#usize 4 rfl (by simp)

private theorem k_vec_idx5_st {α : Type} (a b c d e f : α) (l : List α)
    (h : (a :: b :: c :: d :: e :: f :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: c :: d :: e :: f :: l) h) 5#usize = ok f :=
  k_vec_idx (a :: b :: c :: d :: e :: f :: l) h 5#usize 5 rfl (by simp)

private theorem k_vec_idx6_st {α : Type} (a b c d e f g : α) (l : List α)
    (h : (a :: b :: c :: d :: e :: f :: g :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: c :: d :: e :: f :: g :: l) h) 6#usize = ok g :=
  k_vec_idx (a :: b :: c :: d :: e :: f :: g :: l) h 6#usize 6 rfl (by simp)

private theorem k_vec_idx7_st {α : Type} (a b c d e f g x : α) (l : List α)
    (h : (a :: b :: c :: d :: e :: f :: g :: x :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: c :: d :: e :: f :: g :: x :: l) h) 7#usize = ok x :=
  k_vec_idx (a :: b :: c :: d :: e :: f :: g :: x :: l) h 7#usize 7 rfl (by simp)

private theorem k_bs_new1 :
    opt.util.BitSet.new 1#usize = ok { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) } := by
  have hdiv : core.num.Usize.div_ceil 1#usize 64#usize = ok 1#usize := rfl
  unfold opt.util.BitSet.new
  simp only [hdiv, bind_ok, k_vec_resize1 core.clone.CloneU64 0#u64 rfl]

private theorem k_bs_new3 :
    opt.util.BitSet.new 3#usize = ok { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) } := by
  have hdiv : core.num.Usize.div_ceil 3#usize 64#usize = ok 1#usize := rfl
  unfold opt.util.BitSet.new
  simp only [hdiv, bind_ok, k_vec_resize1 core.clone.CloneU64 0#u64 rfl]

private theorem k_bs_contains (w : U64) (i : Usize) (b : Bool)
    (hb : bmem { words := alloc.vec.Vec.from [w] (by scalar_tac) } i.val = b) :
    opt.util.BitSet.contains { words := alloc.vec.Vec.from [w] (by scalar_tac) } i = ok b := by
  rw [BeamcCore.Opt.InterfProofs.contains_eq, hb]

private theorem k_bs_insert_0_0 :
    opt.util.BitSet.insert { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) } 0#usize =
      ok (true, { words := alloc.vec.Vec.from [1#u64] (by scalar_tac) }) := by
  have hdiv : (0#usize / 64#usize : Result Usize) = ok 0#usize := rfl
  have hrem : (0#usize % 64#usize : Result Usize) = ok 0#usize := rfl
  have hsh : (1#u64 <<< 0#usize : Result U64) = ok 1#u64 := rfl
  unfold opt.util.BitSet.insert
  simp only [hdiv, hrem, hsh, bind_ok, k_vec_len1, show ¬ (0#usize ≥ 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, lift, k_vec_idx_mut0, k_prod_cases,
    show (0#u64 ||| 1#u64) = 1#u64 from rfl, show decide (0#u64 &&& 1#u64 = 0#u64) = true by decide]

private theorem k_bs_insert_1_1 :
    opt.util.BitSet.insert { words := alloc.vec.Vec.from [1#u64] (by scalar_tac) } 1#usize =
      ok (true, { words := alloc.vec.Vec.from [3#u64] (by scalar_tac) }) := by
  have hdiv : (1#usize / 64#usize : Result Usize) = ok 0#usize := rfl
  have hrem : (1#usize % 64#usize : Result Usize) = ok 1#usize := rfl
  have hsh : (1#u64 <<< 1#usize : Result U64) = ok 2#u64 := rfl
  unfold opt.util.BitSet.insert
  simp only [hdiv, hrem, hsh, bind_ok, k_vec_len1, show ¬ (0#usize ≥ 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, lift, k_vec_idx_mut0, k_prod_cases,
    show (1#u64 ||| 2#u64) = 3#u64 from rfl, show decide (1#u64 &&& 2#u64 = 0#u64) = true by decide]

private theorem k_bs_insert_3_2 :
    opt.util.BitSet.insert { words := alloc.vec.Vec.from [3#u64] (by scalar_tac) } 2#usize =
      ok (true, { words := alloc.vec.Vec.from [7#u64] (by scalar_tac) }) := by
  have hdiv : (2#usize / 64#usize : Result Usize) = ok 0#usize := rfl
  have hrem : (2#usize % 64#usize : Result Usize) = ok 2#usize := rfl
  have hsh : (1#u64 <<< 2#usize : Result U64) = ok 4#u64 := rfl
  unfold opt.util.BitSet.insert
  simp only [hdiv, hrem, hsh, bind_ok, k_vec_len1, show ¬ (0#usize ≥ 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, lift, k_vec_idx_mut0, k_prod_cases,
    show (3#u64 ||| 4#u64) = 7#u64 from rfl, show decide (3#u64 &&& 4#u64 = 0#u64) = true by decide]

private theorem k_bs_insert_7_2 :
    opt.util.BitSet.insert { words := alloc.vec.Vec.from [7#u64] (by scalar_tac) } 2#usize =
      ok (false, { words := alloc.vec.Vec.from [7#u64] (by scalar_tac) }) := by
  have hdiv : (2#usize / 64#usize : Result Usize) = ok 0#usize := rfl
  have hrem : (2#usize % 64#usize : Result Usize) = ok 2#usize := rfl
  have hsh : (1#u64 <<< 2#usize : Result U64) = ok 4#u64 := rfl
  unfold opt.util.BitSet.insert
  simp only [hdiv, hrem, hsh, bind_ok, k_vec_len1, show ¬ (0#usize ≥ 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, lift, k_vec_idx_mut0, k_prod_cases,
    show (7#u64 ||| 4#u64) = 7#u64 from rfl, show decide (7#u64 &&& 4#u64 = 0#u64) = false by decide]

private theorem k_bs_clear_1_0 :
    opt.util.BitSet.clear_bit { words := alloc.vec.Vec.from [1#u64] (by scalar_tac) } 0#usize =
      ok { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) } := by
  have hdiv : (0#usize / 64#usize : Result Usize) = ok 0#usize := rfl
  have hrem : (0#usize % 64#usize : Result Usize) = ok 0#usize := rfl
  have hsh : (1#u64 <<< 0#usize : Result U64) = ok 1#u64 := rfl
  unfold opt.util.BitSet.clear_bit
  simp only [hdiv, hrem, hsh, bind_ok, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx_mut0, k_prod_cases, lift, show (1#u64 &&& ~~~1#u64) = 0#u64 from rfl]

private theorem k_arith_fact_0_9_1_1 :
    opt.facts.arith_fact 0#u8 (.SmallInt 0#i64 9#i64) (.SmallInt 1#i64 1#i64) false =
      ok (.SmallInt 1#i64 10#i64) := by
  obtain ⟨m, hm, hmVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp BeamcCore.Opt.FactsProofs.fix_min_spec
  obtain ⟨M, hM, hMVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp BeamcCore.Opt.FactsProofs.fix_max_spec
  unfold opt.facts.arith_fact opt.facts.arith_proven_small opt.facts.arith_interval
    opt.facts.int_range opt.facts.small
  have hadd1 : I64.checked_add 0#i64 1#i64 = some 1#i64 := by decide
  have hadd2 : I64.checked_add 9#i64 1#i64 = some 10#i64 := by decide
  simp [bind_ok, lift, hadd1, hadd2, hm, hM, hmVal, hMVal]

private theorem k_stack_new_u32_st :
    opt.util.Stack.new core.marker.CopyU32 =
      ok { items := alloc.vec.Vec.from ([] : List U32) (by scalar_tac), len := 0#usize } := by
  unfold opt.util.Stack.new; simp [k_vec_new]

private theorem k_stack_push0_u32_st (x : U32) :
    opt.util.Stack.push core.marker.CopyU32
      { items := alloc.vec.Vec.from ([] : List U32) (by scalar_tac), len := 0#usize } x =
      ok { items := alloc.vec.Vec.from [x] (by scalar_tac), len := 1#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_vec_push0, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl]

private theorem k_stack_push1_u32_st (a x : U32) :
    opt.util.Stack.push core.marker.CopyU32
      { items := alloc.vec.Vec.from [a] (by scalar_tac), len := 1#usize } x =
      ok { items := alloc.vec.Vec.from [a, x] (by scalar_tac), len := 2#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len1, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, k_vec_push1, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]

private theorem k_stack_push_overwrite_0_st (a x : U32) :
    opt.util.Stack.push core.marker.CopyU32
      { items := alloc.vec.Vec.from [a] (by scalar_tac), len := 0#usize } x =
      ok { items := alloc.vec.Vec.from [x] (by scalar_tac), len := 1#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx_mut0,
    bind_ok, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]

private theorem k_stack_take1_u32_st (a : U32) (l : List U32)
    (h : (a :: l).length ≤ Usize.max) :
    opt.util.Stack.take core.marker.CopyU32
      { items := alloc.vec.Vec.from (a :: l) h, len := 1#usize } =
      ok (a, { items := alloc.vec.Vec.from (a :: l) h, len := 0#usize }) := by
  unfold opt.util.Stack.take
  simp only [k_usize_sub 1#usize 1#usize 0#usize rfl, bind_ok, k_vec_idx0]

private theorem k_stack_take2_u32_st (a b : U32) (l : List U32)
    (h : (a :: b :: l).length ≤ Usize.max) :
    opt.util.Stack.take core.marker.CopyU32
      { items := alloc.vec.Vec.from (a :: b :: l) h, len := 2#usize } =
      ok (b, { items := alloc.vec.Vec.from (a :: b :: l) h, len := 1#usize }) := by
  unfold opt.util.Stack.take
  simp only [k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1]

private theorem intBranchUnbox_refine_arm_then :
    opt.facts.refine_arm intBranchUnboxFn intBranchUnboxDefs.deref
      intBranchUnboxValFacts.deref intBranchUnboxBlk0.term opt.ir.ARM_THEN =
      ok intBranchUnboxRefineThen := by
  unfold opt.facts.refine_arm intBranchUnboxBlk0 opt.ir.ARM_THEN
  simp only [decide_true]
  exact intBranchUnbox_refine_then

private theorem intBranchUnbox_refine_arm_else :
    opt.facts.refine_arm intBranchUnboxFn intBranchUnboxDefs.deref
      intBranchUnboxValFacts.deref intBranchUnboxBlk0.term opt.ir.ARM_ELSE =
      ok intBranchUnboxRefineElse := by
  unfold opt.facts.refine_arm intBranchUnboxBlk0 opt.ir.ARM_ELSE opt.ir.ARM_THEN
  simp only [show ¬ (1#u32 = 0#u32) by decide, decide_false]
  exact intBranchUnbox_refine_else

private theorem intBranchUnbox_edge_arg_0_then :
    opt.facts.edge_arg_fact intBranchUnboxRefineThen intBranchUnboxValFacts.deref 0#u32 =
      ok (.SmallInt 0#i64 9#i64) := by
  unfold opt.facts.edge_arg_fact opt.facts.edge_arg_fact_loop opt.facts.get
    intBranchUnboxRefineThen intBranchUnboxValFacts
  simp only [k_vec_deref, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_slice_len8_st,
    show (0#usize < 8#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok]
  rw [loop.eq_1]; simp only [opt.facts.edge_arg_fact_loop.body,
    show (0#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true,
    show Array.index_usize (Array.make 3#usize [2#u32, 0#u32, 1#u32] rfl) 0#usize = ok 2#u32 by rfl,
    bind_ok, ssa.ValId.Insts.CoreCmpPartialEqValId.eq,
    show decide (2#u32 = 0#u32) = false by decide, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true,
    show Array.index_usize (Array.make 3#usize [2#u32, 0#u32, 1#u32] rfl) 1#usize = ok 0#u32 by rfl,
    bind_ok, decide_true,
    show Array.index_usize (Array.make 3#usize [witness.ValFact.Atom abi.ATOM_TRUE, .SmallInt 0#i64 9#i64, .SmallInt 10#i64 10#i64] rfl) 1#usize = ok (.SmallInt 0#i64 9#i64) by rfl,
    k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]

/-! ### 2. `opt.facts.check_function` on `intBranchUnboxProg` -/

set_option maxHeartbeats 800000 in
theorem intBranchUnbox_check_function (bad : opt.facts.Marks) :
    opt.facts.check_function intBranchUnboxProg 0#usize intBranchUnboxDefs.deref
      intBranchUnboxFacts bad = ok (false, bad) := by
  have hacc0 : opt.util.BitSet.contains intBranchUnboxBit0 0#usize = ok true :=
    k_bs_contains 1#u64 0#usize true (by decide)
  have hexec0 : opt.util.BitSet.contains intBranchUnboxBit012 0#usize = ok true :=
    k_bs_contains 7#u64 0#usize true (by decide)
  have hexec1 : opt.util.BitSet.contains intBranchUnboxBit012 1#usize = ok true :=
    k_bs_contains 7#u64 1#usize true (by decide)
  have hexec2 : opt.util.BitSet.contains intBranchUnboxBit012 2#usize = ok true :=
    k_bs_contains 7#u64 2#usize true (by decide)
  have hrefThen := intBranchUnbox_refine_arm_then
  have hrefElse := intBranchUnbox_refine_arm_else
  have hedge0 := intBranchUnbox_edge_arg_0_then
  simp only [intBranchUnboxFn, intBranchUnboxValFacts, k_vec_deref, intBranchUnboxBlk0,
    intBranchUnboxBlk1] at hrefThen hrefElse
  simp only [intBranchUnboxValFacts, k_vec_deref] at hedge0
  unfold opt.facts.check_function opt.facts.check_function_loop
  simp only [intBranchUnboxProg, intBranchUnboxFacts, hacc0, bind_ok, ↓reduceIte,
    k_vec_idx0, intBranchUnboxFn, k_vec_len3]
  -- blk 0
  rw [loop.eq_1]; simp only [opt.facts.check_function_loop.body,
    show (0#usize < 3#usize) by decide, ↓reduceIte, opt.facts.check_block_at,
    k_vec_idx0, bind_ok, hexec0, opt.facts.check_block_facts,
    opt.facts.check_block_facts_loop, intBranchUnboxBlk0]
  -- blk 0 instr 0: ConstSmall 0 5 (5 ∈ [0, 20])
  rw [loop.eq_1]; simp only [opt.facts.check_block_facts_loop.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    opt.facts.check_instr_facts, opt.facts.transfer, k_vec_new, k_vec_push0,
    opt.ir.instr_defs, opt.facts.check_instr_facts_loop]
  rw [loop.eq_1]; simp only [opt.facts.check_instr_facts_loop.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, intBranchUnboxValFacts, k_vec_deref, opt.facts.get,
    k_slice_len8_st, show (0#usize < 8#usize) by decide, k_slice_idx0, opt.facts.leq,
    show (0#i64 ≤ 5#i64) by decide, show (5#i64 ≤ 20#i64) by decide, decide_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  simp only [k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true]
  -- blk 0 instr 1: ConstSmall 1 10 (10 ∈ [10, 10])
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 8#usize) by decide,
    k_slice_idx1, show (10#i64 ≤ 10#i64) by decide, decide_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  simp only [k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 0 instr 2: CmpLt 2 0 1 (Boolean ≤ Boolean)
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl,
    show (0#usize < 8#usize) by decide, show (1#usize < 8#usize) by decide,
    k_slice_idx0, k_slice_idx1, opt.facts.decide_lt, opt.facts.bool_fact, opt.facts.int_range,
    k_prod_cases, show ¬ (20#i64 < 10#i64) by decide, show ¬ (0#i64 ≥ 10#i64) by decide,
    show ¬ (2#u8 = 1#u8) by decide, show ¬ (2#u8 = 0#u8) by decide]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_cast_u32_usize 2#u32 2#usize rfl, show (2#usize < 8#usize) by decide,
    k_slice_idx2, k_usize_add 0#usize 1#usize 1#usize rfl]
  simp only [k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  -- blk 0 term: Branch 2 1 [0] 2 []
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, Bool.false_eq_true, hacc0, opt.facts.check_edges, opt.ir.term_arms,
    k_vec_push0, k_vec_push1, opt.facts.check_edges_loop]
  -- arm 0 (THEN -> blk 1, arg 0 narrowed to [0, 9] ≤ param 3 [0, 9])
  rw [loop.eq_1]; simp only [opt.facts.check_edges_loop.body, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases, hrefThen,
    show intBranchUnboxRefineThen.feasible = true from rfl, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, opt.facts.arm_edge_ok, opt.facts.edge_ok,
    k_vec_len3, show ¬ (1#usize ≥ 3#usize) by decide, k_vec_idx1, intBranchUnboxBlk1,
    k_vec_deref, k_vec_len1, k_slice_len1, decide_true, opt.facts.edge_ok_loop]
  rw [loop.eq_1]; simp only [opt.facts.edge_ok_loop.body, k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, hedge0,
    k_vec_idx0, opt.facts.get, lift, k_cast_u32_usize 3#u32 3#usize rfl, k_slice_len8_st,
    show (3#usize < 8#usize) by decide, k_slice_idx3, opt.facts.leq,
    show (0#i64 ≤ 0#i64) by decide, show (9#i64 ≤ 9#i64) by decide, decide_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- arm 1 (ELSE -> blk 2, empty args)
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_prod_cases, hrefElse, show intBranchUnboxRefineElse.feasible = true from rfl, lift,
    k_cast_u32_usize 2#u32 2#usize rfl]
  simp only [opt.ir.ARM_ELSE, opt.ir.ARM_THEN, show ¬ (2#u32 = 1#u32) by decide, ↓reduceIte,
    show ¬ (2#usize ≥ 3#usize) by decide, k_vec_idx2, bind_ok, intBranchUnboxBlk2, k_vec_deref,
    k_vec_len0, k_slice_len0, decide_true]
  rw [loop.eq_1]; simp only [k_slice_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, Bool.false_eq_true, opt.facts.check_term_facts, k_vec_idx0,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- blk 1
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    hexec1, intBranchUnboxBlk1]
  -- blk 1 instr 0: BoxI64 4 3 (forwards SmallInt 0 9)
  rw [loop.eq_1]; simp only [k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_cast_u32_usize 3#u32 3#usize rfl, show (3#usize < 8#usize) by decide,
    k_slice_idx3, opt.facts.int_range, core.option.Option.is_some, Option.isSome_some]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_cast_u32_usize 4#u32 4#usize rfl, show (4#usize < 8#usize) by decide,
    k_slice_idx4_st, show (0#i64 ≤ 0#i64) by decide, show (9#i64 ≤ 9#i64) by decide, decide_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  simp only [k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true]
  -- blk 1 instr 1: UnboxI64 5 4 2 (narrow SmallInt 0 9 forwarded!)
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 4#u32 4#usize rfl, show (4#usize < 8#usize) by decide, k_slice_idx4_st,
    Option.isSome_some]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_cast_u32_usize 5#u32 5#usize rfl, show (5#usize < 8#usize) by decide,
    k_slice_idx5_st, show (0#i64 ≤ 0#i64) by decide, show (9#i64 ≤ 9#i64) by decide, decide_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  simp only [k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 1 instr 2: ConstSmall 6 1
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_cast_u32_usize 6#u32 6#usize rfl, show (6#usize < 8#usize) by decide,
    k_slice_idx6_st, show (1#i64 ≤ 1#i64) by decide, decide_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  simp only [k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  -- blk 1 instr 3: Add 7 4 6 none ([0, 9] + [1, 1] = [1, 10])
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_cast_u32_usize 4#u32 4#usize rfl, k_cast_u32_usize 6#u32 6#usize rfl,
    show (4#usize < 8#usize) by decide, show (6#usize < 8#usize) by decide,
    k_slice_idx4_st, k_slice_idx6_st, Option.isSome_none, Bool.false_eq_true, k_arith_fact_0_9_1_1]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_cast_u32_usize 7#u32 7#usize rfl, show (7#usize < 8#usize) by decide,
    k_slice_idx7_st, show (1#i64 ≤ 1#i64) by decide, show (10#i64 ≤ 10#i64) by decide, decide_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  simp only [k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true, k_usize_add 3#usize 1#usize 4#usize rfl]
  -- blk 1 term: Return [7] (rets = [Any])
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, Bool.false_eq_true, hacc0, k_vec_idx0]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, Bool.false_eq_true, k_vec_idx0, opt.facts.check_term_facts_loop0]
  rw [loop.eq_1]; simp only [opt.facts.check_term_facts_loop0.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, opt.facts.get,
    k_vec_deref, lift, k_cast_u32_usize 7#u32 7#usize rfl, k_slice_len8_st,
    show (7#usize < 8#usize) by decide, k_slice_idx7_st, opt.facts.leq, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 2 (empty, Unreachable)
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    hexec2, intBranchUnboxBlk2]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, Bool.false_eq_true, hacc0, k_vec_idx0]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, Bool.false_eq_true, k_vec_idx0, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]

/-! ### 3. Full `opt.facts.check intBranchUnboxProg intBranchUnboxWitness = ok intBranchUnboxFacts` -/

private theorem intBranchUnbox_function_calls :
    opt.facts.function_calls intBranchUnboxProg 0#usize =
      ok { fi := 0#u32
           calls := alloc.vec.Vec.from ([] : List (U32 × U32)) (by scalar_tac)
           made := alloc.vec.Vec.from ([] : List U32) (by scalar_tac) } := by
  unfold opt.facts.function_calls opt.facts.function_calls_loop
  simp only [intBranchUnboxProg, k_vec_idx0, bind_ok, lift, k_cast_usize_u32 0#usize 0#u32 rfl,
    k_vec_new, intBranchUnboxFn]
  -- blk 0
  rw [loop.eq_1]; simp only [opt.facts.function_calls_loop.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_usize_u32 0#usize 0#u32 rfl, intBranchUnboxBlk0,
    opt.facts.collect_block_calls, opt.facts.collect_block_calls_loop]
  rw [loop.eq_1]; simp only [opt.facts.collect_block_calls_loop.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    opt.facts.collect_instruction_call, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, opt.facts.collect_tail_call, k_usize_add 0#usize 1#usize 1#usize rfl]
  -- blk 1
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_usize_u32 1#usize 1#u32 rfl, intBranchUnboxBlk1]
  rw [loop.eq_1]; simp only [k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 2
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_cast_usize_u32 2#usize 2#u32 rfl, intBranchUnboxBlk2]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]

private theorem intBranchUnbox_executable (exec0 : alloc.vec.Vec opt.util.BitSet) :
    opt.facts.executable intBranchUnboxProg 0#usize intBranchUnboxDefs.deref
      { intBranchUnboxFacts with exec := exec0 } =
      ok intBranchUnboxBit012 := by
  have hrefThen := intBranchUnbox_refine_arm_then
  have hrefElse := intBranchUnbox_refine_arm_else
  simp only [intBranchUnboxFn, intBranchUnboxValFacts, k_vec_deref, intBranchUnboxBlk0] at hrefThen hrefElse
  unfold opt.facts.executable opt.facts.executable_loop
  simp only [intBranchUnboxProg, intBranchUnboxFacts, k_vec_idx0, bind_ok, intBranchUnboxFn,
    k_vec_len3, k_bs_new3, show ¬ (3#usize = 0#usize) by decide, ↓reduceIte,
    k_stack_new_u32_st, k_bs_insert_0_0, k_prod_cases, k_stack_push0_u32_st]
  -- pop blk 0 -> push blk 1 (bit 1 -> 3), push blk 2 (bit 2 -> 7)
  rw [loop.eq_1]; simp only [opt.facts.executable_loop.body, opt.util.Stack.is_empty,
    show ¬ (1#usize = 0#usize) by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
    k_stack_take1_u32_st, bind_ok, k_prod_cases, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_idx0, intBranchUnboxBlk0, k_vec_deref, opt.facts.queue_executable_side_exits,
    opt.facts.queue_executable_side_exits_loop]
  rw [loop.eq_1]; simp only [opt.facts.queue_executable_side_exits_loop.body, k_slice_len3_st,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, k_prod_cases,
    opt.facts.queue_executable_side_exit, opt.ir.instr_side_exit, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok,
    k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_slice_idx2, bind_ok,
    k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    opt.facts.queue_executable_arms, opt.ir.term_arms, k_vec_new, k_vec_push0, k_vec_push1,
    opt.facts.queue_executable_arms_loop]
  rw [loop.eq_1]; simp only [opt.facts.queue_executable_arms_loop.body, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    opt.facts.queue_executable_arm, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len3,
    show (1#usize < 3#usize) by decide, intBranchUnboxValFacts, k_vec_deref, hrefThen,
    show intBranchUnboxRefineThen.feasible = true from rfl,
    k_bs_insert_1_1, k_prod_cases, k_stack_push_overwrite_0_st, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, show (2#usize < 3#usize) by decide, hrefElse,
    show intBranchUnboxRefineElse.feasible = true from rfl,
    k_bs_insert_3_2, k_prod_cases, k_stack_push1_u32_st, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- pop blk 2 -> empty, Unreachable
  rw [loop.eq_1]; simp only [show ¬ (2#usize = 0#usize) by decide, decide_false, Bool.false_eq_true,
    ↓reduceIte, k_stack_take2_u32_st, bind_ok, k_prod_cases, k_cast_u32_usize 2#u32 2#usize rfl,
    k_vec_idx2, intBranchUnboxBlk2, k_vec_deref]
  rw [loop.eq_1]; simp only [k_slice_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases]
  -- pop blk 1 -> side exit blk 2 (already in bitset 7), Return
  rw [loop.eq_1]; simp only [show ¬ (1#usize = 0#usize) by decide, decide_false, Bool.false_eq_true,
    ↓reduceIte, k_stack_take1_u32_st, bind_ok, k_prod_cases, k_cast_u32_usize 1#u32 1#usize rfl,
    k_vec_idx1, intBranchUnboxBlk1, k_vec_deref]
  rw [loop.eq_1]; simp only [k_slice_len4, show (0#usize < 4#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, show (2#usize < 3#usize) by decide, k_bs_insert_7_2,
    k_prod_cases, Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_slice_idx2, bind_ok,
    k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_slice_idx3, bind_ok,
    k_prod_cases, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases]
  -- stack empty -> done!
  rw [loop.eq_1]; simp only [decide_true, ↓reduceIte, bind_ok]
  rfl

set_option maxHeartbeats 800000 in
theorem intBranchUnbox_facts_check :
    opt.facts.check intBranchUnboxProg intBranchUnboxWitness = ok intBranchUnboxFacts := by
  have hfc := intBranchUnbox_function_calls
  have hwfSI : ∀ lo hi : I64, -(2 ^ 59 : Int) ≤ lo.val → lo ≤ hi → hi.val ≤ 2 ^ 59 - 1 →
      opt.facts.well_formed (.SmallInt lo hi) = ok true := by
    intro lo hi hlo hle hhi
    obtain ⟨m, hm, hmVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp BeamcCore.Opt.FactsProofs.fix_min_spec
    obtain ⟨M, hM, hMVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp BeamcCore.Opt.FactsProofs.fix_max_spec
    unfold opt.facts.well_formed
    simp only [hle, ↓reduceIte, hm, hM, bind_ok]
    have h1 : m.val ≤ lo.val := by omega
    have h2 : hi.val ≤ M.val := by omega
    simp [h1, h2]
  have hwfBool : opt.facts.well_formed .Boolean = ok true := by
    unfold opt.facts.well_formed; simp
  have hwfAny : opt.facts.well_formed .Any = ok true := by
    unfold opt.facts.well_formed; simp
  have hneAnyAny : core.cmp.PartialEq.ne.trait_default
      witness.ValFact.Insts.CoreCmpPartialEqValFact .Any .Any = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      witness.ValFact.Insts.CoreCmpPartialEqValFact witness.ValFact.Insts.CoreCmpPartialEqValFact.eq
      witness.ValFact.read_discriminant
    simp
  have hcloneVF : ∀ vf : witness.ValFact, witness.ValFact.Insts.CoreCloneClone.clone vf = ok vf := by
    intro vf; cases vf <;> simp [witness.ValFact.Insts.CoreCloneClone.clone]
  have hcloneValFacts : alloc.vec.CloneVec.clone witness.ValFact.Insts.CoreCloneClone intBranchUnboxValFacts =
      ok intBranchUnboxValFacts := k_vec_clone witness.ValFact.Insts.CoreCloneClone _ hcloneVF
  simp only [intBranchUnboxValFacts] at hcloneValFacts
  have hcloneRets : alloc.vec.CloneVec.clone witness.ValFact.Insts.CoreCloneClone
      (alloc.vec.Vec.from [witness.ValFact.Any] (by scalar_tac)) =
      ok (alloc.vec.Vec.from [witness.ValFact.Any] (by scalar_tac)) :=
    k_vec_clone witness.ValFact.Insts.CoreCloneClone _ hcloneVF
  have hcontains1_0 : opt.util.BitSet.contains { words := alloc.vec.Vec.from [1#u64] (by scalar_tac) } 0#usize = ok true :=
    k_bs_contains 1#u64 0#usize true (by decide)
  have hcontains0_0 : opt.util.BitSet.contains { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) } 0#usize = ok false :=
    k_bs_contains 0#u64 0#usize false (by decide)
  have hcontains7_0 : opt.util.BitSet.contains intBranchUnboxBit012 0#usize = ok true :=
    k_bs_contains 7#u64 0#usize true (by decide)
  have hcontains7_1 : opt.util.BitSet.contains intBranchUnboxBit012 1#usize = ok true :=
    k_bs_contains 7#u64 1#usize true (by decide)
  have hprogEta : ({
    atom_table := intBranchUnboxProg.atom_table
    functions := intBranchUnboxProg.functions
    exports := intBranchUnboxProg.exports
    literals := intBranchUnboxProg.literals
    on_load := intBranchUnboxProg.on_load
    records := intBranchUnboxProg.records
  } : ssa.SsaProgram) = intBranchUnboxProg := rfl
  have hprogFnsLen : intBranchUnboxProg.functions.len = 1#usize := rfl
  have hprogFns0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      intBranchUnboxProg.functions 0#usize = ok intBranchUnboxFn := rfl
  have hprogExpLen : intBranchUnboxProg.exports.len = 1#usize := rfl
  have hprogExp0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U32 × U32 × U32 × U32))
      intBranchUnboxProg.exports 0#usize = ok (1#u32, 2#u32, 0#u32, 0#u32) := rfl
  have hprogOnLoadLen : intBranchUnboxProg.on_load.len = 0#usize := rfl
  unfold opt.facts.check
  simp only [hprogFnsLen, k_vec_with_capacity, opt.facts.check_loop0]
  -- check_loop0
  rw [loop.eq_1]; simp only [opt.facts.check_loop0.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, hfc, bind_ok, k_vec_push0, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- CallInfo.new
  unfold opt.facts.CallInfo.new opt.facts.CallInfo.new_loop0
  simp only [hprogFnsLen, k_vec_with_capacity]
  rw [loop.eq_1]; simp only [opt.facts.CallInfo.new_loop0.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_len1, k_vec_idx0, k_vec_idx_mut0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, decide_true, k_prod_cases, core.mem.replace,
    k_vec_push0, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_bs_new1, opt.facts.CallInfo.new_loop1]
  rw [loop.eq_1]; simp only [opt.facts.CallInfo.new_loop1.body, hprogExpLen,
    show (0#usize < 1#usize) by decide, ↓reduceIte, hprogExp0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, show (0#usize < 1#usize) by decide,
    k_bs_insert_0_0, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    opt.facts.CallInfo.new_loop2]
  rw [loop.eq_1]; simp only [opt.facts.CallInfo.new_loop2.body, hprogOnLoadLen,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, opt.facts.CallInfo.new_loop3]
  rw [loop.eq_1]; simp only [opt.facts.CallInfo.new_loop3.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, opt.facts.CallInfo.new_loop3_loop0]
  rw [loop.eq_1]; simp only [opt.facts.CallInfo.new_loop3_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_vec_deref]
  -- Callers.from_calls
  unfold opt.facts.Callers.from_calls opt.facts.Callers.from_calls_loop0
  simp only [k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok,
    k_vec_resize2 core.clone.CloneU32 0#u32 rfl, k_vec_resize1 core.clone.CloneU32 0#u32 rfl]
  rw [loop.eq_1]; simp only [opt.facts.Callers.from_calls_loop0.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_slice_idx0, bind_ok, opt.facts.Callers.from_calls_loop0_loop0]
  rw [loop.eq_1]; simp only [opt.facts.Callers.from_calls_loop0_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    opt.facts.Callers.from_calls_loop1]
  rw [loop.eq_1]; simp only [opt.facts.Callers.from_calls_loop1.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx_mut1,
    k_prod_cases, k_u32_add 0#u32 0#u32 0#u32 rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_idx1, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_resize0 core.clone.CloneU32 0#u32 rfl,
    k_vec_resize1 core.clone.CloneU32 0#u32 rfl,
    opt.facts.Callers.from_calls_loop2]
  rw [loop.eq_1]; simp only [opt.facts.Callers.from_calls_loop2.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, k_vec_idx_mut0, bind_ok, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    opt.facts.Callers.from_calls_loop3]
  rw [loop.eq_1]; simp only [opt.facts.Callers.from_calls_loop3.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_slice_idx0, bind_ok, opt.facts.Callers.from_calls_loop3_loop0]
  rw [loop.eq_1]; simp only [opt.facts.Callers.from_calls_loop3_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- check_install_with -> install
  unfold opt.facts.check_install_with opt.facts.install opt.facts.Facts.all_any
    opt.facts.Facts.all_any_loop0
  simp only [hprogFnsLen, k_vec_with_capacity]
  have hfnValTypesLen : intBranchUnboxFn.val_types.len = 8#usize := rfl
  have hfnRetTypesLen : intBranchUnboxFn.ret_types.len = 1#usize := rfl
  have hfnBlocksLen : intBranchUnboxFn.blocks.len = 3#usize := rfl
  have hvecResize8Any : alloc.vec.Vec.resize witness.ValFact.Insts.CoreCloneClone
      (alloc.vec.Vec.new witness.ValFact) 8#usize witness.ValFact.Any =
      ok (alloc.vec.Vec.from [.Any, .Any, .Any, .Any, .Any, .Any, .Any, .Any] (by scalar_tac)) :=
    k_vec_resize witness.ValFact.Insts.CoreCloneClone 8#usize .Any (hcloneVF .Any) (by scalar_tac)
  have hallAnyExec : opt.facts.Facts.all_any_loop0_loop0 intBranchUnboxFn.blocks
      { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) } 0#usize = ok intBranchUnboxBit012 := by
    unfold opt.facts.Facts.all_any_loop0_loop0
    rw [loop.eq_1]; simp only [opt.facts.Facts.all_any_loop0_loop0.body, hfnBlocksLen,
      show (0#usize < 3#usize) by decide, ↓reduceIte, k_bs_insert_0_0, bind_ok, k_prod_cases,
      k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_bs_insert_1_1,
      bind_ok, k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_bs_insert_3_2,
      bind_ok, k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
    rfl
  rw [loop.eq_1]; simp only [opt.facts.Facts.all_any_loop0.body, hprogFnsLen,
    show (0#usize < 1#usize) by decide, ↓reduceIte, hprogFns0, bind_ok, hfnValTypesLen,
    hfnRetTypesLen, hfnBlocksLen, k_vec_new, hvecResize8Any,
    k_vec_resize1 witness.ValFact.Insts.CoreCloneClone .Any (hcloneVF .Any),
    k_bs_new3, hallAnyExec, k_vec_push0, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_bs_new1, opt.facts.install_loop0]
  -- install_loop0: install claim 0
  rw [loop.eq_1]; simp only [opt.facts.install_loop0.body, intBranchUnboxWitness, k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, show (0#usize < 1#usize) by decide,
    k_bs_insert_0_0, k_prod_cases, hprogFns0, opt.facts.install_claim,
    intBranchUnboxValFacts, k_vec_len8_st, hfnValTypesLen, k_vec_len1, hfnRetTypesLen,
    decide_true, opt.facts.install_claim_loop0]
  -- install_claim_loop0: 8 val facts well-formed
  rw [loop.eq_1]; simp only [opt.facts.install_claim_loop0.body, k_vec_len8_st,
    show (0#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    hwfSI 0#i64 20#i64 (by decide) (by decide) (by decide), k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    hwfSI 10#i64 10#i64 (by decide) (by decide) (by decide), k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    hwfBool, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    hwfSI 0#i64 9#i64 (by decide) (by decide) (by decide), k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show (4#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx4_st, bind_ok,
    hwfSI 0#i64 9#i64 (by decide) (by decide) (by decide), k_usize_add 4#usize 1#usize 5#usize rfl]
  rw [loop.eq_1]; simp only [show (5#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx5_st, bind_ok,
    hwfSI 0#i64 9#i64 (by decide) (by decide) (by decide), k_usize_add 5#usize 1#usize 6#usize rfl]
  rw [loop.eq_1]; simp only [show (6#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx6_st, bind_ok,
    hwfSI 1#i64 1#i64 (by decide) (by decide) (by decide), k_usize_add 6#usize 1#usize 7#usize rfl]
  rw [loop.eq_1]; simp only [show (7#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx7_st, bind_ok,
    hwfSI 1#i64 10#i64 (by decide) (by decide) (by decide), k_usize_add 7#usize 1#usize 8#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (8#usize < 8#usize) by decide, ↓reduceIte, bind_ok,
    opt.facts.install_claim_loop1]
  -- install_claim_loop1: 1 ret fact (.Any) well-formed
  rw [loop.eq_1]; simp only [opt.facts.install_claim_loop1.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, hwfAny,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    hcontains1_0, opt.facts.install_claim_loop2]
  -- install_claim_loop2: exported rets are all .Any
  rw [loop.eq_1]; simp only [opt.facts.install_claim_loop2.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, hneAnyAny,
    Bool.false_eq_true, k_usize_add 0#usize 1#usize 1#usize rfl]
  have hisNifStub : opt.callgraph.is_nif_stub intBranchUnboxFn = ok false := by
    unfold opt.callgraph.is_nif_stub opt.callgraph.is_nif_stub_loop0
    rw [loop.eq_1]; simp only [opt.callgraph.is_nif_stub_loop0.body, intBranchUnboxFn, k_vec_len3,
      show (0#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true, k_vec_idx0, bind_ok,
      intBranchUnboxBlk0, opt.callgraph.is_nif_stub_loop0_loop0]
    rw [loop.eq_1]; simp only [opt.callgraph.is_nif_stub_loop0_loop0.body, k_vec_len3,
      show (0#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true, k_vec_idx0, bind_ok,
      k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true,
      k_vec_idx1, bind_ok, k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true,
      k_vec_idx2, bind_ok, k_usize_add 2#usize 1#usize 3#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok,
      k_usize_add 0#usize 1#usize 1#usize rfl]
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
      k_usize_add 1#usize 1#usize 2#usize rfl]
    rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, Bool.false_eq_true,
      k_vec_idx2, bind_ok, intBranchUnboxBlk2]
    rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
      bind_ok, k_usize_add 2#usize 1#usize 3#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  have hfnNonEmpty : alloc.vec.Vec.is_empty intBranchUnboxFn.blocks = ok false := rfl
  have hfnBlk0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      intBranchUnboxFn.blocks 0#usize = ok intBranchUnboxBlk0 := rfl
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    hisNifStub, hfnNonEmpty, Bool.false_eq_true, hfnBlk0, intBranchUnboxBlk0,
    opt.facts.install_claim_loop4]
  -- install_claim_loop4: entry block has 0 params
  rw [loop.eq_1]; simp only [opt.facts.install_claim_loop4.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, hcloneValFacts, hcloneRets,
    k_vec_idx_mut0, k_prod_cases, k_bs_insert_0_0, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    opt.facts.install_loop1]
  -- install_loop1: no dups
  rw [loop.eq_1]; simp only [opt.facts.install_loop1.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, hcontains0_0, bind_ok, Bool.false_eq_true, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- check_loop1: def_sites
  unfold opt.facts.check_loop1
  rw [loop.eq_1]; simp only [opt.facts.check_loop1.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, hprogEta, opt.facts.check_defs, hprogFns0, bind_ok, intBranchUnbox_def_sites,
    k_vec_push0, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- check_loop2: check_exec
  have hex := intBranchUnbox_executable (alloc.vec.Vec.from [intBranchUnboxBit012] (by scalar_tac))
  simp only [intBranchUnboxFacts, intBranchUnboxValFacts, intBranchUnboxBit0] at hex
  unfold opt.facts.check_loop2
  rw [loop.eq_1]; simp only [opt.facts.check_loop2.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, hprogEta, opt.facts.check_exec, hcontains1_0,
    hex, k_vec_idx_mut0, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- CheckRun.new
  unfold opt.facts.CheckRun.new opt.facts.Worklist.new opt.facts.CheckRun.new_loop
    opt.facts.Marks.new
  simp only [hprogFnsLen, k_bs_new1, bind_ok, k_vec_new]
  rw [loop.eq_1]; simp only [opt.facts.CheckRun.new_loop.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, hcontains1_0, bind_ok, opt.facts.make_live, k_bs_insert_0_0, k_prod_cases,
    opt.facts.Worklist.push, lift, k_cast_usize_u32 0#usize 0#u32 rfl, k_vec_push0,
    opt.facts.extend_live, k_stack_new_u32_st, k_stack_push0_u32_st, opt.facts.extend_live_loop0]
  rw [loop.eq_1]; simp only [opt.facts.extend_live_loop0.body, opt.util.Stack.is_empty,
    show ¬ (1#usize = 0#usize) by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
    k_stack_take1_u32_st, bind_ok, k_prod_cases, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_idx0, opt.facts.extend_live_loop0_loop0]
  rw [loop.eq_1]; simp only [opt.facts.extend_live_loop0_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [decide_true, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- CheckRun.finish: 1 step (check_function returns false, empty marks) + clear_dead_vals
  unfold opt.facts.CheckRun.finish opt.facts.CheckRun.finish_loop0
  -- step 0: head = 0 < 1 -> runs check_function -> returns (true, { head := 1, ... })
  rw [loop.eq_1]; simp only [opt.facts.CheckRun.finish_loop0.body, ↓reduceIte,
    opt.facts.CheckRun.step, k_vec_len1, show ¬ (0#usize ≥ 1#usize) by decide, k_vec_idx0, bind_ok,
    lift, k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 1#usize 1#usize rfl,
    k_bs_clear_1_0, opt.facts.Marks.reset, opt.facts.Marks.reset_loop]
  rw [loop.eq_1]; simp only [opt.facts.Marks.reset_loop.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    alloc.vec.Vec.clear, k_vec_new, k_vec_idx0]
  have hcf := intBranchUnbox_check_function
    { set := { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) }
      dense := true
      list := alloc.vec.Vec.from ([] : List U32) (by scalar_tac) }
  simp only [intBranchUnboxFacts, intBranchUnboxValFacts, intBranchUnboxBit0] at hcf
  rw [hcf, bind_ok]
  simp only [k_prod_cases, k_vec_len0, k_vec_with_capacity, opt.facts.CheckRun.step_loop0]
  rw [loop.eq_1]; simp only [opt.facts.CheckRun.step_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, opt.facts.CheckRun.step_loop1]
  rw [loop.eq_1]; simp only [opt.facts.CheckRun.step_loop1.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- step 1: head = 1 ≥ 1 -> returns (false, self)
  rw [loop.eq_1]; simp only [↓reduceIte, k_vec_len1, show (1#usize ≥ 1#usize) by decide, bind_ok,
    k_prod_cases]
  rw [loop.eq_1]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok,
    opt.facts.CheckRun.finish_loop1]
  -- finish_loop1: clear_dead_vals (all 8 defs in blocks 0 and 1, both executable -> no-op!)
  have h0NeMax : ¬ (0#usize = core.num.Usize.MAX) := by unfold core.num.Usize.MAX; scalar_tac
  have h1NeMax : ¬ (1#usize = core.num.Usize.MAX) := by unfold core.num.Usize.MAX; scalar_tac
  rw [loop.eq_1]; simp only [opt.facts.CheckRun.finish_loop1.body, hprogFnsLen,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    opt.facts.clear_dead_vals, opt.facts.clear_dead_vals_loop]
  rw [loop.eq_1]; simp only [opt.facts.clear_dead_vals_loop.body, intBranchUnboxDefs, k_vec_deref,
    k_slice_len8_st, k_vec_len8_st, show (0#usize < 8#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok,
    opt.facts.def_block, k_cast_u32_usize 0#u32 0#usize rfl, h0NeMax, k_vec_idx0,
    hcontains7_0, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_len8_st, show (1#usize < 8#usize) by decide, ↓reduceIte, k_slice_idx1, bind_ok,
    k_cast_u32_usize 0#u32 0#usize rfl, h0NeMax, k_vec_idx0, hcontains7_0, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_len8_st, show (2#usize < 8#usize) by decide, ↓reduceIte, k_slice_idx2, bind_ok,
    k_cast_u32_usize 0#u32 0#usize rfl, h0NeMax, k_vec_idx0, hcontains7_0, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_len8_st, show (3#usize < 8#usize) by decide, ↓reduceIte, k_slice_idx3, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl, h1NeMax, k_vec_idx0, hcontains7_1,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_len8_st, show (4#usize < 8#usize) by decide, ↓reduceIte, k_slice_idx4_st, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl, h1NeMax, k_vec_idx0, hcontains7_1, k_usize_add 4#usize 1#usize 5#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_len8_st, show (5#usize < 8#usize) by decide, ↓reduceIte, k_slice_idx5_st, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl, h1NeMax, k_vec_idx0, hcontains7_1, k_usize_add 5#usize 1#usize 6#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_len8_st, show (6#usize < 8#usize) by decide, ↓reduceIte, k_slice_idx6_st, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl, h1NeMax, k_vec_idx0, hcontains7_1, k_usize_add 6#usize 1#usize 7#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_len8_st, show (7#usize < 8#usize) by decide, ↓reduceIte, k_slice_idx7_st, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl, h1NeMax, k_vec_idx0, hcontains7_1, k_usize_add 7#usize 1#usize 8#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_len8_st, show ¬ (8#usize < 8#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  rfl

/-! ### 4. FullSSA projections, `RuntimeReplayInputs`, and Verified-Entry `ProductionOptStage` -/

def intBranchUnboxSource : FullSsa.Program :=
  (CoreToFullSsa.program intBranchUnboxProg noExtBranch).get (by decide)

def intBranchUnboxTarget : FullSsa.Program :=
  (CoreToFullSsa.program intBranchUnboxTargetProg noExtBranch).get (by decide)

private theorem intBranchUnbox_source_proj :
    CoreToFullSsa.program intBranchUnboxProg noExtBranch = some intBranchUnboxSource := by
  simp [intBranchUnboxSource]

private theorem intBranchUnbox_target_proj :
    CoreToFullSsa.program intBranchUnboxTargetProg noExtBranch = some intBranchUnboxTarget := by
  simp [intBranchUnboxTarget]

private theorem intBranchUnbox_runtimeReplayInputs {World : Type} (runtime : Runtime World) :
    FactSoundness.RuntimeReplayInputs intBranchUnboxProg intBranchUnboxWitness
      intBranchUnboxFacts runtime intBranchUnboxSource where
  verified := by
    intro fi f hf
    have hfi : fi.val = 0 := by
      have hlt := (List.getElem?_eq_some_iff.mp hf).1
      simp [intBranchUnboxProg] at hlt; omega
    simp [intBranchUnboxProg, hfi] at hf; subst hf
    exact intBranchUnbox_verify_code
  edges := by
    intro fi f hf graph hbg
    have hfi : fi.val = 0 := by
      have hlt := (List.getElem?_eq_some_iff.mp hf).1
      simp [intBranchUnboxProg] at hlt; omega
    simp [intBranchUnboxProg, hfi] at hf; subst hf
    exact intBranchUnbox_build_segments_edges graph hbg
  transfers := by
    intro fi f base code hf
    have hfi : fi.val = 0 := by
      have hlt := (List.getElem?_eq_some_iff.mp hf).1
      simp [intBranchUnboxProg] at hlt; omega
    simp [intBranchUnboxProg, hfi] at hf; subst hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro row col blk dst n hrow hcol
      have hlt := (List.getElem?_eq_some_iff.mp hrow).1
      simp [intBranchUnboxFn] at hlt
      interval_cases row <;> simp [intBranchUnboxFn] at hrow <;> subst hrow
      · have hlt2 := (List.getElem?_eq_some_iff.mp hcol).1
        simp [intBranchUnboxBlk0] at hlt2
        interval_cases col <;> simp [intBranchUnboxBlk0] at hcol
        · obtain ⟨rfl, rfl⟩ := hcol; right; rfl
        · obtain ⟨rfl, rfl⟩ := hcol; right; rfl
      · have hlt2 := (List.getElem?_eq_some_iff.mp hcol).1
        simp [intBranchUnboxBlk1] at hlt2
        interval_cases col <;> simp [intBranchUnboxBlk1] at hcol
        obtain ⟨rfl, rfl⟩ := hcol; left; rfl
      · simp [intBranchUnboxBlk2] at hcol
    · intro row col blk dst lhs rhs op exit value hrow hcol
      have hlt := (List.getElem?_eq_some_iff.mp hrow).1
      simp [intBranchUnboxFn] at hlt
      interval_cases row <;> simp [intBranchUnboxFn] at hrow <;> subst hrow
      · have hlt2 := (List.getElem?_eq_some_iff.mp hcol).1
        simp [intBranchUnboxBlk0] at hlt2
        interval_cases col <;> simp [intBranchUnboxBlk0] at hcol <;> cases op <;> simp [FullPassSound.Fold.arithmeticInstruction] at hcol
      · have hlt2 := (List.getElem?_eq_some_iff.mp hcol).1
        simp [intBranchUnboxBlk1] at hlt2
        interval_cases col <;> simp [intBranchUnboxBlk1] at hcol <;> cases op <;> simp [FullPassSound.Fold.arithmeticInstruction] at hcol
      · simp [intBranchUnboxBlk2] at hcol
    · intro row col blk dst elems nc hrow hcol
      have hlt := (List.getElem?_eq_some_iff.mp hrow).1
      simp [intBranchUnboxFn] at hlt
      interval_cases row <;> simp [intBranchUnboxFn] at hrow <;> subst hrow
      · have hlt2 := (List.getElem?_eq_some_iff.mp hcol).1
        simp [intBranchUnboxBlk0] at hlt2
        interval_cases col <;> simp [intBranchUnboxBlk0] at hcol
      · have hlt2 := (List.getElem?_eq_some_iff.mp hcol).1
        simp [intBranchUnboxBlk1] at hlt2
        interval_cases col <;> simp [intBranchUnboxBlk1] at hcol
      · simp [intBranchUnboxBlk2] at hcol
    · intro id elems hlit; simp [intBranchUnboxProg] at hlit
  builtins := by
    intro fi f base code hf row col blk dsts args intr m fa fail dst val hrow hcol
    have hfi : fi.val = 0 := by
      have hlt := (List.getElem?_eq_some_iff.mp hf).1
      simp [intBranchUnboxProg] at hlt; omega
    simp [intBranchUnboxProg, hfi] at hf; subst hf
    have hlt := (List.getElem?_eq_some_iff.mp hrow).1
    simp [intBranchUnboxFn] at hlt
    interval_cases row <;> simp [intBranchUnboxFn] at hrow <;> subst hrow
    · have hlt2 := (List.getElem?_eq_some_iff.mp hcol).1
      simp [intBranchUnboxBlk0] at hlt2
      interval_cases col <;> simp [intBranchUnboxBlk0] at hcol
    · have hlt2 := (List.getElem?_eq_some_iff.mp hcol).1
      simp [intBranchUnboxBlk1] at hlt2
      interval_cases col <;> simp [intBranchUnboxBlk1] at hcol
    · simp [intBranchUnboxBlk2] at hcol
  float := by
    intro run fi f base code table _ hf _ row col blk dsts args fail hrow hcol
    have hfi : fi.val = 0 := by
      have hlt := (List.getElem?_eq_some_iff.mp hf).1
      simp [intBranchUnboxProg] at hlt; omega
    simp [intBranchUnboxProg, hfi] at hf; subst hf
    have hlt := (List.getElem?_eq_some_iff.mp hrow).1
    simp [intBranchUnboxFn] at hlt
    interval_cases row <;> simp [intBranchUnboxFn] at hrow <;> subst hrow
    · have hlt2 := (List.getElem?_eq_some_iff.mp hcol).1
      simp [intBranchUnboxBlk0] at hlt2
      interval_cases col <;> simp [intBranchUnboxBlk0] at hcol
    · have hlt2 := (List.getElem?_eq_some_iff.mp hcol).1
      simp [intBranchUnboxBlk1] at hlt2
      interval_cases col <;> simp [intBranchUnboxBlk1] at hcol
    · simp [intBranchUnboxBlk2] at hcol

/-- **Front A-25 End-to-End Verified-Entry `ProductionOptStage` Instantiation**:
Verifies `opt.unbox.unbox_ints` on `intBranchUnboxProg` (nontrivial `Branch` interval
narrowing `SmallInt 0 20` → `SmallInt 0 9` + narrow-interval `UnboxI64` forwarding +
`BoxI64` raw-register reuse + `Add` unboxing with `count = 1#u32`) through the upgraded
`ProductionOptStage.ofUnboxIntsVerified` — with ZERO `hbranchUnref` and ZERO `hi64*`
residual premises! -/
theorem intBranchUnbox_productionOptStage_verified (contract : ProgramPassContract) :
    ProductionOptStage contract intBranchUnboxSource intBranchUnboxTarget := by
  refine ProductionOptStage.ofUnboxIntsVerified
    (p := intBranchUnboxProg) (q := intBranchUnboxTargetProg) (fi := 0#usize)
    (w := intBranchUnboxWitness) (facts := intBranchUnboxFacts)
    (updated := intBranchUnboxNextFacts) (count := 1#u32) (external := noExtBranch)
    intBranchUnbox_unbox_ints
    intBranchUnbox_source_proj
    intBranchUnbox_target_proj
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    intBranchUnbox_indexBounds
    intBranchUnbox_wf
    intBranchUnbox_facts_check
    ?_
    (fun runtime _ => intBranchUnbox_runtimeReplayInputs runtime)
  · intro f eb hf heb
    simp [intBranchUnboxProg] at hf; subst hf
    simp [intBranchUnboxFn] at heb; subst heb
    rfl
  · intro m n a id hexp _ f hf
    simp [intBranchUnboxProg] at hf; subst hf
    rw [CoreToFullSsa.programLink_exportId] at hexp
    simp [intBranchUnboxProg] at hexp
    exact hexp.2.2.1
  · intro f hf n a pc hpc
    simp [noExtBranch] at hpc
  · intro f hf
    simp [intBranchUnboxProg] at hf; subst hf
    simp [intBranchUnboxFn]
  · intro f hf
    simp [intBranchUnboxProg] at hf; subst hf
    simp [intBranchUnboxFn, intBranchUnboxBlk0, intBranchUnboxBlk1, intBranchUnboxBlk2,
      verifierBlockDefinitions, verifierDestinations]
  · intro f hf v hv
    simp [intBranchUnboxProg] at hf; subst hf
    simp [intBranchUnboxFn, intBranchUnboxBlk0, intBranchUnboxBlk1, intBranchUnboxBlk2,
      verifierBlockDefinitions, verifierDestinations] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [intBranchUnboxFn]
  · intro f hf blk hblk
    simp [intBranchUnboxProg] at hf; subst hf
    simp [intBranchUnboxFn] at hblk
    rcases hblk with rfl | rfl | rfl
    · constructor
      · intro ins hins u hu
        simp [intBranchUnboxBlk0] at hins
        rcases hins with rfl | rfl | rfl <;> simp [allInstrOperands] at hu
        rcases hu with rfl | rfl <;> simp [intBranchUnboxFn]
      · intro u hu
        simp [intBranchUnboxBlk0, allTermOperands] at hu
        rcases hu with rfl | rfl <;> simp [intBranchUnboxFn]
    · constructor
      · intro ins hins u hu
        simp [intBranchUnboxBlk1] at hins
        rcases hins with rfl | rfl | rfl | rfl <;> simp [allInstrOperands] at hu
        · subst hu; simp [intBranchUnboxFn]
        · subst hu; simp [intBranchUnboxFn]
        · rcases hu with rfl | rfl <;> simp [intBranchUnboxFn]
      · intro u hu
        simp [intBranchUnboxBlk1, allTermOperands] at hu
        subst hu; simp [intBranchUnboxFn]
    · constructor
      · intro ins hins; simp [intBranchUnboxBlk2] at hins
      · intro u hu; simp [intBranchUnboxBlk2, allTermOperands] at hu
  · intro f hf
    simp [intBranchUnboxProg] at hf; subst hf
    exact intBranchUnbox_verify_code
  · intro f hf
    simp [intBranchUnboxProg] at hf; subst hf
    simp [intBranchUnboxFn, intBranchUnboxBlk0, intBranchUnboxBlk1, intBranchUnboxBlk2]
  · intro m n a pc hpc
    simp [noExtBranch] at hpc

end BeamcProofs.Opt.Extracted.UnboxScalar
