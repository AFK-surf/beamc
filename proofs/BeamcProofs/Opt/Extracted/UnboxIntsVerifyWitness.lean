/-
  Front A-24 End-to-End Verified-Entry Concrete Kernel Witness (`0 native_decide`, `0 cbv`, `0 sorry`):

  Constructs a concrete 1-block integer-unboxing CoreSSA program `intBoxArithProg` that
  simultaneously exercises:
  1. `BoxI64` raw-register reuse (`Kind.Box 0#u32` on `BoxI64 1#u32 0#u32`) AND P2-1 `.BoxI64`
     interval forwarding (`SmallInt 3 3` forwarded from `v0 : I64` through `BoxI64` to `v1 : Term`);
  2. Interval-checked integer arithmetic (`Add 3#u32 1#u32 2#u32 none` with `SmallInt 3 3`,
     `SmallInt 4 4` → `SmallInt 7 7`, rewritten by `opt.unbox.unbox_ints` with `count = 1#u32`
     into `.ConstSmall 4#u32 4#i64; .Add 5#u32 0#u32 4#u32 none; .BoxI64 3#u32 5#u32`);
  3. Production `ssa.verify.verify_code intBoxArithFn = ok 0#u8` (proving `IntBoxReuseDom` via
     `IntBoxReuseDom.ofVerifyCode`, closing Carbon #543 P3-2);
  4. Production `opt.facts.check_function intBoxArithProg 0#usize ... = ok (false, ...)` (proving
     `IntFactsInductive` via `IntFactsInductive.ofCheckFunction`, closing Carbon #543 P2-1);
  5. `ProductionOptStage.ofUnboxIntsCheckFn` instantiating a full `ProductionOptStage` with
     ZERO manual callbacks.
-/
import BeamcProofs.Opt.Extracted.UnboxIntsVerifyBridge
import BeamcProofs.Opt.Extracted.UnboxFloatsWitness
import BeamcProofs.Opt.Extracted.KernelEvalHelpers
import BeamcProofs.Opt.Extracted.BsmAvailabilityChain
import BeamcProofs.Opt.Extracted.UnboxIntsVerified

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa BeamcProofs.Spec.FullMachine
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcProofs.Opt.Extracted.KernelEval
open BeamcProofs.Opt.Extracted.Unbox (allInstrOperands allTermOperands noExternal
  expectedSuccs expectedCfg k_build_graph_expected)
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Opt.FullPassSound.Fold (ExecutableEdge ExecutableRun)

/-! ### 1. Concrete `BoxI64`-reuse + interval-arithmetic source and target programs -/

def intBoxArithBlk0 : ssa.SsaBlock := {
  id := 0#u32
  params := alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)
  instrs := alloc.vec.Vec.from
    [.ConstSmall 0#u32 3#i64, .BoxI64 1#u32 0#u32,
     .ConstSmall 2#u32 4#i64, .Add 3#u32 1#u32 2#u32 none] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac))
}

def intBoxArithFn : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 1#u32
  fun_atom := 2#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.from ([] : List ssa.ValType) (by scalar_tac)
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [intBoxArithBlk0] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.I64, .Term, .Term, .Term] (by scalar_tac)
}

def intBoxArithProg : ssa.SsaProgram := {
  atom_table := alloc.vec.Vec.from ["", "m", "f"] (by scalar_tac)
  functions := alloc.vec.Vec.from [intBoxArithFn] (by scalar_tac)
  exports := alloc.vec.Vec.from [(1#u32, 2#u32, 0#u32, 0#u32)] (by scalar_tac)
  literals := alloc.vec.Vec.from ([] : List ssa.LitNode) (by scalar_tac)
  on_load := alloc.vec.Vec.from ([] : List ssa.FuncId) (by scalar_tac)
  records := alloc.vec.Vec.from ([] : List ssa.SsaRecordDef) (by scalar_tac)
}

def intBoxArithTargetBlk0 : ssa.SsaBlock := {
  id := 0#u32
  params := alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)
  instrs := alloc.vec.Vec.from
    [.ConstSmall 0#u32 3#i64, .BoxI64 1#u32 0#u32,
     .ConstSmall 2#u32 4#i64, .ConstSmall 4#u32 4#i64,
     .Add 5#u32 0#u32 4#u32 none, .BoxI64 3#u32 5#u32] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac))
}

def intBoxArithTargetFn : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 1#u32
  fun_atom := 2#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.from ([] : List ssa.ValType) (by scalar_tac)
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [intBoxArithTargetBlk0] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.I64, .Term, .Term, .Term, .I64, .I64] (by scalar_tac)
}

def intBoxArithTargetProg : ssa.SsaProgram :=
  { intBoxArithProg with functions := alloc.vec.Vec.from [intBoxArithTargetFn] (by scalar_tac) }

def intBoxArithValFacts : alloc.vec.Vec witness.ValFact :=
  alloc.vec.Vec.from
    [.SmallInt 3#i64 3#i64, .SmallInt 3#i64 3#i64,
     .SmallInt 4#i64 4#i64, .SmallInt 7#i64 7#i64] (by scalar_tac)

def intBoxArithBit0 : opt.util.BitSet :=
  { words := alloc.vec.Vec.from [1#u64] (by scalar_tac) }

def intBoxArithFacts : opt.facts.Facts := {
  vals := alloc.vec.Vec.from [intBoxArithValFacts] (by scalar_tac)
  rets := alloc.vec.Vec.from [alloc.vec.Vec.from [witness.ValFact.Any] (by scalar_tac)] (by scalar_tac)
  exec := alloc.vec.Vec.from [intBoxArithBit0] (by scalar_tac)
  accepted := intBoxArithBit0
}

def intBoxArithNextFacts : opt.facts.Facts := {
  intBoxArithFacts with
  vals := alloc.vec.Vec.from [alloc.vec.Vec.from
    [.SmallInt 3#i64 3#i64, .SmallInt 3#i64 3#i64,
     .SmallInt 4#i64 4#i64, .SmallInt 7#i64 7#i64,
     .SmallInt 4#i64 4#i64, .SmallInt 7#i64 7#i64] (by scalar_tac)] (by scalar_tac)
}

def intBoxArithEmptyMarks : opt.facts.Marks := {
  set := { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) }
  dense := false
  list := alloc.vec.Vec.from ([] : List U32) (by scalar_tac)
}

private def intBoxArithDefs : alloc.vec.Vec opt.cfg.DefSite :=
  alloc.vec.Vec.from
    [.Instr 0#u32 0#u32, .Instr 0#u32 1#u32, .Instr 0#u32 2#u32, .Instr 0#u32 3#u32] (by scalar_tac)

/-! ### 2. Small kernel evaluation helpers -/

private theorem k_none_eq : ssa.verify.NONE = 4294967295#u32 := by
  unfold ssa.verify.NONE core.num.U32.MAX
  apply UScalar.eq_of_val_eq; decide

private theorem k_u32_max_eq : core.num.U32.MAX = 4294967295#u32 := by
  unfold core.num.U32.MAX
  apply UScalar.eq_of_val_eq; decide

private theorem k_vec_idx_mut3 {α : Type} (a b c d : α) (l : List α)
    (h : (a :: b :: c :: d :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: c :: d :: l) h) 3#usize =
      ok (d, fun x => alloc.vec.Vec.from (a :: b :: c :: x :: l) (by simpa using h)) :=
  k_vec_idx_mut (a :: b :: c :: d :: l) h 3#usize 3 rfl (by simp)

private theorem k_vec_resize4 {α : Type} (inst : core.clone.Clone α) (v : α)
    (hclone : inst.clone v = ok v) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.new α) 4#usize v =
      ok (alloc.vec.Vec.from [v, v, v, v] (h_len4 v v v v)) :=
  k_vec_resize inst 4#usize v hclone (h_len4 v v v v)

private theorem k_vec_len6 {α : Type} (a b c d e f : α)
    (h : [a, b, c, d, e, f].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a, b, c, d, e, f] h) = 6#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem k_vec_len5 {α : Type} (a b c d e : α)
    (h : [a, b, c, d, e].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a, b, c, d, e] h) = 5#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem k_slice_len5 {α : Type} (a b c d e : α)
    (h : [a, b, c, d, e].length ≤ Usize.max) :
    Slice.len (Slice.from [a, b, c, d, e] h) = 5#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem k_bmem_bit0_iff (b : Nat) :
    bmem intBoxArithBit0 b = true ↔ b = 0 := by
  constructor
  · intro h
    cases b with
    | zero => rfl
    | succ k =>
      exfalso
      unfold bmem intBoxArithBit0 at h
      by_cases hd : (k + 1) / 64 = 0
      · have hmod : 1 ≤ (k + 1) % 64 := by omega
        have hzero : 1 >>> ((k + 1) % 64) = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hmod))
        simp [hd, BeamcCore.Opt.InterfProofs.bit] at h
        rw [Nat.testBit, hzero] at h; simp at h
      · have hge : ¬ ((k + 1) / 64 < 1) := by omega
        simp [hge] at h
  · rintro rfl; decide

private theorem k_bitset_contains_bit0_zero :
    opt.util.BitSet.contains intBoxArithBit0 0#usize = ok true := by
  rw [BeamcCore.Opt.InterfProofs.contains_eq]
  have h : bmem intBoxArithBit0 0 = true := (k_bmem_bit0_iff 0).mpr rfl
  simpa using congrArg Result.ok h

private theorem k_defsite_eq_undef :
    opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq .Undef .Undef = ok true := by
  unfold opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq opt.cfg.DefSite.read_discriminant
  simp

private theorem k_hcast_usize_i64_1 : UScalar.hcast .I64 1#usize = 1#i64 := by
  apply IScalar.eq_of_val_eq; simp
private theorem k_hcast_usize_i64_2 : UScalar.hcast .I64 2#usize = 2#i64 := by
  apply IScalar.eq_of_val_eq; simp
private theorem k_hcast_usize_i64_3 : UScalar.hcast .I64 3#usize = 3#i64 := by
  apply IScalar.eq_of_val_eq; simp
private theorem k_hcast_usize_i64_4 : UScalar.hcast .I64 4#usize = 4#i64 := by
  apply IScalar.eq_of_val_eq; simp

private theorem k_arith_fact_3_4 :
    opt.facts.arith_fact 0#u8 (.SmallInt 3#i64 3#i64) (.SmallInt 4#i64 4#i64) false =
      ok (.SmallInt 7#i64 7#i64) := by
  obtain ⟨m, hm, hmVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp BeamcCore.Opt.FactsProofs.fix_min_spec
  obtain ⟨M, hM, hMVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp BeamcCore.Opt.FactsProofs.fix_max_spec
  unfold opt.facts.arith_fact opt.facts.arith_proven_small opt.facts.arith_interval
    opt.facts.int_range opt.facts.small
  have hadd : I64.checked_add 3#i64 4#i64 = some 7#i64 := by decide
  simp [bind_ok, lift, hadd, hm, hM, hmVal, hMVal]

/-! ### 3. Pure-Lean kernel proof of `ssa.verify.verify_code intBoxArithFn = ok 0#u8` -/

private theorem intBoxArith_check_header :
    ssa.verify.check_header intBoxArithFn = ok 0#u8 := by
  unfold ssa.verify.check_header ssa.has_dense_block_ids ssa.has_dense_block_ids_loop
    ssa.check_entry_structure ssa.check_entry_param_types ssa.check_entry_param_types_loop
  simp only [intBoxArithFn, k_vec_is_empty_cons, bind_ok, Bool.false_eq_true, ↓reduceIte,
    ssa.verify.VERIFY_OK, ssa.ENTRY_OK]
  rw [loop.eq_1]; simp only [ssa.has_dense_block_ids_loop.body, ssa.block_id_matches_index,
    k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    intBoxArithBlk0, lift, k_cast_u32_usize 0#u32 0#usize rfl, decide_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_len0, k_vec_deref, k_cast_u16_usize 0#u16 0#usize rfl,
    show ((0#usize : Usize) != 0#usize) = false by decide, Bool.false_eq_true,
    show ((0#u8 : U8) != 0#u8) = false by decide]
  rw [loop.eq_1]; simp only [ssa.check_entry_param_types_loop.body, k_vec_idx0, intBoxArithBlk0, k_vec_len0, k_slice_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private def intBoxArithSegGraph : ssa.verify.SegGraph := {
  base := alloc.vec.Vec.from [0#u32] (by scalar_tac)
  ibase := alloc.vec.Vec.from [0#u32, 4#u32] (by scalar_tac)
  seg := alloc.vec.Vec.from [0#u32, 0#u32, 0#u32, 0#u32] (by scalar_tac)
  sstart := alloc.vec.Vec.from [0#u32, 0#u32] (by scalar_tac)
  slist := alloc.vec.Vec.from ([] : List U32) (by scalar_tac)
  pstart := alloc.vec.Vec.from [0#u32, 0#u32] (by scalar_tac)
  plist := alloc.vec.Vec.from ([] : List U32) (by scalar_tac)
}

private theorem intBoxArith_build_segments :
    ssa.verify.build_segments intBoxArithFn = ok intBoxArithSegGraph := by
  unfold ssa.verify.build_segments ssa.verify.build_segments_loop0 ssa.verify.build_segments_loop1
    ssa.verify.build_segments_loop2 ssa.verify.build_segments_loop3
    ssa.verify.build_segments_loop4 ssa.verify.build_segments_loop5
  simp only [intBoxArithFn, k_vec_len1, k_vec_cap, k_vec_new,
    k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok]
  -- loop0: 1 block, 4 instrs
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop0.body,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, intBoxArithBlk0,
    k_vec_len4, k_usize_add 0#usize 4#usize 4#usize rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  -- loop1: blk0 (4 non-failing instrs)
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop1.body,
    show (0#usize < 1#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_vec_len0, lift, bind_ok, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, ssa.verify.build_segments_loop1_loop0]
  -- instr 0..3: all have edge_count = 0
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop1_loop0.body, k_vec_idx0, bind_ok,
    k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, bind_ok, ssa.verify.edge_count, ssa.verify.instr_edge,
    k_u32_add 0#u32 0#u32 0#u32 rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_vec_idx1, bind_ok, 
    k_u32_add 0#u32 0#u32 0#u32 rfl, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_vec_idx2, bind_ok, 
    k_u32_add 0#u32 0#u32 0#u32 rfl, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_vec_idx3, bind_ok, 
    k_u32_add 0#u32 0#u32 0#u32 rfl, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_u32_add 0#u32 1#u32 1#u32 rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_vec_len4, k_cast_usize_u32 4#usize 4#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl,
    k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_new]
  -- loop2: blk0 (4 non-failing instrs, Return term)
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop2.body,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, k_vec_len0, lift,
    k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, ssa.verify.build_segments_loop2_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop2_loop0.body, k_vec_len4,
    show (0#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, ssa.verify.instr_edge,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [
    show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, 
    k_usize_add 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [
    show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok, 
    k_usize_add 2#usize 1#usize 3#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [
    show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok, 
    k_usize_add 3#usize 1#usize 4#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [
    show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    ssa.verify.term_succs, k_vec_new, ssa.verify.build_segments_loop2_loop1]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop2_loop1.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok
    ]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_vec_len0, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append]
  -- loop3: slist empty
  rw [k_vec_resize_u32 2#usize 0#u32 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop3.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]
  -- loop4: 1 node
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop4.body,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx_mut1, k_prod_cases,
    k_u32_add 0#u32 0#u32 0#u32 rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  -- fill, plist, loop5
  rw [k_vec_resize_u32 1#usize 0#u32 (by scalar_tac), bind_ok]
  rw [k_vec_resize_u32 0#usize 0#u32 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop5.body,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, ssa.verify.build_segments_loop5_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.build_segments_loop5_loop0.body,
    k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  rfl

private def intBoxArithVDefs : ssa.verify.Defs := {
  node := alloc.vec.Vec.from [0#u32, 0#u32, 0#u32, 0#u32] (by scalar_tac)
  pos := alloc.vec.Vec.from [0#i64, 1#i64, 2#i64, 3#i64] (by scalar_tac)
}

private theorem k_seg_of_0 : ssa.verify.SegGraph.seg_of intBoxArithSegGraph 0#usize 0#usize = ok 0#u32 := by
  unfold ssa.verify.SegGraph.seg_of intBoxArithSegGraph
  simp only [k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 0#usize 0#usize rfl]
private theorem k_seg_of_1 : ssa.verify.SegGraph.seg_of intBoxArithSegGraph 0#usize 1#usize = ok 0#u32 := by
  unfold ssa.verify.SegGraph.seg_of intBoxArithSegGraph
  simp only [k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx1]
private theorem k_seg_of_2 : ssa.verify.SegGraph.seg_of intBoxArithSegGraph 0#usize 2#usize = ok 0#u32 := by
  unfold ssa.verify.SegGraph.seg_of intBoxArithSegGraph
  simp only [k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 2#usize 2#usize rfl, k_vec_idx2]
private theorem k_seg_of_3 : ssa.verify.SegGraph.seg_of intBoxArithSegGraph 0#usize 3#usize = ok 0#u32 := by
  unfold ssa.verify.SegGraph.seg_of intBoxArithSegGraph
  simp only [k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 3#usize 3#usize rfl, k_vec_idx3]

private theorem intBoxArith_collect_defs :
    ssa.verify.collect_defs intBoxArithFn intBoxArithSegGraph = ok (some intBoxArithVDefs) := by
  unfold ssa.verify.collect_defs ssa.verify.collect_defs_loop
  simp only [intBoxArithFn, intBoxArithSegGraph, k_vec_len4]
  rw [k_vec_resize_u32 4#usize ssa.verify.NONE (by scalar_tac), bind_ok]
  rw [k_vec_resize_i64 4#usize 0#i64 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_none_eq]
  rw [loop.eq_1]; simp only [ssa.verify.collect_defs_loop.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, ssa.verify.def_block, ssa.verify.set_defs,
    ssa.verify.set_defs_loop, k_vec_idx0, bind_ok, intBoxArithBlk0, k_vec_deref]
  rw [loop.eq_1]; simp only [ssa.verify.set_defs_loop.body, k_slice_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    ssa.verify.def_block_loop]
  -- instr 0: ConstSmall 0 3
  rw [loop.eq_1]; simp only [ssa.verify.def_block_loop.body, k_vec_idx0, bind_ok,
    k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte, ssa.verify.def_instr,
    ssa.verify.instr_defs, k_vec_new, k_vec_push0, ssa.verify.SegGraph.seg_of,
    k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 0#usize 0#usize rfl,
    ssa.verify.instr_edge, k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref, lift,
    k_hcast_usize_i64_zero, ssa.verify.set_defs, ssa.verify.set_defs_loop]
  rw [loop.eq_1]; simp only [ssa.verify.set_defs_loop.body, k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, ssa.verify.set_def, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_len4, show ¬ (0#usize ≥ 4#usize) by decide, k_vec_idx0, k_none_eq,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_vec_idx_mut0, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases
    ]
  -- instr 1: BoxI64 1 0
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_idx1, 
    k_usize_add 0#usize 1#usize 1#usize rfl, 
    k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref, k_hcast_usize_i64_1
    ]
  rw [loop.eq_1]; simp only [k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl,
    k_vec_len4, show ¬ (1#usize ≥ 4#usize) by decide, k_vec_idx1,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_vec_idx_mut1, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- instr 2: ConstSmall 2 4
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_idx2, 
    k_usize_add 0#usize 2#usize 2#usize rfl, 
    k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref, k_hcast_usize_i64_2
    ]
  rw [loop.eq_1]; simp only [k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 2#u32 2#usize rfl,
    k_vec_len4, show ¬ (2#usize ≥ 4#usize) by decide, k_vec_idx2,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_vec_idx_mut2, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  -- instr 3: Add 3 1 2 none
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_idx3, 
    k_usize_add 0#usize 3#usize 3#usize rfl, 
    k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref, k_hcast_usize_i64_3
    ]
  rw [loop.eq_1]; simp only [k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 3#u32 3#usize rfl,
    k_vec_len4, show ¬ (3#usize ≥ 4#usize) by decide, k_vec_idx3,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_vec_idx_mut3, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases
    ]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rfl

private theorem intBoxArith_dominators :
    ssa.verify.dominators intBoxArithSegGraph =
      ok (alloc.vec.Vec.from [0#u32] (by scalar_tac),
          alloc.vec.Vec.from [0#u32] (by scalar_tac)) := by
  unfold ssa.verify.dominators ssa.verify.SegGraph.nodes ssa.verify.dominators_loop0
    ssa.verify.dominators_loop1 ssa.verify.dominators_loop2
  simp only [intBoxArithSegGraph, k_vec_len2, k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok]
  rw [k_vec_resize_u32 1#usize ssa.verify.NONE (by scalar_tac), bind_ok]
  rw [k_vec_resize_bool 1#usize false (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_vec_cap, k_vec_new, k_vec_idx0, bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_vec_idx_mut0, bind_ok, k_prod_cases, k_none_eq]
  -- loop0 iter 1: sp=1, (0, 0) -> pop, post=[0]
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop0.body,
    show (1#usize > 0#usize) by decide, ↓reduceIte, k_usize_sub 1#usize 1#usize 0#usize rfl,
    bind_ok, k_vec_idx0, k_prod_cases, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx1, show ¬ (0#u32 < 0#u32) by decide]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, bind_ok]
  -- loop0 iter 2: sp=0 -> done
  rw [loop.eq_1]; simp only [show ¬ (0#usize > 0#usize) by decide, ↓reduceIte, bind_ok, k_vec_len1]
  -- loop1 iter 1: i=1 -> rpo=[0]
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop1.body,
    show (1#usize > 0#usize) by decide, ↓reduceIte, k_usize_sub 1#usize 1#usize 0#usize rfl,
    bind_ok, k_vec_len0, k_vec_idx0, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut0,
    k_prod_cases, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (0#usize > 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2 iter 1: changed=true -> inner loop starts at i=1, 1 < 1 false -> changed=false
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop2.body, ↓reduceIte,
    ssa.verify.dominators_loop2_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.dominators_loop2_loop0.body, k_vec_len1,
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]

private theorem intBoxArith_dom_intervals :
    ssa.verify.dom_intervals (Slice.from [0#u32] (by scalar_tac)) =
      ok (alloc.vec.Vec.from [0#u32] (by scalar_tac),
          alloc.vec.Vec.from [1#u32] (by scalar_tac)) := by
  unfold ssa.verify.dom_intervals ssa.verify.dom_intervals_loop0 ssa.verify.dom_intervals_loop1
  simp only [k_slice_len1]
  rw [k_vec_resize_u32 1#usize ssa.verify.NONE (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_none_eq]
  rw [loop.eq_1]; simp only [ssa.verify.dom_intervals_loop0.body,
    show ¬ (1#usize > 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_vec_new, k_vec_idx0]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_u32_add 0#u32 1#u32 1#u32 rfl, k_vec_idx_mut0, k_prod_cases, bind_ok]
  -- loop1 iter 1: sp=1, (0, NONE) -> postn[0]:=1, clock=2
  rw [loop.eq_1]; simp only [ssa.verify.dom_intervals_loop1.body,
    show (1#usize > 0#usize) by decide, ↓reduceIte, k_usize_sub 1#usize 1#usize 0#usize rfl,
    bind_ok, k_vec_idx0, k_prod_cases, k_none_eq,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut0, k_u32_add 1#u32 1#u32 2#u32 rfl]
  rw [loop.eq_1]; simp only [show ¬ (0#usize > 0#usize) by decide, ↓reduceIte, bind_ok]

private def intBoxArithDomInfo : ssa.verify.DomInfo := {
  def_node := intBoxArithVDefs.node
  def_pos := intBoxArithVDefs.pos
  pre := alloc.vec.Vec.from [0#u32] (by scalar_tac)
  post := alloc.vec.Vec.from [1#u32] (by scalar_tac)
}

private theorem intBoxArith_check_all_uses :
    ssa.verify.check_all_uses intBoxArithFn intBoxArithSegGraph intBoxArithDomInfo = ok 0#u8 := by
  unfold ssa.verify.check_all_uses ssa.verify.check_all_uses_loop
  simp only [ssa.verify.VERIFY_OK]
  rw [loop.eq_1]; simp only [ssa.verify.check_all_uses_loop.body, intBoxArithFn, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, ssa.verify.check_block_uses,
    ssa.verify.check_block_uses_loop]
  -- instr 0: ConstSmall 0 3 (no uses)
  rw [loop.eq_1]; simp only [ssa.verify.check_block_uses_loop.body, k_vec_idx0, bind_ok,
    intBoxArithBlk0, k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte,
    ssa.verify.VERIFY_OK, ssa.verify.check_instr_uses, ssa.verify.instr_uses, k_vec_new,
    intBoxArithSegGraph, ssa.verify.SegGraph.seg_of, k_cast_u32_usize 0#u32 0#usize rfl,
    k_usize_add 0#usize 0#usize 0#usize rfl, k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref, lift,
    k_hcast_usize_i64_zero, ssa.verify.check_uses, ssa.verify.check_uses_loop]
  rw [loop.eq_1]; simp only [ssa.verify.check_uses_loop.body, k_slice_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, ssa.verify.VERIFY_OK,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, ssa.verify.instr_edge,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- instr 1: BoxI64 1 0 (uses [0])
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_idx1, k_vec_push0,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref, 
    k_hcast_usize_i64_1]
  rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, ssa.verify.check_use, intBoxArithDomInfo, intBoxArithVDefs, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, k_vec_len4, show ¬ (0#usize ≥ 4#usize) by decide,
    k_vec_idx0, k_none_eq, show ¬ (0#u32 = 4294967295#u32) by decide,
    show ¬ (0#i64 ≥ 1#i64) by decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    ssa.verify.VERIFY_OK, show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- instr 2: ConstSmall 2 4 (no uses)
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    k_vec_idx2, 
    k_cast_u32_usize 0#u32 0#usize rfl,
    k_usize_add 0#usize 2#usize 2#usize rfl, k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref, 
    k_hcast_usize_i64_2]
  rw [loop.eq_1]; simp only [k_slice_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, 
    k_usize_add 2#usize 1#usize 3#usize rfl]
  -- instr 3: Add 3 1 2 none (uses [1, 2])
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    k_vec_idx3, 
    k_vec_push1, k_cast_u32_usize 0#u32 0#usize rfl,
    k_usize_add 0#usize 3#usize 3#usize rfl, k_u32_add 0#u32 0#u32 0#u32 rfl, k_vec_deref, 
    k_hcast_usize_i64_3]
  rw [loop.eq_1]; simp only [k_slice_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl,
    show ¬ (1#usize ≥ 4#usize) by decide, k_vec_idx1,
    show ¬ (0#u32 = 4294967295#u32) by decide, 
    show ¬ (1#i64 ≥ 3#i64) by decide, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_slice_idx1, bind_ok, k_cast_u32_usize 2#u32 2#usize rfl,
    show ¬ (2#usize ≥ 4#usize) by decide, k_vec_idx2,
    show ¬ (0#u32 = 4294967295#u32) by decide, 
    show ¬ (2#i64 ≥ 3#i64) by decide, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, 
    k_usize_add 3#usize 1#usize 4#usize rfl]
  -- term: Return [3]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, k_vec_idx0,
    ssa.verify.term_uses, ssa.verify.extend_vals, BeamcProofs.Opt.Extracted.Bsm.extend_from_slice_valId_new_eq,
    k_vec_deref, ssa.verify.term_node, k_vec_len4, show ¬ (4#usize = 0#usize) by decide, lift,
    k_usize_sub 4#usize 1#usize 3#usize rfl, k_vec_idx3, ssa.verify.instr_edge,
    ssa.verify.SegGraph.seg_of, k_cast_u32_usize 0#u32 0#usize rfl,
    k_usize_add 0#usize 3#usize 3#usize rfl, k_u32_add 0#u32 0#u32 0#u32 rfl, k_hcast_usize_i64_4]
  rw [loop.eq_1]; simp only [k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_cast_u32_usize 3#u32 3#usize rfl,
    show ¬ (3#usize ≥ 4#usize) by decide, k_vec_idx3,
    show ¬ (0#u32 = 4294967295#u32) by decide, 
    show ¬ (3#i64 ≥ 4#i64) by decide, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u8 : U8) != 0#u8) = false by decide, Bool.false_eq_true, ssa.verify.check_term_edges
    ]
  rw [loop.eq_1]; simp only [
    ssa.verify.same_type, ssa.same_val_type]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok
    ]
  simp only [ssa.verify.VERIFY_OK]

private theorem intBoxArith_check_dom_certificate :
    ssa.verify.check_dom_certificate intBoxArithSegGraph
      (Slice.from [0#u32] (by scalar_tac))
      (Slice.from [0#u32] (by scalar_tac))
      (Slice.from [1#u32] (by scalar_tac)) = ok true := by
  unfold ssa.verify.check_dom_certificate ssa.verify.SegGraph.nodes ssa.verify.check_dom_tree
    ssa.verify.check_dom_tree_loop0 ssa.verify.check_dom_tree_loop1
    ssa.verify.check_dom_certificate_loop
  simp only [intBoxArithSegGraph, k_slice_len1, k_vec_len2,
    k_usize_sub 2#usize 1#usize 1#usize rfl, bind_ok,
    show ((1#usize : Usize) != 1#usize) = false by decide, Bool.false_eq_true, ↓reduceIte,
    show ¬ (1#usize = 0#usize) by decide, lift, k_none_eq,
    show ¬ (1#usize > UScalar.cast .Usize 4294967295#u32) by scalar_tac, k_slice_idx0,
    show ((0#u32 : U32) != 0#u32) = false by decide, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [k_vec_resize_u32 2#usize 4294967295#u32 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  -- loop0: node 0
  rw [loop.eq_1]; simp only [ssa.verify.check_dom_tree_loop0.body,
    show (0#usize < 1#usize) by decide, ↓reduceIte, lift, bind_ok, k_vec_deref_mut, k_prod_cases,
    ssa.verify.record_dom_interval, k_slice_idx0, k_none_eq,
    show ¬ (0#u32 = 4294967295#u32) by decide, show ¬ (1#u32 = 4294967295#u32) by decide,
    show ¬ (0#u32 ≥ 1#u32) by decide, k_cast_u32_usize 1#u32 1#usize rfl,
    k_cast_u32_usize 0#u32 0#usize rfl, k_slice_len2, show ¬ (1#usize ≥ 2#usize) by decide,
    show ((4294967295#u32 : U32) != 4294967295#u32) = false by decide, Bool.false_eq_true,
    k_slice_idx1, k_cast_usize_u32 0#usize 0#u32 rfl, k_slice_update0, k_slice_update1,
    k_usize_add 0#usize 1#usize 1#usize rfl, Bool.true_and, Slice.from_val]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop1: time 0, 1
  rw [loop.eq_1]; simp only [ssa.verify.check_dom_tree_loop1.body, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    ssa.verify.check_dom_event, k_none_eq, show ¬ (0#u32 = 4294967295#u32) by decide, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, k_slice_idx0, decide_true, k_prod_cases, Bool.true_and,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    show ¬ (0#u32 = 4294967295#u32) by decide, k_cast_u32_usize 0#u32 0#usize rfl, k_slice_idx0,
    show ¬ (0#usize = 1#usize) by decide, show ((0#u32 : U32) != 0#u32) = false by decide,
    Bool.false_eq_true, k_prod_cases, Bool.true_and, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    decide_true]
  -- check_dom_certificate_loop: node 0 (0 successors)
  rw [loop.eq_1]; simp only [ssa.verify.check_dom_certificate_loop.body, k_slice_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, ssa.verify.check_dom_successors, k_slice_idx0,
    bind_ok, k_none_eq, show ¬ (0#u32 = 4294967295#u32) by decide, k_vec_idx0, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, ssa.verify.check_dom_successors_loop]
  rw [loop.eq_1]; simp only [ssa.verify.check_dom_successors_loop.body,
    k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok, k_vec_idx1, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    Bool.true_and]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]

private theorem intBoxArith_uncharged_succs_blk0 :
    ssa.verify.uncharged_succs intBoxArithBlk0 (alloc.vec.Vec.new U32) =
      ok (alloc.vec.Vec.from ([] : List U32) (by scalar_tac)) := by
  unfold ssa.verify.uncharged_succs ssa.verify.first_charge ssa.verify.first_charge_loop
    ssa.verify.uncharged_succs_loop0
  simp only [intBoxArithBlk0, k_vec_len4, k_vec_new]
  rw [loop.eq_1]; simp only [ssa.verify.first_charge_loop.body,
    show (0#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl]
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
    ↓reduceIte, k_vec_idx1, bind_ok, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, show (4#usize ≥ 2#usize) by decide,
    ↓reduceIte, k_vec_idx2, bind_ok, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, show (4#usize ≥ 3#usize) by decide,
    ↓reduceIte, k_vec_idx3, bind_ok, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_vec_len4, show (4#usize ≥ 4#usize) by decide, ssa.verify.term_succs, ssa.verify.uncharged_succs_loop1]
  rw [loop.eq_1]; simp only [ssa.verify.uncharged_succs_loop1.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]

private theorem intBoxArith_check_reductions :
    ssa.verify.check_reductions intBoxArithFn = ok 0#u8 := by
  unfold ssa.verify.check_reductions ssa.verify.check_reductions_loop0
    ssa.verify.check_reductions_loop1 ssa.verify.check_reductions_loop2
    ssa.verify.check_positions ssa.verify.check_positions_loop0
  simp only [intBoxArithFn, k_vec_len1, k_vec_cap]
  rw [k_vec_resize_u32 1#usize 0#u32 (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_vec_new]
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop0.body,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    intBoxArith_uncharged_succs_blk0, ssa.verify.check_reductions_loop0_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop0_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [k_vec_resize_u32 1#usize ssa.verify.NONE (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate, k_none_eq]
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop1.body,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    lift, k_cast_usize_u32 0#usize 0#u32 rfl,
    k_vec_idx_mut0, k_prod_cases]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.nil_append, k_usize_add 0#usize 1#usize 1#usize rfl, k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_vec_len0, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop2.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, 
    ssa.verify.check_reductions_loop2_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.check_reductions_loop2_loop0.body, k_vec_idx0, bind_ok,
    k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_len1, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    ssa.verify.VERIFY_OK]
  rw [loop.eq_1]; simp only [ssa.verify.check_positions_loop0.body,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_deref, k_slice_idx0, k_vec_idx0, bind_ok,
    k_none_eq, show ¬ (0#u32 = 4294967295#u32) by decide, intBoxArith_uncharged_succs_blk0,
    ssa.verify.check_positions_loop0_loop0]
  rw [loop.eq_1]; simp only [ssa.verify.check_positions_loop0_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]

/-- Pure-Lean kernel proof that the production SSA verifier accepts `intBoxArithFn`. -/
theorem intBoxArith_verify_code :
    ssa.verify.verify_code intBoxArithFn = ok 0#u8 := by
  unfold ssa.verify.verify_code
  rw [intBoxArith_check_header, bind_ok]
  simp only [ssa.verify.VERIFY_OK, show ((0#u8 : U8) != 0#u8) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  rw [intBoxArith_build_segments, bind_ok]
  rw [intBoxArith_collect_defs, bind_ok]
  dsimp only
  rw [intBoxArith_dominators, bind_ok]
  rw [k_prod_cases, k_vec_deref]
  rw [intBoxArith_dom_intervals, bind_ok]
  rw [k_prod_cases]
  have hdom : ∀ h1 h2,
      (ssa.verify.DomInfo.mk intBoxArithVDefs.node intBoxArithVDefs.pos
        (alloc.vec.Vec.from [0#u32] h1)
        (alloc.vec.Vec.from [1#u32] h2)) =
      intBoxArithDomInfo := fun _ _ => rfl
  rw [hdom, intBoxArith_check_all_uses, bind_ok]
  simp only [show ((0#u8 : U8) != 0#u8) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  rw [k_vec_deref, k_vec_deref, intBoxArith_check_dom_certificate, bind_ok]
  simp only [↓reduceIte]
  exact intBoxArith_check_reductions

/-! ### 4. Pure-Lean kernel proof of `opt.cfg.def_sites`, `ExecutableRun`, and `opt.facts.check_function` -/

private theorem intBoxArith_def_sites :
    opt.cfg.def_sites intBoxArithFn = ok intBoxArithDefs := by
  unfold opt.cfg.def_sites
  simp only [intBoxArithFn, k_vec_len4]
  rw [k_vec_resize4 opt.cfg.DefSite.Insts.CoreCloneClone .Undef rfl, bind_ok]
  unfold opt.cfg.def_sites_loop0
  rw [loop.eq_1]; simp only [opt.cfg.def_sites_loop0.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, intBoxArithBlk0]
  unfold opt.cfg.def_sites_loop0_loop0
  rw [loop.eq_1]; simp only [opt.cfg.def_sites_loop0_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  unfold opt.cfg.def_sites_loop0_loop1
  -- instr 0
  rw [loop.eq_1]; simp only [opt.cfg.def_sites_loop0_loop1.body, k_vec_len4,
    show (0#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, opt.ir.instr_defs,
    k_vec_new, k_vec_resize_zero ssa.ValId.Insts.CoreCloneClone _ _ rfl, k_vec_push0]
  unfold opt.cfg.def_sites_loop0_loop1_loop0
  rw [loop.eq_1]; simp only [opt.cfg.def_sites_loop0_loop1_loop0.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, opt.cfg.set_def,
    k_cast_u32_usize 0#u32 0#usize rfl, k_vec_len4, show ¬ (0#usize ≥ 4#usize) by decide,
    k_vec_idx_mut0, k_defsite_eq_undef, k_cast_usize_u32 0#usize 0#u32 rfl,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases, lift]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  -- instr 1
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok
    ]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len4,
    show ¬ (1#usize ≥ 4#usize) by decide, k_vec_idx_mut1, k_defsite_eq_undef,
    k_cast_usize_u32 1#usize 1#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl,
    k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  -- instr 2
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok
    ]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_vec_idx2, bind_ok, k_cast_u32_usize 2#u32 2#usize rfl, k_vec_len4,
    show ¬ (2#usize ≥ 4#usize) by decide, k_vec_idx_mut2, k_defsite_eq_undef,
    k_cast_usize_u32 2#usize 2#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl,
    k_add_usize 2#usize 1#usize 3#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  -- instr 3
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok
    ]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_vec_idx3, bind_ok, k_cast_u32_usize 3#u32 3#usize rfl, k_vec_len4,
    show ¬ (3#usize ≥ 4#usize) by decide, k_vec_idx_mut3, k_defsite_eq_undef,
    k_cast_usize_u32 3#usize 3#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl,
    k_add_usize 3#usize 1#usize 4#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  rfl

private theorem intBoxArith_execRun :
    ExecutableRun intBoxArithFn intBoxArithDefs.deref intBoxArithValFacts.deref
      (fun b => bmem intBoxArithBit0 b = true) [] := by
  have hnoEdge : ∀ b, ¬ ExecutableEdge intBoxArithFn intBoxArithDefs.deref
      intBoxArithValFacts.deref 0 b := by
    intro b ⟨_, blk, hblk, hcase⟩
    simp [intBoxArithFn] at hblk; subst hblk
    rcases hcase with ⟨ins, hins, dst, _, hse⟩ | ⟨arm, dst, arms, _, _, harms, hmem, _, _⟩
    · simp [intBoxArithBlk0] at hins
      rcases hins with rfl | rfl | rfl | rfl <;> simp [opt.ir.instr_side_exit] at hse
    · simp only [intBoxArithBlk0, opt.ir.term_arms, Result.ok.injEq] at harms
      subst harms; simp [alloc.vec.Vec.new] at hmem
  exact ExecutableRun.pop (ExecutableRun.entry (by simp [intBoxArithFn]))
    (fun b => by rw [k_bmem_bit0_iff]; exact ⟨fun h => Or.inl h, fun h => h.elim id (fun he => False.elim (hnoEdge b he))⟩)
    (fun b => by simp [hnoEdge b])

/-- Pure-Lean kernel proof that production `opt.facts.check_function` accepts `intBoxArithProg`
with `SmallInt 3 3`, `SmallInt 3 3` (forwarded through `BoxI64`), `SmallInt 4 4`, `SmallInt 7 7`. -/
theorem intBoxArith_check_function :
    opt.facts.check_function intBoxArithProg 0#usize intBoxArithDefs.deref
      intBoxArithFacts intBoxArithEmptyMarks = ok (false, intBoxArithEmptyMarks) := by
  unfold opt.facts.check_function opt.facts.check_function_loop
  simp only [intBoxArithProg, intBoxArithFacts, k_bitset_contains_bit0_zero, bind_ok, ↓reduceIte,
    k_vec_idx0, intBoxArithFn, k_vec_len1]
  rw [loop.eq_1]; simp only [opt.facts.check_function_loop.body,
    show (0#usize < 1#usize) by decide, ↓reduceIte, opt.facts.check_block_at,
    k_vec_idx0, bind_ok, k_bitset_contains_bit0_zero, opt.facts.check_block_facts,
    opt.facts.check_block_facts_loop, intBoxArithBlk0]
  -- instr 0: ConstSmall 0 3
  rw [loop.eq_1]; simp only [opt.facts.check_block_facts_loop.body, k_vec_len4,
    show (0#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    opt.facts.check_instr_facts, opt.facts.transfer, k_vec_new, k_vec_push0,
    opt.ir.instr_defs, 
    opt.facts.check_instr_facts_loop]
  rw [loop.eq_1]; simp only [opt.facts.check_instr_facts_loop.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl, intBoxArithValFacts, k_vec_deref, opt.facts.get,
    k_slice_len4, show (0#usize < 4#usize) by decide, k_slice_idx0, opt.facts.leq,
    show (3#i64 ≤ 3#i64) by decide, decide_true, k_usize_add 0#usize 1#usize 1#usize rfl]
  simp only [k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true]
  -- instr 1: BoxI64 1 0 (forwards SmallInt 3 3!)
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 0#u32 0#usize rfl, show (0#usize < 4#usize) by decide,
    k_slice_idx0, opt.facts.int_range, core.option.Option.is_some, Option.isSome_some
    ]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, 
    show (1#usize < 4#usize) by decide, k_slice_idx1, 
    show (3#i64 ≤ 3#i64) by decide, decide_true, k_usize_add 0#usize 1#usize 1#usize rfl]
  simp only [k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  -- instr 2: ConstSmall 2 4
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok
    ]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_cast_u32_usize 2#u32 2#usize rfl, 
    show (2#usize < 4#usize) by decide, k_slice_idx2, 
    show (4#i64 ≤ 4#i64) by decide, decide_true, k_usize_add 0#usize 1#usize 1#usize rfl]
  simp only [k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  -- instr 3: Add 3 1 2 none
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 2#u32 2#usize rfl,
    show (1#usize < 4#usize) by decide, show (2#usize < 4#usize) by decide,
    k_slice_idx1, k_slice_idx2, Option.isSome_none, Bool.false_eq_true,
    k_arith_fact_3_4  
    ]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_cast_u32_usize 3#u32 3#usize rfl, 
    show (3#usize < 4#usize) by decide, k_slice_idx3, 
    show (7#i64 ≤ 7#i64) by decide, decide_true, k_usize_add 0#usize 1#usize 1#usize rfl]
  simp only [k_prod_cases, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true, k_usize_add 3#usize 1#usize 4#usize rfl]
  -- end of instrs -> check_edges + check_term_facts
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_bitset_contains_bit0_zero, opt.facts.check_edges, opt.ir.term_arms, k_vec_new,
    opt.facts.check_edges_loop]
  rw [loop.eq_1]; simp only [opt.facts.check_edges_loop.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases, Bool.false_eq_true,
    opt.facts.check_term_facts, k_vec_idx0, opt.facts.check_term_facts_loop0]
  rw [loop.eq_1]; simp only [opt.facts.check_term_facts_loop0.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 3#u32 3#usize rfl, k_vec_deref, opt.facts.get, k_slice_len4,
    show (3#usize < 4#usize) by decide, k_slice_idx3, opt.facts.leq, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    Bool.false_eq_true]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]

/-! ### 5. Pure-Lean kernel evaluation of `opt.unbox.unbox_ints intBoxArithProg 0#usize intBoxArithFacts` -/

private def intBoxArithInEdges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32)) :=
  alloc.vec.Vec.from [alloc.vec.Vec.from ([] : List (U32 × U32)) (by scalar_tac)] (by scalar_tac)

private def intBoxArithKinds : Kinds :=
  alloc.vec.Vec.from
    [.No, .Box 0#u32, .Const 4#i64, .Arith 0#u8 1#u32 2#u32] (by scalar_tac)

private theorem k_intBoxArith_in_edges :
    opt.rewrite.in_edges intBoxArithFn = ok intBoxArithInEdges := by
  unfold opt.rewrite.in_edges
  simp only [intBoxArithFn, k_vec_len1, k_vec_with_capacity]
  unfold opt.rewrite.in_edges_loop0
  rw [loop.eq_1]; simp only [opt.rewrite.in_edges_loop0.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_new, k_vec_push0, bind_ok,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  unfold opt.rewrite.in_edges_loop1
  rw [loop.eq_1]; simp only [opt.rewrite.in_edges_loop1.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_resize_zero (BuiltinClone (U32 × ssa.BlockId)) _ _ rfl,
    k_vec_idx0, bind_ok, intBoxArithBlk0, opt.ir.term_arms, k_vec_new]
  unfold opt.rewrite.in_edges_loop1_loop0
  rw [loop.eq_1]; simp only [opt.rewrite.in_edges_loop1_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  rfl

private theorem k_kind_ne_box_no (r : U32) :
    core.cmp.PartialEq.ne.trait_default opt.unbox.Kind.Insts.CoreCmpPartialEqKind
      (.Box r) .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (1#isize = 0#isize) by scalar_tac]

private theorem k_kind_ne_const_no (c : I64) :
    core.cmp.PartialEq.ne.trait_default opt.unbox.Kind.Insts.CoreCmpPartialEqKind
      (.Const c) .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (2#isize = 0#isize) by scalar_tac]

private theorem k_kind_ne_arith_no (op : U8) (l r : U32) :
    core.cmp.PartialEq.ne.trait_default opt.unbox.Kind.Insts.CoreCmpPartialEqKind
      (.Arith op l r) .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (3#isize = 0#isize) by scalar_tac]

private theorem k_kind_eq_no_no :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq .No .No = ok true := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant; simp

private theorem k_kind_eq_box_param (r : U32) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Box r) .Param = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (1#isize = 6#isize) by scalar_tac]

private theorem k_kind_eq_const_param (c : I64) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Const c) .Param = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (2#isize = 6#isize) by scalar_tac]

private theorem k_kind_eq_arith_param (op : U8) (l r : U32) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Arith op l r) .Param = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (3#isize = 6#isize) by scalar_tac]

private theorem k_kind_eq_no_param :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq .No .Param = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (0#isize = 6#isize) by scalar_tac]

private theorem k_kind_eq_box_fix (r : U32) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Box r) .Fix = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (1#isize = 7#isize) by scalar_tac]

private theorem k_kind_eq_const_fix (c : I64) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Const c) .Fix = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (2#isize = 7#isize) by scalar_tac]

private theorem k_kind_eq_arith_fix (op : U8) (l r : U32) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Arith op l r) .Fix = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (3#isize = 7#isize) by scalar_tac]

private theorem k_valtype_ne_i64_term :
    core.cmp.PartialEq.ne.trait_default ssa.ValType.Insts.CoreCmpPartialEqValType
      .I64 .Term = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    ssa.ValType.Insts.CoreCmpPartialEqValType ssa.ValType.Insts.CoreCmpPartialEqValType.eq
    ssa.ValType.read_discriminant
  simp [show ¬ (1#isize = 0#isize) by scalar_tac]

private theorem k_valtype_ne_term_term :
    core.cmp.PartialEq.ne.trait_default ssa.ValType.Insts.CoreCmpPartialEqValType
      .Term .Term = ok false := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    ssa.ValType.Insts.CoreCmpPartialEqValType ssa.ValType.Insts.CoreCmpPartialEqValType.eq
    ssa.ValType.read_discriminant
  simp

private theorem k_valtype_eq_i64_i64 :
    ssa.ValType.Insts.CoreCmpPartialEqValType.eq .I64 .I64 = ok true := by
  unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq ssa.ValType.read_discriminant; simp

private def intBoxArithSuccs : alloc.vec.Vec (alloc.vec.Vec U32) :=
  alloc.vec.Vec.from [alloc.vec.Vec.from ([] : List U32) (by scalar_tac)] (by scalar_tac)

private theorem k_intBoxArith_all_succs :
    opt.cfg.all_succs intBoxArithFn = ok intBoxArithSuccs := by
  unfold opt.cfg.all_succs opt.cfg.Dedup.new
  simp only [intBoxArithFn, k_vec_len1, k_vec_with_capacity]
  rw [k_vec_resize1 core.clone.CloneU32 opt.cfg.NONE rfl, bind_ok]
  simp only [bind_ok]
  unfold opt.cfg.all_succs_loop
  rw [loop.eq_1]; simp only [opt.cfg.all_succs_loop.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, opt.cfg.block_succs_dedup, opt.cfg.Dedup.next_list,
    k_add_u32 0#u32 1#u32 1#u32 rfl, bind_ok,
    show ¬ (1#u32 = opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    opt.cfg.push_block_succs, lift, k_vec_len1, k_cast_usize_u32 1#usize 1#u32 rfl,
    k_vec_idx0, intBoxArithBlk0, k_vec_new]
  unfold opt.cfg.push_block_succs_loop
  rw [loop.eq_1]; simp only [opt.cfg.push_block_succs_loop.body, k_vec_len4,
    show (0#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, opt.ir.instr_side_exit,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_add_usize 2#usize 1#usize 3#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_add_usize 3#usize 1#usize 4#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    opt.cfg.push_term_succs, k_vec_push0]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  rfl

private theorem k_stack_new {α : Type} (inst : core.marker.Copy α) :
    opt.util.Stack.new inst =
      ok { items := alloc.vec.Vec.from ([] : List α) h_len0, len := 0#usize } := by
  unfold opt.util.Stack.new; simp [k_vec_new]

private theorem k_stack_push0 {α : Type} (inst : core.marker.Copy α) (x : α) :
    opt.util.Stack.push inst { items := alloc.vec.Vec.from ([] : List α) h_len0, len := 0#usize } x =
      ok { items := alloc.vec.Vec.from [x] (h_len1 x), len := 1#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_vec_push0, bind_ok,
    k_add_usize 0#usize 1#usize 1#usize rfl]

private theorem k_intBoxArith_post_order :
    opt.cfg.post_order intBoxArithSuccs.deref =
      ok (alloc.vec.Vec.from [0#u32] (h_len1 _)) := by
  obtain ⟨bs0, hbs0, _⟩ := BeamcCore.Opt.InterfProofs.new_spec 1#usize
  obtain ⟨bs1, hbs1, _⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs0 0#usize
  unfold opt.cfg.post_order intBoxArithSuccs
  simp only [k_vec_deref, k_slice_len1, hbs0, bind_ok, show (1#usize > 0#usize) by decide, ↓reduceIte,
    hbs1, k_prod_cases, k_stack_new, k_stack_push0, k_vec_with_capacity]
  unfold opt.cfg.post_order_loop
  rw [loop.eq_1]; simp only [opt.cfg.post_order_loop.body, opt.util.Stack.is_empty,
    show ¬ (1#usize = 0#usize) by decide, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok,
    opt.util.Stack.top_mut, k_sub_usize 1#usize 1#usize 0#usize (by decide) rfl,
    k_vec_idx_mut0, k_prod_cases, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_slice_idx0, k_vec_len0, show ¬ (0#usize < 0#usize) by decide, k_vec_push0,
    opt.util.Stack.take, k_vec_idx0]
  rw [loop.eq_1]; simp only [decide_true, ↓reduceIte, bind_ok]

private theorem k_intBoxArith_cfg :
    ∃ g : opt.cfg.Cfg, opt.cfg.build intBoxArithFn = ok g := by
  unfold opt.cfg.build
  rw [k_intBoxArith_all_succs, bind_ok]
  unfold opt.cfg.build_graph intBoxArithSuccs
  simp only [k_vec_len1]
  rw [k_vec_resize1 core.clone.CloneU32 0#u32 rfl, bind_ok]
  -- loop0
  unfold opt.cfg.build_graph_loop0
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop0.body, show (0#usize < 1#usize) by decide, ↓reduceIte]
  unfold opt.cfg.build_graph_loop0_loop0
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop0_loop0.body, k_vec_idx0, bind_ok, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_vec_with_capacity]
  -- loop1
  unfold opt.cfg.build_graph_loop1
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop1.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, lift, k_vec_with_capacity, k_vec_push0,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  -- loop2
  unfold opt.cfg.build_graph_loop2
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop2.body, show (0#usize < 1#usize) by decide, ↓reduceIte]
  unfold opt.cfg.build_graph_loop2_loop0
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop2_loop0.body, k_vec_idx0, bind_ok, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  -- post_order + reverse_in_place
  have hpo : opt.cfg.post_order (alloc.vec.Vec.from [
      alloc.vec.Vec.from ([] : List U32) h_len0] (h_len1 _)).deref =
      ok (alloc.vec.Vec.from [0#u32] (h_len1 _)) := k_intBoxArith_post_order
  rw [hpo, bind_ok]
  have hrev : opt.cfg.reverse_in_place (Slice.from [0#u32] (h_len1 _)) =
      ok (Slice.from [0#u32] (h_len1 _)) := by
    unfold opt.cfg.reverse_in_place opt.cfg.reverse_in_place_loop
    simp only [k_slice_len1]
    rw [loop.eq_1]; simp only [opt.cfg.reverse_in_place_loop.body,
      k_div_usize 1#usize 2#usize 0#usize (by decide) rfl, bind_ok,
      show ¬ (0#usize < 0#usize) by decide, ↓reduceIte]
  simp only [k_vec_deref_mut, bind_ok, k_prod_cases, hrev, k_slice_val_from]
  -- rpo_index + idom resize
  rw [k_vec_resize1 core.clone.CloneU32 opt.cfg.NONE rfl, bind_ok]
  -- loop3
  unfold opt.cfg.build_graph_loop3
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop3.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut0,
    k_prod_cases, k_cast_usize_u32 0#usize 0#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  -- loop4 (1 node -> inner loop starts at i=1, 1 < 1 false -> changed = false)
  unfold opt.cfg.build_graph_loop4
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop4.body, ↓reduceIte]
  unfold opt.cfg.build_graph_loop4_loop0
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop4_loop0.body, k_vec_len1,
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  -- kid_start resize (2)
  rw [k_vec_resize2 core.clone.CloneU32 0#u32 rfl, bind_ok]
  -- loop5: 0 iters
  unfold opt.cfg.build_graph_loop5
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop5.body, k_vec_len1,
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- loop6: 1 iter
  unfold opt.cfg.build_graph_loop6
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop6.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl, k_vec_idx_mut1,
    k_prod_cases, k_add_u32 0#u32 0#u32 0#u32 rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  -- loop7: 1 iter
  unfold opt.cfg.build_graph_loop7
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop7.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_vec_idx_mut0, k_prod_cases,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_idx1, k_cast_u32_usize 0#u32 0#usize rfl]
  -- kids resize (0)
  rw [k_vec_resize0 core.clone.CloneU32 0#u32 rfl, bind_ok]
  -- loop8: 0 iters
  unfold opt.cfg.build_graph_loop8
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop8.body, k_vec_len1,
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- loop9: 1 node (lo=0, hi=0 -> dom_last[0]=0, pop, done)
  simp only [k_stack_new, bind_ok, k_stack_push0, k_add_u32 0#u32 1#u32 1#u32 rfl]
  unfold opt.cfg.build_graph_loop9
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop9.body, opt.util.Stack.is_empty,
    show ¬ (1#usize = 0#usize) by decide, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok,
    opt.util.Stack.top_mut, k_sub_usize 1#usize 1#usize 0#usize (by decide) rfl,
    k_vec_idx_mut0, k_prod_cases, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_vec_idx1, k_add_u32 0#u32 0#u32 0#u32 rfl,
    show ¬ (0#u32 < 0#u32) by decide, k_sub_u32 1#u32 1#u32 0#u32 (by decide) rfl,
    opt.util.Stack.take]
  rw [loop.eq_1]; simp only [decide_true, ↓reduceIte, bind_ok]
  exact ⟨_, rfl⟩

/-- Pure-Lean kernel proof that `opt.unbox.unbox_ints intBoxArithProg 0#usize intBoxArithFacts`
rewrites `Add 3 1 2 none` using `Kind.Box 0` reuse + `Kind.Const 4` with `count = 1#u32`. -/
theorem intBoxArith_unbox_ints_run :
    opt.unbox.unbox_ints intBoxArithProg 0#usize intBoxArithFacts =
      ok (1#u32, intBoxArithTargetProg, intBoxArithNextFacts) := by
  obtain ⟨g, hg⟩ := k_intBoxArith_cfg
  obtain ⟨bs0, hbs0, hbs0Mem⟩ := BeamcCore.Opt.InterfProofs.new_spec 4#usize
  obtain ⟨bs1, hbs1, hbs1Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs0 1#usize
  obtain ⟨bs2, hbs2, hbs2Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs1 2#usize
  obtain ⟨bs3, hbs3, hbs3Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs2 3#usize
  have hc0 : opt.util.BitSet.contains bs3 0#usize = ok false := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h0 : bmem bs0 0 = false := hbs0Mem 0
    have h1 : bmem bs1 0 = false := by rw [hbs1Mem]; simp [h0]
    have h2 : bmem bs2 0 = false := by rw [hbs2Mem]; simp [h1]
    have h3 : bmem bs3 0 = false := by rw [hbs3Mem]; simp [h2]
    simpa using congrArg Result.ok h3
  have hc1 : opt.util.BitSet.contains bs3 1#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h1 : bmem bs1 1 = true := by rw [hbs1Mem]; simp
    have h2 : bmem bs2 1 = true := by rw [hbs2Mem]; simp [h1]
    have h3 : bmem bs3 1 = true := by rw [hbs3Mem]; simp [h2]
    simpa using congrArg Result.ok h3
  have hc2 : opt.util.BitSet.contains bs3 2#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h2 : bmem bs2 2 = true := by rw [hbs2Mem]; simp
    have h3 : bmem bs3 2 = true := by rw [hbs3Mem]; simp [h2]
    simpa using congrArg Result.ok h3
  have hc3 : opt.util.BitSet.contains bs3 3#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h3 : bmem bs3 3 = true := by rw [hbs3Mem]; simp
    simpa using congrArg Result.ok h3
  unfold opt.unbox.unbox_ints
  simp only [intBoxArithProg, k_vec_idx0, bind_ok]
  rw [intBoxArith_def_sites, bind_ok, k_intBoxArith_in_edges, bind_ok, hg, bind_ok]
  simp only [intBoxArithFn, k_vec_len4]
  rw [k_vec_resize4 opt.unbox.Kind.Insts.CoreCloneClone .No rfl, bind_ok]
  -- loop0: classify v = 0, 1, 2, 3
  unfold opt.unbox.unbox_ints_loop0
  -- v = 0: I64 ≠ Term -> No
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop0.body,
    show (0#usize < 4#usize) by decide, ↓reduceIte, opt.unbox.classify_int_value,
    k_vec_idx0, bind_ok, k_valtype_ne_i64_term, k_vec_idx_mut0, k_prod_cases,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  -- v = 1: Term, BoxI64 1 0 -> Box 0
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_valtype_ne_term_term, Bool.false_eq_true,
    intBoxArithDefs, k_vec_deref, k_slice_idx1, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_idx0, intBoxArithBlk0, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx_mut1, k_prod_cases,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  -- v = 2: Term, ConstSmall 2 4 -> Const 4
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx2, bind_ok, k_valtype_ne_term_term, Bool.false_eq_true,
    k_slice_idx2, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx_mut2, k_prod_cases,
    k_add_usize 2#usize 1#usize 3#usize rfl]
  -- v = 3: Term, Add 3 1 2 none -> Arith 0 1 2
  have harith34 : opt.unbox.arith intBoxArithFacts 0#usize 0#u8 1#u32 2#u32 =
      ok (.Arith 0#u8 1#u32 2#u32) := by
    have hadd : I64.checked_add 3#i64 4#i64 = some 7#i64 := by decide
    unfold opt.unbox.arith opt.unbox.int_fact opt.facts.Facts.val opt.facts.get opt.facts.int_range
      opt.facts.arith_interval
    simp only [intBoxArithFacts, k_vec_idx0, bind_ok, k_vec_deref, lift,
      k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 2#u32 2#usize rfl,
      intBoxArithValFacts, k_slice_len4, show (1#usize < 4#usize) by decide,
      show (2#usize < 4#usize) by decide, k_slice_idx1, k_slice_idx2,
      ↓reduceIte, k_prod_cases, hadd,
      core.option.Option.is_some, Option.isSome_some]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx3, bind_ok, k_valtype_ne_term_term, Bool.false_eq_true,
    k_slice_idx3, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
    k_cast_u32_usize 3#u32 3#usize rfl, harith34, k_vec_idx_mut3, k_prod_cases,
    k_add_usize 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok]
  -- BitSet.new 4
  rw [hbs0, bind_ok]
  -- loop1: seed live set with v = 1 (Box), 2 (Const), 3 (Arith)
  have hkindNeNo : core.cmp.PartialEq.ne.trait_default opt.unbox.Kind.Insts.CoreCmpPartialEqKind
      .No .No = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      opt.unbox.Kind.Insts.CoreCmpPartialEqKind opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq
      opt.unbox.Kind.read_discriminant
    simp
  unfold opt.unbox.unbox_ints_loop1
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop1.body,
    show (0#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    hkindNeNo, Bool.false_eq_true, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_kind_ne_box_no, hbs1, k_prod_cases,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx2, bind_ok, k_kind_ne_const_no, hbs2, k_prod_cases,
    k_add_usize 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx3, bind_ok, k_kind_ne_arith_no, hbs3, k_prod_cases,
    k_add_usize 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2: fixpoint (1 pass, no removals!)
  unfold opt.unbox.unbox_ints_loop2
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop2.body, ↓reduceIte,
    opt.unbox.unbox_ints_loop2_loop0]
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop2_loop0.body,
    show (0#usize < 4#usize) by decide, ↓reduceIte, hc0, bind_ok, Bool.false_eq_true,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte,
    hc2, bind_ok, k_vec_idx2, k_add_usize 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte,
    hc3, bind_ok, k_vec_idx3, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    k_cast_u32_usize 2#u32 2#usize rfl, hc1, hc2, k_prod_cases, k_add_usize 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  -- loop3: interesting = true (v = 3 is Arith!)
  unfold opt.unbox.unbox_ints_loop3
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop3.body,
    show (0#usize < 4#usize) by decide, ↓reduceIte, hc0, bind_ok, Bool.false_eq_true,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, Bool.false_eq_true, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte,
    hc2, bind_ok, k_vec_idx2, Bool.false_eq_true, k_add_usize 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte,
    hc3, bind_ok, k_vec_idx3, k_add_usize 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok]
  -- loop4: used_fix = empty (already rewritten by hbs0 above), any_fix = false
  unfold opt.unbox.unbox_ints_loop4
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop4.body,
    show (0#usize < 4#usize) by decide, ↓reduceIte, hc0, bind_ok, Bool.false_eq_true,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte,
    hc2, bind_ok, k_vec_idx2, k_add_usize 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte,
    hc3, bind_ok, k_vec_idx3, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx1, k_vec_idx2,
    k_kind_eq_box_fix, k_kind_eq_const_fix, Bool.false_eq_true, k_prod_cases,
    k_add_usize 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop5: prune unused Fix (none present -> cu unchanged = bs3)
  unfold opt.unbox.unbox_ints_loop5
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop5.body,
    show (0#usize < 4#usize) by decide, ↓reduceIte, hc0, bind_ok, Bool.false_eq_true,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_kind_eq_box_fix, Bool.false_eq_true,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte,
    hc2, bind_ok, k_vec_idx2, k_kind_eq_const_fix, Bool.false_eq_true,
    k_add_usize 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte,
    hc3, bind_ok, k_vec_idx3, k_kind_eq_arith_fix, Bool.false_eq_true,
    k_add_usize 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok]
  -- shadow allocation (loop6): shadow = [MAX, 0, 4, 5]
  rw [k_vec_resize4 ssa.ValId.Insts.CoreCloneClone core.num.U32.MAX rfl, bind_ok]
  unfold opt.unbox.unbox_ints_loop6
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop6.body,
    show (0#usize < 4#usize) by decide, ↓reduceIte, hc0, bind_ok, Bool.false_eq_true, k_prod_cases,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_vec_idx_mut1, k_prod_cases, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [↓reduceIte,
    hc2, bind_ok, k_vec_idx2, lift, k_cast_usize_u32 2#usize 2#u32 rfl,
    intBoxArithFacts, intBoxArithValFacts,
    opt.facts.Facts.val, k_vec_idx0, k_vec_deref, opt.facts.get, k_cast_u32_usize 2#u32 2#usize rfl,
    k_slice_len4, show (2#usize < 4#usize) by decide, k_slice_idx2, k_vec_idx_mut0,
    opt.rewrite.new_val, k_vec_len4, k_cast_usize_u32 4#usize 4#u32 rfl,
    opt.facts.Facts.push_val, k_prod_cases]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok, k_vec_idx_mut2, k_prod_cases,
    k_add_usize 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte,
    hc3, bind_ok, k_vec_idx3, k_cast_usize_u32 3#usize 3#u32 rfl,
    k_vec_idx0, k_vec_deref, k_cast_u32_usize 3#u32 3#usize rfl,
    k_slice_len5, show (3#usize < 5#usize) by decide, k_slice_idx3, k_vec_idx_mut0,
    k_vec_len5, k_cast_usize_u32 5#usize 5#u32 rfl,
    k_prod_cases]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok, k_vec_idx_mut3, k_prod_cases,
    k_add_usize 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- index_mut function 0
  simp only [k_vec_idx_mut0, bind_ok, k_prod_cases, k_vec_len1]
  -- loop7: rewrite blk0
  unfold opt.unbox.unbox_ints_loop7
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop7.body,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx_mut0, k_vec_idx0, bind_ok,
    k_prod_cases, core.mem.replace, k_vec_len4, k_add_usize 4#usize 2#usize 6#usize rfl,
    k_vec_with_capacity, k_vec_new, k_vec_clone ssa.ValId.Insts.CoreCloneClone _ (fun _ => rfl)]
  unfold opt.unbox.unbox_ints_loop7_loop0
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop7_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  unfold opt.unbox.unbox_ints_loop7_loop1
  -- instr 0: ConstSmall 0 3 (not in cu -> keep)
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop7_loop1.body, k_vec_len4, k_vec_len1,
    ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases,
    ssa.SsaInstr.Insts.CoreCloneClone.clone, ssa.ValId.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneI64.clone, opt.ir.instr_defs, k_vec_new, k_vec_push0,
    lift, k_cast_u32_usize 0#u32 0#usize rfl, show (0#usize < 4#usize) by decide, hc0,
    Bool.false_eq_true, k_add_usize 0#usize 1#usize 1#usize rfl]
  -- instr 1: BoxI64 1 0 (Kind.Box 0 -> keep!)
  rw [loop.eq_1]; simp only [↓reduceIte, k_vec_idx0, k_vec_idx1,
    bind_ok, k_vec_len1, k_prod_cases, 
    k_vec_push1,
    k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 4#usize) by decide, hc1,
    Bool.false_eq_true, k_add_usize 1#usize 1#usize 2#usize rfl]
  -- instr 2: ConstSmall 2 4 (Kind.Const 4 -> keep + ConstSmall 4 4!)
  rw [loop.eq_1]; simp only [↓reduceIte, k_vec_idx0, k_vec_idx2,
    bind_ok, k_vec_len1, k_prod_cases, 
    k_vec_push2, k_vec_push3, k_cast_u32_usize 2#u32 2#usize rfl,
    show (2#usize < 4#usize) by decide, hc2, k_add_usize 2#usize 1#usize 3#usize rfl]
  -- instr 3: Add 3 1 2 none (Kind.Arith 0 1 2 -> Add 5 0 4 none + BoxI64 3 5, count = 1!)
  rw [loop.eq_1]; simp only [↓reduceIte, k_vec_idx0, k_vec_idx3,
    bind_ok, k_vec_len1, 
    ssa.ValId.Insts.CoreCloneClone.clone, core.option.Option.Insts.CoreCloneClone.clone,
    k_cast_u32_usize 3#u32 3#usize rfl,
    show (3#usize < 4#usize) by decide, hc3, 
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 2#u32 2#usize rfl,
    k_vec_idx1, k_vec_idx2]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_add_u32 0#u32 1#u32 1#u32 rfl,
    k_add_usize 3#usize 1#usize 4#usize rfl, bind_ok, k_prod_cases, ↓reduceIte]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases
    ]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop8: blankMasks = [[]]
  unfold opt.unbox.unbox_ints_loop8
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop8.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, opt.unbox.edge_len, k_vec_idx0, bind_ok, k_vec_len0]
  rw [k_vec_resize0 core.clone.CloneBool false rfl, bind_ok]
  simp only [k_vec_push0, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok 
    ]
  -- loop9: no params -> masks unchanged
  unfold opt.unbox.unbox_ints_loop9
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop9.body, show (0#usize < 4#usize) by decide,
    ↓reduceIte, hc0, bind_ok, Bool.false_eq_true, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_kind_eq_box_param, Bool.false_eq_true,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte,
    hc2, bind_ok, k_vec_idx2, k_kind_eq_const_param, Bool.false_eq_true,
    k_add_usize 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte,
    hc3, bind_ok, k_vec_idx3, k_kind_eq_arith_param, Bool.false_eq_true,
    k_add_usize 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok]
  -- loop10: rewrite terminators (Return [3] unchanged)
  unfold opt.unbox.unbox_ints_loop10
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop10.body, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx_mut0, opt.unbox.remap_terminator, opt.ir.term_arms, k_vec_new,
    opt.unbox.remap_terminator_loop, bind_ok, k_prod_cases, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [opt.unbox.remap_terminator_loop.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  rfl

/-! ### 6. FullSSA projections & Verified-Entry `ProductionOptStage` instantiation -/

def intBoxArithSource : FullSsa.Program :=
  (CoreToFullSsa.program (funIndex := none) intBoxArithProg noExternal).get (by decide)

def intBoxArithTarget : FullSsa.Program :=
  (CoreToFullSsa.program (funIndex := none) intBoxArithTargetProg noExternal).get (by decide)

private theorem intBoxArith_source_proj :
    CoreToFullSsa.program (funIndex := none) intBoxArithProg noExternal = some intBoxArithSource := by
  simp [intBoxArithSource]

private theorem intBoxArith_target_proj :
    CoreToFullSsa.program (funIndex := none) intBoxArithTargetProg noExternal = some intBoxArithTarget := by
  simp [intBoxArithTarget]

/-- **End-to-end verified-entry `ProductionOptStage` instantiation for `opt.unbox.unbox_ints`**,
discharging BOTH `IntBoxReuseDom` (from `ssa.verify.verify_code`) and `IntFactsInductive`
(from `opt.facts.check_function` with `.BoxI64` range forwarding and `SmallInt` arithmetic),
verified purely in the Lean kernel with 0 `sorry`, 0 `native_decide`, 0 `cbv`. -/
theorem intBoxArith_productionOptStage_verified (contract : ProgramPassContract) :
    ProductionOptStage contract intBoxArithSource intBoxArithTarget :=
  ProductionOptStage.ofUnboxIntsCheckFn
    intBoxArith_unbox_ints_run intBoxArith_source_proj intBoxArith_target_proj
    (idMatchesIndex := by
      intro i f hf
      cases i with
      | zero => simp [intBoxArithProg] at hf; subst hf; rfl
      | succ k => simp [intBoxArithProg] at hf)
    (entryParamLenEq := by
      intro f eb hf heb
      simp [intBoxArithProg] at hf; subst hf
      simp [intBoxArithFn] at heb; subst heb
      simp [intBoxArithFn, intBoxArithBlk0])
    (exportArityFi := by
      intro m n a id hexp _ f hf
      simp [intBoxArithProg] at hf; subst hf
      rw [CoreToFullSsa.programLink_exportId] at hexp
      simp [intBoxArithProg] at hexp
      exact hexp.2.2.1)
    (externalNoMod := by intro f _ n a pc h; cases h)
    (valTypesBound := by
      intro f hf; simp [intBoxArithProg] at hf; subst hf; simp [intBoxArithFn])
    (defsUnique := by
      intro f hf; simp [intBoxArithProg] at hf; subst hf
      simp [intBoxArithFn, intBoxArithBlk0, verifierBlockDefinitions, verifierDestinations])
    (hverify := by
      intro f hf; simp [intBoxArithProg] at hf; subst hf; exact intBoxArith_verify_code)
    (hinstrSumBound := by
      intro f hf; simp [intBoxArithProg] at hf; subst hf; simp [intBoxArithFn, intBoxArithBlk0])
    (hcheckFn := by
      intro f hf; simp [intBoxArithProg] at hf; subst hf
      exact ⟨intBoxArithDefs, intBoxArithValFacts, intBoxArithBit0,
        intBoxArithEmptyMarks, intBoxArithEmptyMarks,
        intBoxArith_def_sites, rfl, rfl, (k_bmem_bit0_iff 0).mpr rfl,
        intBoxArith_execRun, intBoxArith_check_function⟩)
    (hfailInBounds := by
      intro f hf b blk pos ins fb hblk hins hfail
      simp [intBoxArithProg] at hf; subst hf
      cases b with
      | succ _ => simp [intBoxArithFn] at hblk
      | zero =>
        simp [intBoxArithFn] at hblk; subst hblk
        have hmem := List.mem_of_getElem? hins
        simp [intBoxArithBlk0] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> cases hfail)
    (hi64Entry := by
      intro f hf eb pV heb hpV
      simp [intBoxArithProg] at hf; subst hf
      simp [intBoxArithFn] at heb; subst heb
      simp [intBoxArithBlk0] at hpV)
    (hi64Unbox := by
      intro f hf b blk hblk dst src fail hmem
      simp [intBoxArithProg] at hf; subst hf
      cases b with
      | succ _ => simp [intBoxArithFn] at hblk
      | zero =>
        simp [intBoxArithFn] at hblk; subst hblk
        simp [intBoxArithBlk0] at hmem)
    (hi64Other := by
      intro f hf b blk ins hblk hmem hnc hnu hnb hna
      simp [intBoxArithProg] at hf; subst hf
      cases b with
      | succ _ => simp [intBoxArithFn] at hblk
      | zero =>
        simp [intBoxArithFn] at hblk; subst hblk
        simp [intBoxArithBlk0] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd rfl (hnc 0#u32 3#i64)
        · exact absurd rfl (hnb 1#u32 0#u32)
        · exact absurd rfl (hnc 2#u32 4#i64)
        · exact absurd (by simp [intBoxArithFn]) (hna 0#u8 3#u32 1#u32 2#u32 rfl))
    (hbranchUnref := by
      intro f hf b blk c t1 a1 t2 a2 arm target args defs vals rf _ _ hblk hbr
      simp [intBoxArithProg] at hf; subst hf
      cases b with
      | succ _ => simp [intBoxArithFn] at hblk
      | zero =>
        simp [intBoxArithFn] at hblk; subst hblk
        simp [intBoxArithBlk0] at hbr)
    (noBitOrFix := by
      intro f hf; simp [intBoxArithProg] at hf; subst hf
      refine ⟨?_, ?_⟩
      · intro eb p heb hp; simp [intBoxArithFn] at heb; subst heb; simp [intBoxArithBlk0] at hp
      · intro blk hblk ins hins dsts op args fail heq
        simp [intBoxArithFn] at hblk; subst hblk
        simp [intBoxArithBlk0] at hins
        rcases hins with rfl | rfl | rfl | rfl <;> cases heq)

end BeamcProofs.Opt.Extracted.UnboxScalar
