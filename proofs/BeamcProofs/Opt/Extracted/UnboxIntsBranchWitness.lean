/-
  Front A-25 End-to-End Pure-Lean Kernel Witness (`0 native_decide`, `0 cbv`, `0 sorry`):

  Constructs a concrete 3-block integer-unboxing CoreSSA program `intBranchUnboxProg` that
  simultaneously exercises every Front A-25 closure:
  1. **Real `.Branch` interval narrowing (`opt.facts.refine_edge`)** (closing `#550` P2-1):
     - `blk0` defines `v0 : I64 := ConstSmall 5` with witness fact `SmallInt 0 20`,
       `v1 : I64 := ConstSmall 10` with witness fact `SmallInt 10 10`, and
       `v2 : Term := CmpLt v0 v1` with witness fact `Boolean`, then branches
       `Branch v2 blk1([v0]) blk2([])`.
     - On the `then` edge `blk0 → blk1`, `opt.facts.refine_edge` narrows `v0` from
       `SmallInt 0 20` to `SmallInt 0 9` (`loA = 0 ≤ 0 = loR`, `hiR = 9 < 20 = hiA`),
       which is required to validate `blk1`'s parameter `v3 : I64` with witness fact
       `SmallInt 0 9` (impossible under A-24's `hbranchUnref`!).
  2. **Narrow-interval `.UnboxI64` forwarding** (closing `#550` P2-2):
     - `blk1` executes `v4 : Term := BoxI64 v3` (`SmallInt 0 9`) and
       `v5 : I64 := UnboxI64 v4 fail:blk2` with witness fact `SmallInt 0 9`
       (strictly narrower than full `[-2^59, 2^59-1]`, impossible under A-24's `hi64Unbox`!).
  3. **Production `opt.unbox.unbox_ints` firing (`count = 1#u32`)**:
     - `blk1` executes `v6 : Term := ConstSmall 1` (`SmallInt 1 1`) and
       `v7 : Term := Add v4 v6 none` (`SmallInt 1 10`), rewritten by `opt.unbox.unbox_ints`
       into `ConstSmall 8#u32 1#i64; Add 9#u32 3#u32 8#u32 none; BoxI64 7#u32 9#u32`
       (reusing raw `v3` from `BoxI64 4#u32 3#u32`).
  4. **Zero-residual-premise verified stage**:
     - Proves `opt.wf.check_program intBranchUnboxProg = ok (.Ok ())`,
       `ssa.verify.verify_code intBranchUnboxFn = ok 0#u8`,
       `opt.facts.check intBranchUnboxProg intBranchUnboxWitness = ok intBranchUnboxFacts`, and
       `opt.unbox.unbox_ints intBranchUnboxProg 0#usize intBranchUnboxFacts = ok (1#u32, intBranchUnboxTargetProg, intBranchUnboxNextFacts)`
       in pure Lean, then instantiates `ProductionOptStage.ofUnboxIntsVerified` with
       ZERO `hbranchUnref`, ZERO `hi64Entry`, ZERO `hi64Unbox`, ZERO `hi64Other`.
-/
import BeamcProofs.Opt.Extracted.UnboxIntsVerifyBridge
import BeamcProofs.Opt.Extracted.KernelEvalHelpers

set_option linter.unusedSimpArgs false

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa BeamcProofs.Spec.FullMachine
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcProofs.Opt.Extracted.KernelEval
open BeamcProofs.Opt.Extracted.Unbox (allInstrOperands allTermOperands)
open BeamcCore.Opt.InterfProofs (bmem)

/-! ### 1. Concrete 3-block branch-narrowing + narrow-`UnboxI64` + `unbox_ints` program -/

def intBranchUnboxBlk0 : ssa.SsaBlock := {
  id := 0#u32
  params := alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)
  instrs := alloc.vec.Vec.from
    [.ConstSmall 0#u32 5#i64, .ConstSmall 1#u32 10#i64, .CmpLt 2#u32 0#u32 1#u32] (by scalar_tac)
  term := .Branch 2#u32 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac))
    2#u32 (alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac))
}

def intBranchUnboxBlk1 : ssa.SsaBlock := {
  id := 1#u32
  params := alloc.vec.Vec.from [3#u32] (by scalar_tac)
  instrs := alloc.vec.Vec.from
    [.BoxI64 4#u32 3#u32, .UnboxI64 5#u32 4#u32 2#u32,
     .ConstSmall 6#u32 1#i64, .Add 7#u32 4#u32 6#u32 none] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [7#u32] (by scalar_tac))
}

def intBranchUnboxBlk2 : ssa.SsaBlock := {
  id := 2#u32
  params := alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)
  instrs := alloc.vec.Vec.from ([] : List ssa.SsaInstr) (by scalar_tac)
  term := .Unreachable
}

def intBranchUnboxFn : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 1#u32
  fun_atom := 2#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.from ([] : List ssa.ValType) (by scalar_tac)
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [intBranchUnboxBlk0, intBranchUnboxBlk1, intBranchUnboxBlk2] (by scalar_tac)
  val_types := alloc.vec.Vec.from
    [.I64, .I64, .Bool, .I64, .Term, .I64, .Term, .Term] (by scalar_tac)
}

def intBranchUnboxProg : ssa.SsaProgram := {
  atom_table := alloc.vec.Vec.from ["", "m", "f"] (by scalar_tac)
  functions := alloc.vec.Vec.from [intBranchUnboxFn] (by scalar_tac)
  exports := alloc.vec.Vec.from [(1#u32, 2#u32, 0#u32, 0#u32)] (by scalar_tac)
  literals := alloc.vec.Vec.from ([] : List ssa.LitNode) (by scalar_tac)
  on_load := alloc.vec.Vec.from ([] : List ssa.FuncId) (by scalar_tac)
  records := alloc.vec.Vec.from ([] : List ssa.SsaRecordDef) (by scalar_tac)
}

def intBranchUnboxTargetBlk1 : ssa.SsaBlock := {
  id := 1#u32
  params := alloc.vec.Vec.from [3#u32] (by scalar_tac)
  instrs := alloc.vec.Vec.from
    [.BoxI64 4#u32 3#u32, .UnboxI64 5#u32 4#u32 2#u32,
     .ConstSmall 6#u32 1#i64, .ConstSmall 8#u32 1#i64,
     .Add 9#u32 3#u32 8#u32 none, .BoxI64 7#u32 9#u32] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [7#u32] (by scalar_tac))
}

def intBranchUnboxTargetFn : ssa.SsaFunction := {
  intBranchUnboxFn with
  blocks := alloc.vec.Vec.from [intBranchUnboxBlk0, intBranchUnboxTargetBlk1, intBranchUnboxBlk2] (by scalar_tac)
  val_types := alloc.vec.Vec.from
    [.I64, .I64, .Bool, .I64, .Term, .I64, .Term, .Term, .I64, .I64] (by scalar_tac)
}

def intBranchUnboxTargetProg : ssa.SsaProgram :=
  { intBranchUnboxProg with functions := alloc.vec.Vec.from [intBranchUnboxTargetFn] (by scalar_tac) }

def intBranchUnboxValFacts : alloc.vec.Vec witness.ValFact :=
  alloc.vec.Vec.from
    [.SmallInt 0#i64 20#i64, .SmallInt 10#i64 10#i64, .Boolean,
     .SmallInt 0#i64 9#i64, .SmallInt 0#i64 9#i64, .SmallInt 0#i64 9#i64,
     .SmallInt 1#i64 1#i64, .SmallInt 1#i64 10#i64] (by scalar_tac)

def intBranchUnboxWitness : Slice witness.FuncFactsWitness :=
  Slice.from
    [{ func := 0#u32
       vals := intBranchUnboxValFacts
       rets := alloc.vec.Vec.from [witness.ValFact.Any] (by scalar_tac) }] (by scalar_tac)

def intBranchUnboxBit0 : opt.util.BitSet :=
  { words := alloc.vec.Vec.from [1#u64] (by scalar_tac) }

def intBranchUnboxBit012 : opt.util.BitSet :=
  { words := alloc.vec.Vec.from [7#u64] (by scalar_tac) }

def intBranchUnboxFacts : opt.facts.Facts := {
  vals := alloc.vec.Vec.from [intBranchUnboxValFacts] (by scalar_tac)
  rets := alloc.vec.Vec.from [alloc.vec.Vec.from [witness.ValFact.Any] (by scalar_tac)] (by scalar_tac)
  exec := alloc.vec.Vec.from [intBranchUnboxBit012] (by scalar_tac)
  accepted := intBranchUnboxBit0
}

def intBranchUnboxNextFacts : opt.facts.Facts := {
  intBranchUnboxFacts with
  vals := alloc.vec.Vec.from [alloc.vec.Vec.from
    [.SmallInt 0#i64 20#i64, .SmallInt 10#i64 10#i64, .Boolean,
     .SmallInt 0#i64 9#i64, .SmallInt 0#i64 9#i64, .SmallInt 0#i64 9#i64,
     .SmallInt 1#i64 1#i64, .SmallInt 1#i64 10#i64,
     .SmallInt 1#i64 1#i64, .SmallInt 1#i64 10#i64] (by scalar_tac)] (by scalar_tac)
}

def intBranchUnboxDefs : alloc.vec.Vec opt.cfg.DefSite :=
  alloc.vec.Vec.from
    [.Instr 0#u32 0#u32, .Instr 0#u32 1#u32, .Instr 0#u32 2#u32,
     .Param 1#u32 0#u32, .Instr 1#u32 0#u32, .Instr 1#u32 1#u32,
     .Instr 1#u32 2#u32, .Instr 1#u32 3#u32] (by scalar_tac)

/-! ### 2. Small kernel evaluation helpers -/

private theorem k_vec_len6' {α : Type} (a0 a1 a2 a3 a4 a5 : α)
    (h : [a0, a1, a2, a3, a4, a5].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5] h) = 6#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem k_vec_len9 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α)
    (h : [a0, a1, a2, a3, a4, a5, a6, a7, a8].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6, a7, a8] h) = 9#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem k_slice_len9 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α)
    (h : [a0, a1, a2, a3, a4, a5, a6, a7, a8].length ≤ Usize.max) :
    Slice.len (Slice.from [a0, a1, a2, a3, a4, a5, a6, a7, a8] h) = 9#usize := by
  apply UScalar.eq_of_val_eq; rfl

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

private theorem k_i64_sub (a b c : I64) (h : a.val - b.val = c.val) : a - b = ok c := by
  have hmin : IScalar.min .I64 ≤ a.val - b.val := by scalar_tac
  have hmax : a.val - b.val ≤ IScalar.max .I64 := by scalar_tac
  obtain ⟨r, hr, hrVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (IScalar.sub_spec hmin hmax)
  have hEq : r = c := IScalar.eq_of_val_eq (by omega)
  rwa [hEq] at hr

private theorem k_i64_add (a b c : I64) (h : a.val + b.val = c.val) : a + b = ok c := by
  have hmin : IScalar.min .I64 ≤ a.val + b.val := by scalar_tac
  have hmax : a.val + b.val ≤ IScalar.max .I64 := by scalar_tac
  obtain ⟨r, hr, hrVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (IScalar.add_spec hmin hmax)
  have hEq : r = c := IScalar.eq_of_val_eq (by omega)
  rwa [hEq] at hr

private theorem k_array3_repeat {α : Type} (x : α) :
    Array.repeat 3#usize x = Array.make 3#usize [x, x, x] rfl := by
  rfl

private theorem k_array3_update0 {α : Type} (a0 a1 a2 x : α) :
    Array.update (Array.make 3#usize [a0, a1, a2] rfl) 0#usize x =
      ok (Array.make 3#usize [x, a1, a2] rfl) := by
  simp [Array.update, Array.make]

private theorem k_array3_update1 {α : Type} (a0 a1 a2 x : α) :
    Array.update (Array.make 3#usize [a0, a1, a2] rfl) 1#usize x =
      ok (Array.make 3#usize [a0, x, a2] rfl) := by
  simp [Array.update, Array.make]

private theorem k_array3_update2 {α : Type} (a0 a1 a2 x : α) :
    Array.update (Array.make 3#usize [a0, a1, a2] rfl) 2#usize x =
      ok (Array.make 3#usize [a0, a1, x] rfl) := by
  simp [Array.update, Array.make]

private theorem k_valid_ne_0_1 :
    core.cmp.PartialEq.ne.trait_default ssa.ValId.Insts.CoreCmpPartialEqValId 0#u32 1#u32 = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    ssa.ValId.Insts.CoreCmpPartialEqValId ssa.ValId.Insts.CoreCmpPartialEqValId.eq
  simp

/-! ### 3. Pure-Lean proof of `opt.facts.refine_edge` nontrivial narrowing `[0, 20]` → `[0, 9]` -/

def intBranchUnboxRefineThen : opt.facts.EdgeRefine := {
  feasible := true
  n := 3#usize
  vals := Array.make 3#usize [2#u32, 0#u32, 1#u32] rfl
  facts := Array.make 3#usize
    [witness.ValFact.Atom abi.ATOM_TRUE, .SmallInt 0#i64 9#i64, .SmallInt 10#i64 10#i64] rfl
}

def intBranchUnboxRefineElse : opt.facts.EdgeRefine := {
  feasible := true
  n := 3#usize
  vals := Array.make 3#usize [2#u32, 0#u32, 1#u32] rfl
  facts := Array.make 3#usize
    [witness.ValFact.Atom abi.ATOM_FALSE, .SmallInt 10#i64 20#i64, .SmallInt 10#i64 10#i64] rfl
}

theorem intBranchUnbox_refine_then :
    opt.facts.refine_edge intBranchUnboxFn intBranchUnboxDefs.deref
      intBranchUnboxValFacts.deref 2#u32 true = ok intBranchUnboxRefineThen := by
  unfold opt.facts.refine_edge opt.facts.EdgeRefine.new opt.facts.EdgeRefine.add
    opt.facts.cond_relation opt.facts.get opt.facts.int_range
    ssa.ValId.Insts.CoreCmpPartialEqValId.eq intBranchUnboxRefineThen
  simp only [intBranchUnboxFn, intBranchUnboxDefs, intBranchUnboxValFacts, intBranchUnboxBlk0,
    k_vec_deref, k_slice_len8, k_slice_idx0, k_slice_idx1, k_slice_idx2, k_vec_idx0, k_vec_idx2,
    bind_ok, lift, show (2#usize < 8#usize) by decide, show (0#usize < 8#usize) by decide,
    show (1#usize < 8#usize) by decide, show ¬ (2#usize ≥ 8#usize) by decide,
    show (0#u32 = 1#u32) = false by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
    k_prod_cases, k_valid_ne_0_1,
    k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl,
    k_cast_u32_usize 2#u32 2#usize rfl,
    k_i64_sub 10#i64 1#i64 9#i64 rfl, k_i64_add 0#i64 1#i64 1#i64 rfl,
    show (0#usize < 3#usize) by decide, show (1#usize < 3#usize) by decide,
    show (2#usize < 3#usize) by decide,
    k_array3_repeat, k_array3_update0, k_array3_update1, k_array3_update2,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_usize_add 1#usize 1#usize 2#usize rfl,
    k_usize_add 2#usize 1#usize 3#usize rfl,
    show ¬ (20#i64 < 9#i64) by decide, show (10#i64 > 1#i64) by decide,
    show ¬ (0#i64 > 9#i64) by decide, show ¬ (10#i64 > 10#i64) by decide]

theorem intBranchUnbox_refine_else :
    opt.facts.refine_edge intBranchUnboxFn intBranchUnboxDefs.deref
      intBranchUnboxValFacts.deref 2#u32 false = ok intBranchUnboxRefineElse := by
  unfold opt.facts.refine_edge opt.facts.EdgeRefine.new opt.facts.EdgeRefine.add
    opt.facts.cond_relation opt.facts.get opt.facts.int_range
    ssa.ValId.Insts.CoreCmpPartialEqValId.eq intBranchUnboxRefineElse
  simp only [intBranchUnboxFn, intBranchUnboxDefs, intBranchUnboxValFacts, intBranchUnboxBlk0,
    k_vec_deref, k_slice_len8, k_slice_idx0, k_slice_idx1, k_slice_idx2, k_vec_idx0, k_vec_idx2,
    bind_ok, lift, show (2#usize < 8#usize) by decide, show (0#usize < 8#usize) by decide,
    show (1#usize < 8#usize) by decide, show ¬ (2#usize ≥ 8#usize) by decide,
    show (0#u32 = 1#u32) = false by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
    k_prod_cases, k_valid_ne_0_1,
    k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl,
    k_cast_u32_usize 2#u32 2#usize rfl,
    show (0#usize < 3#usize) by decide, show (1#usize < 3#usize) by decide,
    show (2#usize < 3#usize) by decide,
    k_array3_repeat, k_array3_update0, k_array3_update1, k_array3_update2,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_usize_add 1#usize 1#usize 2#usize rfl,
    k_usize_add 2#usize 1#usize 3#usize rfl,
    show ¬ (0#i64 > 10#i64) by decide, show (10#i64 < 20#i64) by decide,
    show ¬ (10#i64 > 20#i64) by decide, show ¬ (10#i64 > 10#i64) by decide]

/-! ### 4. Pure-Lean proof of `opt.cfg.def_sites intBranchUnboxFn = ok intBranchUnboxDefs` -/

private theorem k_vec_resize8 {α : Type} (inst : core.clone.Clone α) (v : α)
    (hclone : inst.clone v = ok v) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.new α) 8#usize v =
      ok (alloc.vec.Vec.from [v, v, v, v, v, v, v, v] (by scalar_tac)) :=
  k_vec_resize inst 8#usize v hclone (by scalar_tac)

private theorem k_vec_idx_mut3 {α : Type} (a0 a1 a2 a3 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: l) h) 3#usize =
      ok (a3, fun x => alloc.vec.Vec.from (a0 :: a1 :: a2 :: x :: l) (by simpa using h)) :=
  k_vec_idx_mut _ h 3#usize 3 rfl (by simp)

private theorem k_vec_idx_mut4 {α : Type} (a0 a1 a2 a3 a4 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: l) h) 4#usize =
      ok (a4, fun x => alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: x :: l) (by simpa using h)) :=
  k_vec_idx_mut _ h 4#usize 4 rfl (by simp)

private theorem k_vec_idx_mut5 {α : Type} (a0 a1 a2 a3 a4 a5 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l) h) 5#usize =
      ok (a5, fun x => alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: x :: l) (by simpa using h)) :=
  k_vec_idx_mut _ h 5#usize 5 rfl (by simp)

private theorem k_vec_idx_mut6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l) h) 6#usize =
      ok (a6, fun x => alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: x :: l) (by simpa using h)) :=
  k_vec_idx_mut _ h 6#usize 6 rfl (by simp)

private theorem k_vec_idx_mut7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l) h) 7#usize =
      ok (a7, fun x => alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: x :: l) (by simpa using h)) :=
  k_vec_idx_mut _ h 7#usize 7 rfl (by simp)

private theorem k_defsite_eq_undef :
    opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq .Undef .Undef = ok true := by
  unfold opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq opt.cfg.DefSite.read_discriminant
  simp

private theorem k_set_def {l : List opt.cfg.DefSite} {h : l.length ≤ Usize.max}
    (v : ssa.ValId) (u : Usize) (i : Nat) (hv : v.val = i) (hu : u.val = i) (hlt : i < l.length)
    (hundef : l[i]'hlt = .Undef) (site : opt.cfg.DefSite) :
    opt.cfg.set_def (alloc.vec.Vec.from l h) v site =
      ok (alloc.vec.Vec.from (l.set i site) (by simpa using h)) := by
  unfold opt.cfg.set_def
  have hcast : UScalar.cast .Usize v = u := UScalar.eq_of_val_eq (by simp [hv, hu])
  have hge : ¬ (u ≥ alloc.vec.Vec.len (alloc.vec.Vec.from l h)) := by
    simp [alloc.vec.Vec.len, hu]; omega
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt.cfg.DefSite)
      (alloc.vec.Vec.from l h) u = ok .Undef := by
    rw [← hundef]
    exact k_vec_idx l h u i hu hlt
  have hmut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice opt.cfg.DefSite)
      (alloc.vec.Vec.from l h) u =
      ok (.Undef, fun x => alloc.vec.Vec.from (l.set i x) (by simpa using h)) := by
    rw [← hundef]
    exact k_vec_idx_mut l h u i hu hlt
  simp only [lift, hcast, hge, ↓reduceIte, hidx, hmut, bind_ok, k_defsite_eq_undef, k_prod_cases]

theorem intBranchUnbox_def_sites :
    opt.cfg.def_sites intBranchUnboxFn = ok intBranchUnboxDefs := by
  have hr0 : ∀ (l : List ssa.ValId) (h : l.length ≤ Usize.max),
      alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone (alloc.vec.Vec.from l h) 0#usize 0#u32 =
        ok (alloc.vec.Vec.from [] h_len0) :=
    fun l h => k_vec_resize_zero ssa.ValId.Insts.CoreCloneClone _ _ rfl
  unfold opt.cfg.def_sites
  simp only [intBranchUnboxFn, k_vec_len8]
  rw [k_vec_resize8 opt.cfg.DefSite.Insts.CoreCloneClone .Undef rfl, bind_ok]
  unfold opt.cfg.def_sites_loop0
  -- blk 0: params=[], instrs=[ConstSmall 0, ConstSmall 1, CmpLt 2]
  rw [loop.eq_1]; simp only [opt.cfg.def_sites_loop0.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, intBranchUnboxBlk0]
  unfold opt.cfg.def_sites_loop0_loop0
  rw [loop.eq_1]; simp only [opt.cfg.def_sites_loop0_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  unfold opt.cfg.def_sites_loop0_loop1
  -- blk 0, instr 0
  rw [loop.eq_1]; simp only [opt.cfg.def_sites_loop0_loop1.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, opt.ir.instr_defs,
    k_vec_new, hr0, k_vec_push0]
  unfold opt.cfg.def_sites_loop0_loop1_loop0
  rw [loop.eq_1]; simp only [opt.cfg.def_sites_loop0_loop1_loop0.body, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_set_def 0#u32 0#usize 0 rfl rfl (by decide) rfl, bind_ok]
  simp only [List.set, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- blk 0, instr 1
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    hr0, k_vec_push0]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0,
    bind_ok, lift, k_cast_usize_u32 0#usize 0#u32 rfl, k_cast_usize_u32 1#usize 1#u32 rfl]
  rw [k_set_def 1#u32 1#usize 1 rfl rfl (by decide) rfl, bind_ok]
  simp only [List.set, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 0, instr 2
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    hr0, k_vec_push0]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0,
    bind_ok, lift, k_cast_usize_u32 0#usize 0#u32 rfl, k_cast_usize_u32 2#usize 2#u32 rfl]
  rw [k_set_def 2#u32 2#usize 2 rfl rfl (by decide) rfl, bind_ok]
  simp only [List.set, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- blk 1: params=[3], instrs=[BoxI64 4, UnboxI64 5, ConstSmall 6, Add 7]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    intBranchUnboxBlk1]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0,
    bind_ok, k_cast_usize_u32 1#usize 1#u32 rfl, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_set_def 3#u32 3#usize 3 rfl rfl (by decide) rfl, bind_ok]
  simp only [List.set, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- blk 1, instr 0
  rw [loop.eq_1]; simp only [k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx0,
    bind_ok, hr0, k_vec_push0]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0,
    bind_ok, k_cast_usize_u32 0#usize 0#u32 rfl]
  rw [k_set_def 4#u32 4#usize 4 rfl rfl (by decide) rfl, bind_ok]
  simp only [List.set, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- blk 1, instr 1
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    hr0, k_vec_push0]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0,
    bind_ok, k_cast_usize_u32 1#usize 1#u32 rfl]
  rw [k_set_def 5#u32 5#usize 5 rfl rfl (by decide) rfl, bind_ok]
  simp only [List.set, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 1, instr 2
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    hr0, k_vec_push0]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0,
    bind_ok, k_cast_usize_u32 2#usize 2#u32 rfl]
  rw [k_set_def 6#u32 6#usize 6 rfl rfl (by decide) rfl, bind_ok]
  simp only [List.set, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  -- blk 1, instr 3
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    hr0, k_vec_push0]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0,
    bind_ok, k_cast_usize_u32 3#usize 3#u32 rfl]
  rw [k_set_def 7#u32 7#usize 7 rfl rfl (by decide) rfl, bind_ok]
  simp only [List.set, k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- blk 2: params=[], instrs=[]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    intBranchUnboxBlk2]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  rfl

/-! ### 5. Pure-Lean proof of `opt.unbox.unbox_ints` firing (`count = 1#u32`) -/

private def intBranchUnboxInEdges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32)) :=
  alloc.vec.Vec.from
    [alloc.vec.Vec.from ([] : List (U32 × U32)) (by scalar_tac),
     alloc.vec.Vec.from [(0#u32, opt.ir.ARM_THEN)] (by scalar_tac),
     alloc.vec.Vec.from [(0#u32, opt.ir.ARM_ELSE)] (by scalar_tac)] (by scalar_tac)

private theorem intBranchUnbox_in_edges :
    opt.rewrite.in_edges intBranchUnboxFn = ok intBranchUnboxInEdges := by
  have hr0 : ∀ (l : List (U32 × ssa.BlockId)) (h : l.length ≤ Usize.max),
      alloc.vec.Vec.resize (BuiltinClone (U32 × ssa.BlockId))
        (alloc.vec.Vec.from l h) 0#usize (0#u32, 0#u32) =
        ok (alloc.vec.Vec.from [] h_len0) :=
    fun l h => k_vec_resize_zero (BuiltinClone (U32 × ssa.BlockId)) _ _ rfl
  unfold opt.rewrite.in_edges
  simp only [intBranchUnboxFn, k_vec_len3, k_vec_with_capacity]
  unfold opt.rewrite.in_edges_loop0
  rw [loop.eq_1]; simp only [opt.rewrite.in_edges_loop0.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_new, k_vec_push0, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_push1, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_push2, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  unfold opt.rewrite.in_edges_loop1
  -- blk 0: Branch 2 1 [0] 2 [] -> arms=[(0, 1), (1, 2)]
  rw [loop.eq_1]; simp only [opt.rewrite.in_edges_loop1.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, hr0, k_vec_idx0, bind_ok,
    intBranchUnboxBlk0, opt.ir.term_arms, k_vec_push0, k_vec_push1]
  simp only [show ssa.TERM_ARM_THEN = opt.ir.ARM_THEN by unfold opt.ir.ARM_THEN; rfl,
    show ssa.TERM_ARM_ELSE = opt.ir.ARM_ELSE by unfold opt.ir.ARM_ELSE; rfl]
  unfold opt.rewrite.in_edges_loop1_loop0
  rw [loop.eq_1]; simp only [opt.rewrite.in_edges_loop1_loop0.body, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len3, show (1#usize < 3#usize) by decide,
    k_vec_idx_mut1, k_cast_usize_u32 0#usize 0#u32 rfl, k_vec_push0,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_prod_cases, lift, k_cast_u32_usize 2#u32 2#usize rfl, k_vec_len3,
    show (2#usize < 3#usize) by decide, k_vec_idx_mut2, k_cast_usize_u32 0#usize 0#u32 rfl,
    k_vec_push0, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- blk 1: Return -> arms=[]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, hr0, k_vec_idx1,
    bind_ok, intBranchUnboxBlk1]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 2: Return -> arms=[]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, hr0, k_vec_idx2,
    bind_ok, intBranchUnboxBlk2]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private def intBranchUnboxSuccs : alloc.vec.Vec (alloc.vec.Vec U32) :=
  alloc.vec.Vec.from
    [alloc.vec.Vec.from [1#u32, 2#u32] (by scalar_tac),
     alloc.vec.Vec.from [2#u32] (by scalar_tac),
     alloc.vec.Vec.from ([] : List U32) (by scalar_tac)] (by scalar_tac)

private theorem k_dedup_push {l : List U32} {hm : l.length ≤ Usize.max}
    {out : List U32} {ho : out.length ≤ Usize.max}
    (x : U32) (u : Usize) (i : Nat) (hx : x.val = i) (hu : u.val = i)
    (hlt : i < l.length) (hmark : U32) (hneq : l[i]'hlt ≠ hmark)
    (ho' : (out ++ [x]).length ≤ Usize.max) :
    opt.cfg.Dedup.push { mark := alloc.vec.Vec.from l hm, stamp := hmark }
      (alloc.vec.Vec.from out ho) x =
      ok ({ mark := alloc.vec.Vec.from (l.set i hmark) (by simpa using hm), stamp := hmark },
          alloc.vec.Vec.from (out ++ [x]) ho') := by
  unfold opt.cfg.Dedup.push
  have hcast : UScalar.cast .Usize x = u := UScalar.eq_of_val_eq (by simp [hx, hu])
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
      (alloc.vec.Vec.from l hm) u = ok (l[i]'hlt) := k_vec_idx l hm u i hu hlt
  have hmut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32)
      (alloc.vec.Vec.from l hm) u =
      ok (l[i]'hlt, fun y => alloc.vec.Vec.from (l.set i y) (by simpa using hm)) :=
    k_vec_idx_mut l hm u i hu hlt
  have hne : (l[i]'hlt != hmark) = true := by simp [hneq]
  simp only [lift, hcast, hidx, hmut, bind_ok, hne, ↓reduceIte, k_prod_cases, k_vec_push out ho x ho']

private theorem intBranchUnbox_all_succs :
    opt.cfg.all_succs intBranchUnboxFn = ok intBranchUnboxSuccs := by
  unfold opt.cfg.all_succs opt.cfg.Dedup.new
  simp only [intBranchUnboxFn, k_vec_len3, k_vec_with_capacity]
  rw [k_vec_resize3 core.clone.CloneU32 opt.cfg.NONE rfl, bind_ok]
  simp only [bind_ok]
  unfold opt.cfg.all_succs_loop
  -- blk 0: 3 non-failing instrs, Branch 2 1 [0] 2 [] -> [1, 2]
  rw [loop.eq_1]; simp only [opt.cfg.all_succs_loop.body, show (0#usize < 3#usize) by decide,
    ↓reduceIte, opt.cfg.block_succs_dedup, opt.cfg.Dedup.next_list,
    k_u32_add 0#u32 1#u32 1#u32 rfl, bind_ok,
    show ¬ (1#u32 = opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    opt.cfg.push_block_succs, lift, k_vec_len3, k_cast_usize_u32 3#usize 3#u32 rfl,
    k_vec_idx0, intBranchUnboxBlk0, k_vec_new]
  unfold opt.cfg.push_block_succs_loop
  rw [loop.eq_1]; simp only [opt.cfg.push_block_succs_loop.body, k_vec_len3,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, opt.ir.instr_side_exit,
    k_usize_add 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    opt.cfg.push_term_succs, show (1#u32 < 3#u32) by decide, show (2#u32 < 3#u32) by decide]
  rw [k_dedup_push 1#u32 1#usize 1 rfl rfl (by decide) 1#u32
    (by unfold opt.cfg.NONE core.num.U32.MAX; decide) (by scalar_tac), bind_ok]
  simp only [List.set, List.nil_append, k_prod_cases]
  rw [k_dedup_push 2#u32 2#usize 2 rfl rfl (by decide) 1#u32
    (by unfold opt.cfg.NONE core.num.U32.MAX; decide) (by scalar_tac), bind_ok]
  simp only [List.set, List.cons_append, List.nil_append, k_prod_cases, bind_ok]
  rw [k_vec_push0, bind_ok]
  simp only [k_usize_add 0#usize 1#usize 1#usize rfl, bind_ok]
  -- blk 1: BoxI64, UnboxI64 (fail 2), ConstSmall, Add, Return -> [2]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte,
    k_u32_add 1#u32 1#u32 2#u32 rfl, bind_ok,
    show ¬ (2#u32 = opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx1, intBranchUnboxBlk1]
  rw [loop.eq_1]; simp only [k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    show (2#u32 < 3#u32) by decide]
  rw [k_dedup_push 2#u32 2#usize 2 rfl rfl (by decide) 2#u32 (by decide)
    (by scalar_tac), bind_ok]
  simp only [List.set, List.nil_append, k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte, k_vec_idx3, bind_ok,
    k_usize_add 3#usize 1#usize 4#usize rfl, k_prod_cases]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [k_vec_push1, bind_ok]
  simp only [k_usize_add 1#usize 1#usize 2#usize rfl, bind_ok]
  -- blk 2: 0 instrs, Return -> []
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte,
    k_u32_add 2#u32 1#u32 3#u32 rfl, bind_ok,
    show ¬ (3#u32 = opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx2, intBranchUnboxBlk2]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases]
  rw [k_vec_push2, bind_ok]
  simp only [k_usize_add 2#usize 1#usize 3#usize rfl, bind_ok]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private theorem k_stack_new {α : Type} (inst : core.marker.Copy α) :
    opt.util.Stack.new inst =
      ok { items := alloc.vec.Vec.from ([] : List α) h_len0, len := 0#usize } := by
  unfold opt.util.Stack.new; simp [k_vec_new]

private theorem k_stack_push_len {α : Type} (inst : core.marker.Copy α)
    (l : List α) (h : l.length ≤ Usize.max) (n n1 : Usize) {x : α}
    (hn : n.val = l.length) (hn1 : n.val + 1 = n1.val)
    (h' : (l ++ [x]).length ≤ Usize.max) :
    opt.util.Stack.push inst { items := alloc.vec.Vec.from l h, len := n } x =
      ok { items := alloc.vec.Vec.from (l ++ [x]) h', len := n1 } := by
  unfold opt.util.Stack.push
  have hlt : ¬ (n < alloc.vec.Vec.len (alloc.vec.Vec.from l h)) := by
    simp [alloc.vec.Vec.len, hn]
  simp only [hlt, ↓reduceIte, k_vec_push l h x h', bind_ok, k_usize_add n 1#usize n1 hn1]

private theorem k_stack_push_lt {α : Type} (inst : core.marker.Copy α)
    (l : List α) (h : l.length ≤ Usize.max) (n n1 : Usize) (i : Nat)
    (hn : n.val = i) (hlt : i < l.length) (hn1 : n.val + 1 = n1.val) (x : α) :
    opt.util.Stack.push inst { items := alloc.vec.Vec.from l h, len := n } x =
      ok { items := alloc.vec.Vec.from (l.set i x) (by simpa using h), len := n1 } := by
  unfold opt.util.Stack.push
  have hlt' : n < alloc.vec.Vec.len (alloc.vec.Vec.from l h) := by
    simp [alloc.vec.Vec.len, hn, hlt]
  have hmut := k_vec_idx_mut l h n i hn hlt
  simp only [hlt', ↓reduceIte, hmut, bind_ok, k_prod_cases, k_usize_add n 1#usize n1 hn1]

private theorem k_slice_len3 {α : Type} (a0 a1 a2 : α)
    (h : [a0, a1, a2].length ≤ Usize.max) :
    Slice.len (Slice.from [a0, a1, a2] h) = 3#usize := by
  apply UScalar.eq_of_val_eq; rfl

private theorem intBranchUnbox_post_order :
    opt.cfg.post_order intBranchUnboxSuccs.deref =
      ok (alloc.vec.Vec.from [2#u32, 1#u32, 0#u32] (by scalar_tac)) := by
  obtain ⟨bs0, hbs0, hbs0Mem⟩ := BeamcCore.Opt.InterfProofs.new_spec 3#usize
  obtain ⟨bs1, hbs1, hbs1Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs0 0#usize
  obtain ⟨bs2, hbs2, hbs2Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs1 1#usize
  obtain ⟨bs3, hbs3, hbs3Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs2 2#usize
  have h1new : bmem bs1 1 = false := by rw [hbs1Mem]; simp [hbs0Mem]
  have h2new : bmem bs2 2 = false := by rw [hbs2Mem]; simp [hbs1Mem, hbs0Mem]
  have h2old : bmem bs3 2 = true := by rw [hbs3Mem]; simp
  obtain ⟨bs4, hbs4, _⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs3 2#usize
  have hbs2' : opt.util.BitSet.insert bs1 1#usize = ok (true, bs2) := by
    simpa [h1new] using hbs2
  have hbs3' : opt.util.BitSet.insert bs2 2#usize = ok (true, bs3) := by
    simpa [h2new] using hbs3
  have hbs4' : opt.util.BitSet.insert bs3 2#usize = ok (false, bs4) := by
    simpa [h2old] using hbs4
  unfold opt.cfg.post_order intBranchUnboxSuccs
  simp only [k_vec_deref, k_slice_len3, hbs0, bind_ok, show (3#usize > 0#usize) by decide, ↓reduceIte,
    hbs1, k_prod_cases, k_stack_new,
    k_stack_push_len _ [] h_len0 0#usize 1#usize rfl rfl (by scalar_tac),
    List.nil_append, k_vec_with_capacity]
  unfold opt.cfg.post_order_loop
  -- iter 1: top = (0, 0), succ 0 = 1 (new) -> push (1, 0), top becomes (0, 1)
  rw [loop.eq_1]; simp only [opt.cfg.post_order_loop.body, opt.util.Stack.is_empty,
    show ¬ (1#usize = 0#usize) by decide, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok,
    opt.util.Stack.top_mut, k_usize_sub 1#usize 1#usize 0#usize rfl,
    k_vec_idx_mut0, k_prod_cases, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_slice_idx0, k_vec_len2, show (0#usize < 2#usize) by decide, k_vec_idx0,
    k_u32_add 0#u32 1#u32 1#u32 rfl, k_cast_u32_usize 1#u32 1#usize rfl,
    hbs2', k_stack_push_len _ [(0#u32, 1#u32)] (by scalar_tac) 1#usize 2#usize rfl rfl (by scalar_tac),
    List.cons_append, List.nil_append]
  -- iter 2: top = (1, 0), succ 0 = 2 (new) -> push (2, 0), top becomes (1, 1)
  rw [loop.eq_1]; simp only [show ¬ (2#usize = 0#usize) by decide, decide_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok, k_usize_sub 2#usize 1#usize 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_cast_u32_usize 0#u32 0#usize rfl,
    k_cast_u32_usize 1#u32 1#usize rfl,
    k_slice_idx1, k_vec_len1, show (0#usize < 1#usize) by decide, k_vec_idx0,
    k_u32_add 0#u32 1#u32 1#u32 rfl, k_cast_u32_usize 2#u32 2#usize rfl,
    hbs3', k_stack_push_len _ [(0#u32, 1#u32), (1#u32, 1#u32)] (by scalar_tac) 2#usize 3#usize rfl rfl (by scalar_tac),
    List.cons_append, List.nil_append]
  -- iter 3: top = (2, 0), succs = [] -> pop 2, out = [2]
  rw [loop.eq_1]; simp only [show ¬ (3#usize = 0#usize) by decide, decide_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok, k_usize_sub 3#usize 1#usize 2#usize rfl,
    k_vec_idx_mut2, k_prod_cases, k_cast_u32_usize 2#u32 2#usize rfl,
    k_cast_u32_usize 0#u32 0#usize rfl,
    k_slice_idx2, k_vec_len0, show ¬ (0#usize < 0#usize) by decide, k_vec_push0,
    opt.util.Stack.take, k_vec_idx2]
  -- iter 4: top = (1, 1), 1 < 1 false -> pop 1, out = [2, 1]
  rw [loop.eq_1]; simp only [show ¬ (2#usize = 0#usize) by decide, decide_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok, k_usize_sub 2#usize 1#usize 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_cast_u32_usize 1#u32 1#usize rfl,
    k_slice_idx1, k_vec_len1, show ¬ (1#usize < 1#usize) by decide, k_vec_push1, k_vec_idx1]
  -- iter 5: top = (0, 1), succ 1 = 2 (already visited) -> top becomes (0, 2)
  rw [loop.eq_1]; simp only [show ¬ (1#usize = 0#usize) by decide, decide_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok, k_usize_sub 1#usize 1#usize 0#usize rfl,
    k_vec_idx_mut0, k_prod_cases, k_cast_u32_usize 0#u32 0#usize rfl,
    k_cast_u32_usize 1#u32 1#usize rfl,
    k_slice_idx0, k_vec_len2, show (1#usize < 2#usize) by decide, k_vec_idx1,
    k_u32_add 1#u32 1#u32 2#u32 rfl, k_cast_u32_usize 2#u32 2#usize rfl, hbs4']
  -- iter 6: top = (0, 2), 2 < 2 false -> pop 0, out = [2, 1, 0]
  rw [loop.eq_1]; simp only [show ¬ (1#usize = 0#usize) by decide, decide_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok, k_usize_sub 1#usize 1#usize 0#usize rfl,
    k_vec_idx_mut0, k_prod_cases, k_cast_u32_usize 0#u32 0#usize rfl,
    k_cast_u32_usize 2#u32 2#usize rfl,
    k_slice_idx0, k_vec_len2, show ¬ (2#usize < 2#usize) by decide, k_vec_push2, k_vec_idx0]
  -- iter 7: empty -> done
  rw [loop.eq_1]; simp only [decide_true, ↓reduceIte, bind_ok]

private theorem intBranchUnbox_cfg :
    ∃ g : opt.cfg.Cfg, opt.cfg.build intBranchUnboxFn = ok g := by
  unfold opt.cfg.build
  rw [intBranchUnbox_all_succs, bind_ok]
  unfold opt.cfg.build_graph intBranchUnboxSuccs
  simp only [k_vec_len3]
  rw [k_vec_resize3 core.clone.CloneU32 0#u32 rfl, bind_ok]
  -- loop0: count preds -> [0, 1, 2]
  unfold opt.cfg.build_graph_loop0
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop0.body, show (0#usize < 3#usize) by decide, ↓reduceIte]
  unfold opt.cfg.build_graph_loop0_loop0
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop0_loop0.body, k_vec_idx0, bind_ok, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_u32_add 0#u32 1#u32 1#u32 rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx_mut2, k_prod_cases,
    k_u32_add 0#u32 1#u32 1#u32 rfl, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]; simp only [k_vec_idx1, bind_ok, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx_mut2, k_prod_cases,
    k_u32_add 1#u32 1#u32 2#u32 rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]; simp only [k_vec_idx2, bind_ok, k_vec_len0, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_vec_with_capacity]
  -- loop1: alloc pred vecs
  unfold opt.cfg.build_graph_loop1
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop1.body, show (0#usize < 3#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, lift, k_vec_with_capacity, k_vec_push0,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_vec_with_capacity, k_vec_push1, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_vec_with_capacity, k_vec_push2, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  -- loop2: fill preds -> [[], [0], [0, 1]]
  unfold opt.cfg.build_graph_loop2
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop2.body, show (0#usize < 3#usize) by decide, ↓reduceIte]
  unfold opt.cfg.build_graph_loop2_loop0
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop2_loop0.body, k_vec_idx0, bind_ok, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    k_vec_idx_mut1, k_cast_usize_u32 0#usize 0#u32 rfl, k_vec_push0, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx_mut2, k_cast_usize_u32 0#usize 0#u32 rfl,
    k_vec_push0, k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]; simp only [k_vec_idx1, bind_ok, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx_mut2,
    k_cast_usize_u32 1#usize 1#u32 rfl, k_vec_push1, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]; simp only [k_vec_idx2, bind_ok, k_vec_len0, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  -- post_order + reverse_in_place -> [0, 1, 2]
  have hpo : opt.cfg.post_order intBranchUnboxSuccs.deref =
      ok (alloc.vec.Vec.from [2#u32, 1#u32, 0#u32] (by scalar_tac)) := intBranchUnbox_post_order
  unfold intBranchUnboxSuccs at hpo
  rw [hpo, bind_ok]
  have hrev : opt.cfg.reverse_in_place (Slice.from [2#u32, 1#u32, 0#u32] (by scalar_tac)) =
      ok (Slice.from [0#u32, 1#u32, 2#u32] (by scalar_tac)) := by
    have hswap : core.slice.Slice.swap (Slice.from [2#u32, 1#u32, 0#u32] (by scalar_tac)) 0#usize 2#usize =
        ok (Slice.from [0#u32, 1#u32, 2#u32] (by scalar_tac)) := by
      unfold core.slice.Slice.swap
      simp [k_slice_idx0, k_slice_idx2, k_slice_update0, k_slice_update2]
    unfold opt.cfg.reverse_in_place opt.cfg.reverse_in_place_loop
    simp only [k_slice_len3]
    rw [loop.eq_1]; simp only [opt.cfg.reverse_in_place_loop.body,
      k_div_usize 3#usize 2#usize 1#usize (by decide) rfl, bind_ok,
      show (0#usize < 1#usize) by decide, ↓reduceIte,
      k_usize_sub 3#usize 1#usize 2#usize rfl, k_usize_sub 2#usize 0#usize 2#usize rfl,
      hswap, k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  simp only [k_vec_deref_mut, bind_ok, k_prod_cases, hrev, k_slice_val_from]
  -- rpo_index & idom resize
  rw [k_vec_resize3 core.clone.CloneU32 opt.cfg.NONE rfl, bind_ok]
  -- loop3: rpo_index = [0, 1, 2]
  unfold opt.cfg.build_graph_loop3
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop3.body, k_vec_len3, show (0#usize < 3#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut0,
    k_prod_cases, k_cast_usize_u32 0#usize 0#u32 rfl, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx_mut1, k_prod_cases,
    k_cast_usize_u32 1#usize 1#u32 rfl, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx_mut2, k_prod_cases,
    k_cast_usize_u32 2#usize 2#u32 rfl, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  -- loop4: idom fixpoint -> [0, 0, 0]
  have hinter10 : ∀ id2, opt.cfg.intersect
      (Slice.from [0#u32, 0#u32, id2] (by scalar_tac))
      (Slice.from [0#u32, 1#u32, 2#u32] (by scalar_tac)) 1#u32 0#u32 = ok 0#u32 := by
    intro id2
    unfold opt.cfg.intersect opt.cfg.intersect_loop0
    rw [loop.eq_1]; simp only [opt.cfg.intersect_loop0.body,
      show ((1#u32 : U32) != 0#u32) = true by decide, ↓reduceIte, opt.cfg.intersect_loop0_loop0,
      opt.cfg.intersect_loop0_loop1]
    rw [loop.eq_1]; simp only [opt.cfg.intersect_loop0_loop0.body, lift,
      k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl,
      k_slice_idx0, k_slice_idx1, bind_ok, show (1#u32 > 0#u32) by decide, ↓reduceIte]
    rw [loop.eq_1]; simp only [k_cast_u32_usize 0#u32 0#usize rfl,
      k_slice_idx0, bind_ok, show ¬ (0#u32 > 0#u32) by decide, ↓reduceIte]
    rw [loop.eq_1]; simp only [opt.cfg.intersect_loop0_loop1.body, lift,
      k_cast_u32_usize 0#u32 0#usize rfl, k_slice_idx0, bind_ok,
      show ¬ (0#u32 > 0#u32) by decide, ↓reduceIte]
    rw [loop.eq_1]; simp only [show ((0#u32 : U32) != 0#u32) = false by decide,
      Bool.false_eq_true, ↓reduceIte, bind_ok]
  unfold opt.cfg.build_graph_loop4
  -- pass 1: changed = true -> idom becomes [0, 0, 0]
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop4.body, ↓reduceIte]
  unfold opt.cfg.build_graph_loop4_loop0
  -- i = 1 (node 1, preds = [0]): new_idom = 0 != NONE -> idom[1] = 0, changed = true
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop4_loop0.body, k_vec_len3,
    show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, lift,
    k_cast_u32_usize 1#u32 1#usize rfl]
  unfold opt.cfg.build_graph_loop4_loop0_loop0
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop4_loop0_loop0.body, k_vec_idx1, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 0#u32 0#usize rfl,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx1, k_vec_len1, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    show ((opt.cfg.NONE : U32) != 0#u32) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx_mut1, k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
  -- i = 2 (node 2, preds = [0, 1]): new_idom = intersect(0, 1) = 0 -> idom[2] = 0
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx2, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx2, k_vec_len2, show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    lift, k_cast_u32_usize 1#u32 1#usize rfl,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    show ((0#u32 : U32) = opt.cfg.NONE) = false by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    Bool.false_eq_true, k_vec_deref, hinter10 opt.cfg.NONE, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx2, k_vec_len2, show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    show ((opt.cfg.NONE : U32) != 0#u32) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx_mut2, k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- pass 2: changed = false!
  rw [loop.eq_1]; simp only [↓reduceIte]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx1, k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx1, k_vec_len1, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    show ((0#u32 : U32) != 0#u32) = false by decide, Bool.false_eq_true, k_prod_cases,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx2, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx2, k_vec_len2, show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    lift, k_cast_u32_usize 1#u32 1#usize rfl,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    show ((0#u32 : U32) = opt.cfg.NONE) = false by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    Bool.false_eq_true, k_vec_deref, hinter10 0#u32, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [k_vec_idx2, k_vec_len2, show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    show ((0#u32 : U32) != 0#u32) = false by decide, Bool.false_eq_true, k_prod_cases,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  -- kid_start resize (4): [0, 0, 0, 0]
  rw [k_vec_resize core.clone.CloneU32 4#usize 0#u32 rfl (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  -- loop5: count children -> kid_start = [0, 2, 0, 0]
  unfold opt.cfg.build_graph_loop5
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop5.body, k_vec_len3,
    show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 1#usize 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_u32_add 0#u32 1#u32 1#u32 rfl,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_cast_u32_usize 0#u32 0#usize rfl, k_usize_add 0#usize 1#usize 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_u32_add 1#u32 1#u32 2#u32 rfl,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  -- loop6: prefix sum -> [0, 2, 2, 2]
  unfold opt.cfg.build_graph_loop6
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop6.body, show (0#usize < 3#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_u32_add 2#u32 0#u32 2#u32 rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx_mut2, k_prod_cases,
    k_u32_add 0#u32 2#u32 2#u32 rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl, k_vec_idx_mut3, k_prod_cases,
    k_u32_add 0#u32 2#u32 2#u32 rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  -- loop7: copy kid_start -> cur = [0, 2, 2]
  unfold opt.cfg.build_graph_loop7
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop7.body, show (0#usize < 3#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_vec_idx_mut0, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_vec_idx_mut1, k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok,
    k_vec_idx_mut2, k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_idx3, k_cast_u32_usize 2#u32 2#usize rfl]
  -- kids resize (2)
  rw [k_vec_resize2 core.clone.CloneU32 0#u32 rfl, bind_ok]
  -- loop8: fill kids = [1, 2]
  unfold opt.cfg.build_graph_loop8
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop8.body, k_vec_len3,
    show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, k_vec_idx0, bind_ok, lift,
    k_cast_u32_usize 1#u32 1#usize rfl,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut0, k_prod_cases,
    k_u32_add 0#u32 1#u32 1#u32 rfl, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, k_vec_idx0, bind_ok,
    k_cast_u32_usize 2#u32 2#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl,
    show ((0#u32 : U32) != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut0, k_prod_cases,
    k_u32_add 1#u32 1#u32 2#u32 rfl, k_vec_idx_mut1, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  -- loop9: DFS dom_first/dom_last on tree 0 -> [1, 2]
  simp only [k_stack_new, bind_ok,
    k_stack_push_len _ [] h_len0 0#usize 1#usize rfl rfl (by scalar_tac),
    List.nil_append, k_u32_add 0#u32 1#u32 1#u32 rfl]
  unfold opt.cfg.build_graph_loop9
  -- iter 1: (0, 0), child 0 = 1 -> push (1, 0), top becomes (0, 1)
  rw [loop.eq_1]; simp only [opt.cfg.build_graph_loop9.body, opt.util.Stack.is_empty,
    show ¬ (1#usize = 0#usize) by decide, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok,
    opt.util.Stack.top_mut, k_usize_sub 1#usize 1#usize 0#usize rfl,
    k_vec_idx_mut0, k_prod_cases, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_idx0, k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx1,
    k_u32_add 0#u32 0#u32 0#u32 rfl, show (0#u32 < 2#u32) by decide,
    k_u32_add 0#u32 1#u32 1#u32 rfl, k_cast_u32_usize 1#u32 1#usize rfl,
    k_vec_idx_mut1, k_u32_add 1#u32 1#u32 2#u32 rfl,
    k_stack_push_len _ [(0#u32, 1#u32)] (by scalar_tac) 1#usize 2#usize rfl rfl (by scalar_tac),
    List.cons_append, List.nil_append]
  -- iter 2: (1, 0), lo=2, hi=2 -> dom_last[1]=1, pop
  rw [loop.eq_1]; simp only [show ¬ (2#usize = 0#usize) by decide, decide_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok, k_usize_sub 2#usize 1#usize 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_cast_u32_usize 1#u32 1#usize rfl,
    k_vec_idx1, k_usize_add 1#usize 1#usize 2#usize rfl, k_vec_idx2,
    k_u32_add 2#u32 0#u32 2#u32 rfl, show ¬ (2#u32 < 2#u32) by decide,
    k_sub_u32 2#u32 1#u32 1#u32 (by decide) rfl, opt.util.Stack.take]
  -- iter 3: (0, 1), child 1 = 2 -> push (2, 0), top becomes (0, 2)
  rw [loop.eq_1]; simp only [show ¬ (1#usize = 0#usize) by decide, decide_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok, k_usize_sub 1#usize 1#usize 0#usize rfl,
    k_vec_idx_mut0, k_prod_cases, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_idx0, k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx1,
    k_u32_add 0#u32 1#u32 1#u32 rfl, show (1#u32 < 2#u32) by decide,
    k_u32_add 1#u32 1#u32 2#u32 rfl, k_cast_u32_usize 1#u32 1#usize rfl,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx_mut2, k_u32_add 2#u32 1#u32 3#u32 rfl,
    k_stack_push_lt _ [(0#u32, 2#u32), (1#u32, 0#u32)] (by scalar_tac) 1#usize 2#usize 1 rfl (by decide) rfl,
    List.set]
  -- iter 4: (2, 0), lo=2, hi=2 -> dom_last[2]=2, pop
  rw [loop.eq_1]; simp only [show ¬ (2#usize = 0#usize) by decide, decide_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok, k_usize_sub 2#usize 1#usize 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_cast_u32_usize 2#u32 2#usize rfl,
    k_vec_idx2, k_usize_add 2#usize 1#usize 3#usize rfl, k_vec_idx3, k_vec_idx1,
    k_u32_add 2#u32 0#u32 2#u32 rfl, show ¬ (2#u32 < 2#u32) by decide,
    k_sub_u32 3#u32 1#u32 2#u32 (by decide) rfl, k_vec_idx_mut2]
  -- iter 5: (0, 2), 2 < 2 false -> dom_last[0]=2, pop
  rw [loop.eq_1]; simp only [show ¬ (1#usize = 0#usize) by decide, decide_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok, k_usize_sub 1#usize 1#usize 0#usize rfl,
    k_vec_idx_mut0, k_prod_cases, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_idx0, k_usize_add 0#usize 1#usize 1#usize rfl, k_vec_idx1,
    k_u32_add 0#u32 2#u32 2#u32 rfl, show ¬ (2#u32 < 2#u32) by decide,
    k_sub_u32 3#u32 1#u32 2#u32 (by decide) rfl]
  -- iter 6: empty -> done
  rw [loop.eq_1]; simp only [decide_true, ↓reduceIte, bind_ok]
  exact ⟨_, rfl⟩

/-! ### 5. Pure-Lean kernel proof of `opt.unbox.unbox_ints` firing (`count = 1#u32`) -/

private theorem k_valtype_ne_i64_term :
    core.cmp.PartialEq.ne.trait_default ssa.ValType.Insts.CoreCmpPartialEqValType
      .I64 .Term = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    ssa.ValType.Insts.CoreCmpPartialEqValType ssa.ValType.Insts.CoreCmpPartialEqValType.eq
    ssa.ValType.read_discriminant
  simp

private theorem k_valtype_ne_term_term :
    core.cmp.PartialEq.ne.trait_default ssa.ValType.Insts.CoreCmpPartialEqValType
      .Term .Term = ok false := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    ssa.ValType.Insts.CoreCmpPartialEqValType ssa.ValType.Insts.CoreCmpPartialEqValType.eq
    ssa.ValType.read_discriminant
  simp

private theorem k_kind_ne_box_no (v : U32) :
    core.cmp.PartialEq.ne.trait_default opt.unbox.Kind.Insts.CoreCmpPartialEqKind
      (.Box v) .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq
    opt.unbox.Kind.read_discriminant
  simp

private theorem k_kind_ne_const_no (c : I64) :
    core.cmp.PartialEq.ne.trait_default opt.unbox.Kind.Insts.CoreCmpPartialEqKind
      (.Const c) .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq
    opt.unbox.Kind.read_discriminant
  simp

private theorem k_kind_ne_arith_no (op : U8) (a b : U32) :
    core.cmp.PartialEq.ne.trait_default opt.unbox.Kind.Insts.CoreCmpPartialEqKind
      (.Arith op a b) .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq
    opt.unbox.Kind.read_discriminant
  simp

private theorem k_kind_eq_box_param (v : U32) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Box v) .Param = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant; simp

private theorem k_kind_eq_const_param (c : I64) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Const c) .Param = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant; simp

private theorem k_kind_eq_arith_param (op : U8) (a b : U32) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Arith op a b) .Param = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant; simp

private theorem k_kind_eq_box_fix (v : U32) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Box v) .Fix = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant; simp

private theorem k_kind_eq_const_fix (c : I64) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Const c) .Fix = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant; simp

private theorem k_kind_eq_arith_fix (op : U8) (a b : U32) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Arith op a b) .Fix = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant; simp

set_option maxHeartbeats 800000 in
theorem intBranchUnbox_unbox_ints :
    opt.unbox.unbox_ints intBranchUnboxProg 0#usize intBranchUnboxFacts =
      ok (1#u32, intBranchUnboxTargetProg, intBranchUnboxNextFacts) := by
  obtain ⟨g, hg⟩ := intBranchUnbox_cfg
  obtain ⟨bs0, hbs0, hbs0Mem⟩ := BeamcCore.Opt.InterfProofs.new_spec 8#usize
  obtain ⟨bs1, hbs1, hbs1Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs0 4#usize
  obtain ⟨bs2, hbs2, hbs2Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs1 6#usize
  obtain ⟨bs3, hbs3, hbs3Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs2 7#usize
  have hcF : ∀ (v : Usize), v.val ≠ 4 → v.val ≠ 6 → v.val ≠ 7 →
      opt.util.BitSet.contains bs3 v = ok false := by
    intro v h4 h6 h7
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h0 : bmem bs0 v.val = false := hbs0Mem v.val
    have h1 : bmem bs1 v.val = false := by rw [hbs1Mem]; simp [h0, h4]
    have h2 : bmem bs2 v.val = false := by rw [hbs2Mem]; simp [h1, h6]
    have h3 : bmem bs3 v.val = false := by rw [hbs3Mem]; simp [h2, h7]
    simpa using congrArg Result.ok h3
  have hc4 : opt.util.BitSet.contains bs3 4#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h1 : bmem bs1 4 = true := by rw [hbs1Mem]; simp
    have h2 : bmem bs2 4 = true := by rw [hbs2Mem]; simp [h1]
    have h3 : bmem bs3 4 = true := by rw [hbs3Mem]; simp [h2]
    simpa using congrArg Result.ok h3
  have hc6 : opt.util.BitSet.contains bs3 6#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h2 : bmem bs2 6 = true := by rw [hbs2Mem]; simp
    have h3 : bmem bs3 6 = true := by rw [hbs3Mem]; simp [h2]
    simpa using congrArg Result.ok h3
  have hc7 : opt.util.BitSet.contains bs3 7#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h3 : bmem bs3 7 = true := by rw [hbs3Mem]; simp
    simpa using congrArg Result.ok h3
  have hc0 : opt.util.BitSet.contains bs3 0#usize = ok false := hcF 0#usize (by decide) (by decide) (by decide)
  have hc1 : opt.util.BitSet.contains bs3 1#usize = ok false := hcF 1#usize (by decide) (by decide) (by decide)
  have hc2 : opt.util.BitSet.contains bs3 2#usize = ok false := hcF 2#usize (by decide) (by decide) (by decide)
  have hc3 : opt.util.BitSet.contains bs3 3#usize = ok false := hcF 3#usize (by decide) (by decide) (by decide)
  have hc5 : opt.util.BitSet.contains bs3 5#usize = ok false := hcF 5#usize (by decide) (by decide) (by decide)
  have harith46 : opt.unbox.arith intBranchUnboxFacts 0#usize 0#u8 4#u32 6#u32 =
      ok (.Arith 0#u8 4#u32 6#u32) := by
    have hadd1 : I64.checked_add 0#i64 1#i64 = some 1#i64 := by decide
    have hadd2 : I64.checked_add 9#i64 1#i64 = some 10#i64 := by decide
    unfold opt.unbox.arith opt.unbox.int_fact opt.facts.Facts.val opt.facts.get opt.facts.int_range
      opt.facts.arith_interval
    simp only [intBranchUnboxFacts, k_vec_idx0, bind_ok, k_vec_deref, lift,
      k_cast_u32_usize 4#u32 4#usize rfl, k_cast_u32_usize 6#u32 6#usize rfl,
      intBranchUnboxValFacts, k_slice_len8, show (4#usize < 8#usize) by decide,
      show (6#usize < 8#usize) by decide, k_slice_idx4, k_slice_idx6,
      ↓reduceIte, k_prod_cases, hadd1, hadd2,
      core.option.Option.is_some, Option.isSome_some]
  have hkindNeNo : core.cmp.PartialEq.ne.trait_default opt.unbox.Kind.Insts.CoreCmpPartialEqKind
      .No .No = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      opt.unbox.Kind.Insts.CoreCmpPartialEqKind opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq
      opt.unbox.Kind.read_discriminant
    simp
  unfold opt.unbox.unbox_ints
  simp only [intBranchUnboxProg, k_vec_idx0, bind_ok]
  rw [intBranchUnbox_def_sites, bind_ok, intBranchUnbox_in_edges, bind_ok, hg, bind_ok]
  simp only [intBranchUnboxFn, k_vec_len8]
  rw [k_vec_resize opt.unbox.Kind.Insts.CoreCloneClone 8#usize .No rfl (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  -- loop0: classify v = 0..7
  unfold opt.unbox.unbox_ints_loop0
  -- v = 0: I64 -> No
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop0.body,
    show (0#usize < 8#usize) by decide, ↓reduceIte, opt.unbox.classify_int_value,
    k_vec_idx0, bind_ok, k_valtype_ne_i64_term, k_vec_idx_mut0, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- v = 1: I64 -> No
  rw [loop.eq_1]; simp only [show (1#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_valtype_ne_i64_term, k_vec_idx_mut1, k_prod_cases,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- v = 2: Bool -> No
  have k_valtype_ne_bool_term :
      core.cmp.PartialEq.ne.trait_default ssa.ValType.Insts.CoreCmpPartialEqValType
        ssa.ValType.Bool ssa.ValType.Term = ok true := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      ssa.ValType.Insts.CoreCmpPartialEqValType ssa.ValType.Insts.CoreCmpPartialEqValType.eq
      ssa.ValType.read_discriminant
    simp
  rw [loop.eq_1]; simp only [show (2#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx2, bind_ok, k_valtype_ne_bool_term, k_vec_idx_mut2, k_prod_cases,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  -- v = 3: I64 -> No
  rw [loop.eq_1]; simp only [show (3#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx3, bind_ok, k_valtype_ne_i64_term, k_vec_idx_mut3, k_prod_cases,
    k_usize_add 3#usize 1#usize 4#usize rfl]
  -- v = 4: Term, BoxI64 4 3 -> Box 3
  rw [loop.eq_1]; simp only [show (4#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx4, bind_ok, k_valtype_ne_term_term, Bool.false_eq_true,
    intBranchUnboxDefs, k_vec_deref, lift,
    k_slice_idx4, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1, intBranchUnboxBlk1,
    k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0, k_vec_idx_mut4,
    k_prod_cases, k_usize_add 4#usize 1#usize 5#usize rfl]
  -- v = 5: I64 -> No
  rw [loop.eq_1]; simp only [show (5#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx5, bind_ok, k_valtype_ne_i64_term, k_vec_idx_mut5,
    k_prod_cases, k_usize_add 5#usize 1#usize 6#usize rfl]
  -- v = 6: Term, ConstSmall 6 1 -> Const 1
  rw [loop.eq_1]; simp only [show (6#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx6, bind_ok, k_valtype_ne_term_term, Bool.false_eq_true,
    k_slice_idx6, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_idx2, k_vec_idx_mut6,
    k_prod_cases, k_usize_add 6#usize 1#usize 7#usize rfl]
  -- v = 7: Term, Add 7 4 6 none -> Arith 0 4 6
  rw [loop.eq_1]; simp only [show (7#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx7, bind_ok, k_valtype_ne_term_term, Bool.false_eq_true,
    k_slice_idx7, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1,
    k_cast_u32_usize 3#u32 3#usize rfl, k_vec_idx3, harith46,
    k_vec_idx_mut7, k_prod_cases,
    k_usize_add 7#usize 1#usize 8#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (8#usize < 8#usize) by decide, ↓reduceIte, bind_ok]
  -- BitSet.new 8
  rw [hbs0, bind_ok]
  -- loop1: seed live set with {4, 6, 7}
  unfold opt.unbox.unbox_ints_loop1
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop1.body,
    show (0#usize < 8#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, hkindNeNo,
    Bool.false_eq_true, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, hkindNeNo, Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx2, bind_ok, hkindNeNo, Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx3, bind_ok, hkindNeNo, Bool.false_eq_true, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show (4#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx4, bind_ok, k_kind_ne_box_no, hbs1, k_prod_cases, k_usize_add 4#usize 1#usize 5#usize rfl]
  rw [loop.eq_1]; simp only [show (5#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx5, bind_ok, hkindNeNo, Bool.false_eq_true, k_usize_add 5#usize 1#usize 6#usize rfl]
  rw [loop.eq_1]; simp only [show (6#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx6, bind_ok, k_kind_ne_const_no, hbs2, k_prod_cases, k_usize_add 6#usize 1#usize 7#usize rfl]
  rw [loop.eq_1]; simp only [show (7#usize < 8#usize) by decide, ↓reduceIte,
    k_vec_idx7, bind_ok, k_kind_ne_arith_no, hbs3, k_prod_cases, k_usize_add 7#usize 1#usize 8#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (8#usize < 8#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2: fixpoint (1 pass, no removals)
  unfold opt.unbox.unbox_ints_loop2
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop2.body, ↓reduceIte,
    opt.unbox.unbox_ints_loop2_loop0]
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop2_loop0.body,
    show (0#usize < 8#usize) by decide, ↓reduceIte, hc0, bind_ok, Bool.false_eq_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 8#usize) by decide, ↓reduceIte, hc1, bind_ok,
    Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 8#usize) by decide, ↓reduceIte, hc2, bind_ok,
    Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 8#usize) by decide, ↓reduceIte, hc3, bind_ok,
    Bool.false_eq_true, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show (4#usize < 8#usize) by decide, ↓reduceIte, hc4, bind_ok,
    k_vec_idx4, k_usize_add 4#usize 1#usize 5#usize rfl]
  rw [loop.eq_1]; simp only [show (5#usize < 8#usize) by decide, ↓reduceIte, hc5, bind_ok,
    Bool.false_eq_true, k_usize_add 5#usize 1#usize 6#usize rfl]
  rw [loop.eq_1]; simp only [show (6#usize < 8#usize) by decide, ↓reduceIte, hc6, bind_ok,
    k_vec_idx6, k_usize_add 6#usize 1#usize 7#usize rfl]
  rw [loop.eq_1]; simp only [show (7#usize < 8#usize) by decide, ↓reduceIte, hc7, bind_ok,
    k_vec_idx7, lift, k_cast_u32_usize 4#u32 4#usize rfl, k_cast_u32_usize 6#u32 6#usize rfl,
    hc4, hc6, k_prod_cases, k_usize_add 7#usize 1#usize 8#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (8#usize < 8#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  -- loop3: interesting = true (v = 7 is Arith)
  unfold opt.unbox.unbox_ints_loop3
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop3.body,
    show (0#usize < 8#usize) by decide, ↓reduceIte, hc0, bind_ok, Bool.false_eq_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 8#usize) by decide, ↓reduceIte, hc1, bind_ok,
    Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 8#usize) by decide, ↓reduceIte, hc2, bind_ok,
    Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 8#usize) by decide, ↓reduceIte, hc3, bind_ok,
    Bool.false_eq_true, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show (4#usize < 8#usize) by decide, ↓reduceIte, hc4, bind_ok,
    k_vec_idx4, Bool.false_eq_true, k_usize_add 4#usize 1#usize 5#usize rfl]
  rw [loop.eq_1]; simp only [show (5#usize < 8#usize) by decide, ↓reduceIte, hc5, bind_ok,
    Bool.false_eq_true, k_usize_add 5#usize 1#usize 6#usize rfl]
  rw [loop.eq_1]; simp only [show (6#usize < 8#usize) by decide, ↓reduceIte, hc6, bind_ok,
    k_vec_idx6, Bool.false_eq_true, k_usize_add 6#usize 1#usize 7#usize rfl]
  rw [loop.eq_1]; simp only [show (7#usize < 8#usize) by decide, ↓reduceIte, hc7, bind_ok,
    k_vec_idx7, k_usize_add 7#usize 1#usize 8#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (8#usize < 8#usize) by decide, ↓reduceIte, bind_ok]
  -- loop4: used_fix = empty (already rewritten by hbs0 above), any_fix = false
  unfold opt.unbox.unbox_ints_loop4
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop4.body,
    show (0#usize < 8#usize) by decide, ↓reduceIte, hc0, bind_ok, Bool.false_eq_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 8#usize) by decide, ↓reduceIte, hc1, bind_ok,
    Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 8#usize) by decide, ↓reduceIte, hc2, bind_ok,
    Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 8#usize) by decide, ↓reduceIte, hc3, bind_ok,
    Bool.false_eq_true, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show (4#usize < 8#usize) by decide, ↓reduceIte, hc4, bind_ok,
    k_vec_idx4, k_usize_add 4#usize 1#usize 5#usize rfl]
  rw [loop.eq_1]; simp only [show (5#usize < 8#usize) by decide, ↓reduceIte, hc5, bind_ok,
    Bool.false_eq_true, k_usize_add 5#usize 1#usize 6#usize rfl]
  rw [loop.eq_1]; simp only [show (6#usize < 8#usize) by decide, ↓reduceIte, hc6, bind_ok,
    k_vec_idx6, k_usize_add 6#usize 1#usize 7#usize rfl]
  rw [loop.eq_1]; simp only [show (7#usize < 8#usize) by decide, ↓reduceIte, hc7, bind_ok,
    k_vec_idx7, lift, k_cast_u32_usize 4#u32 4#usize rfl, k_cast_u32_usize 6#u32 6#usize rfl,
    k_vec_idx4, k_vec_idx6, k_kind_eq_box_fix, k_kind_eq_const_fix, Bool.false_eq_true,
    k_prod_cases, k_usize_add 7#usize 1#usize 8#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (8#usize < 8#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop5: prune unused Fix (none present -> cu unchanged = bs3)
  unfold opt.unbox.unbox_ints_loop5
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop5.body,
    show (0#usize < 8#usize) by decide, ↓reduceIte, hc0, bind_ok, Bool.false_eq_true,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 8#usize) by decide, ↓reduceIte, hc1, bind_ok,
    Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 8#usize) by decide, ↓reduceIte, hc2, bind_ok,
    Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 8#usize) by decide, ↓reduceIte, hc3, bind_ok,
    Bool.false_eq_true, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show (4#usize < 8#usize) by decide, ↓reduceIte, hc4, bind_ok,
    k_vec_idx4, k_kind_eq_box_fix, Bool.false_eq_true, k_usize_add 4#usize 1#usize 5#usize rfl]
  rw [loop.eq_1]; simp only [show (5#usize < 8#usize) by decide, ↓reduceIte, hc5, bind_ok,
    Bool.false_eq_true, k_usize_add 5#usize 1#usize 6#usize rfl]
  rw [loop.eq_1]; simp only [show (6#usize < 8#usize) by decide, ↓reduceIte, hc6, bind_ok,
    k_vec_idx6, k_kind_eq_const_fix, Bool.false_eq_true, k_usize_add 6#usize 1#usize 7#usize rfl]
  rw [loop.eq_1]; simp only [show (7#usize < 8#usize) by decide, ↓reduceIte, hc7, bind_ok,
    k_vec_idx7, k_kind_eq_arith_fix, Bool.false_eq_true, k_usize_add 7#usize 1#usize 8#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (8#usize < 8#usize) by decide, ↓reduceIte, bind_ok]
  -- loop6: shadow allocation -> [MAX, MAX, MAX, MAX, 3, MAX, 8, 9]
  rw [k_vec_resize ssa.ValId.Insts.CoreCloneClone 8#usize core.num.U32.MAX rfl (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, List.replicate]
  unfold opt.unbox.unbox_ints_loop6
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop6.body,
    show (0#usize < 8#usize) by decide, ↓reduceIte, hc0, bind_ok, Bool.false_eq_true, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 8#usize) by decide, ↓reduceIte, hc1, bind_ok,
    Bool.false_eq_true, k_prod_cases, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 8#usize) by decide, ↓reduceIte, hc2, bind_ok,
    Bool.false_eq_true, k_prod_cases, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 8#usize) by decide, ↓reduceIte, hc3, bind_ok,
    Bool.false_eq_true, k_prod_cases, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show (4#usize < 8#usize) by decide, ↓reduceIte, hc4, bind_ok,
    k_vec_idx4, k_vec_idx_mut4, k_prod_cases,
    k_usize_add 4#usize 1#usize 5#usize rfl]
  rw [loop.eq_1]; simp only [show (5#usize < 8#usize) by decide, ↓reduceIte, hc5, bind_ok,
    Bool.false_eq_true, k_prod_cases, k_usize_add 5#usize 1#usize 6#usize rfl]
  rw [loop.eq_1]; simp only [show (6#usize < 8#usize) by decide, ↓reduceIte, hc6, bind_ok,
    k_vec_idx6, lift, k_cast_usize_u32 6#usize 6#u32 rfl,
    intBranchUnboxFacts, intBranchUnboxValFacts, opt.facts.Facts.val, k_vec_idx0, k_vec_deref,
    opt.facts.get, k_cast_u32_usize 6#u32 6#usize rfl, k_slice_len8, show (6#usize < 8#usize) by decide,
    k_slice_idx6, k_vec_idx_mut0, opt.rewrite.new_val, k_vec_len8, k_cast_usize_u32 8#usize 8#u32 rfl,
    opt.facts.Facts.push_val, k_prod_cases]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok,
    k_vec_idx_mut6, k_prod_cases,
    k_usize_add 6#usize 1#usize 7#usize rfl]
  rw [loop.eq_1]; simp only [show (7#usize < 8#usize) by decide, ↓reduceIte, hc7, bind_ok,
    k_vec_idx7, k_cast_usize_u32 7#usize 7#u32 rfl, k_vec_idx0, k_vec_deref,
    k_cast_u32_usize 7#u32 7#usize rfl, k_slice_len9,
    show (7#usize < 9#usize) by decide, k_slice_idx7, k_vec_idx_mut0,
    k_vec_len9, k_cast_usize_u32 9#usize 9#u32 rfl, k_prod_cases]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, bind_ok,
    k_vec_idx_mut7, k_prod_cases,
    k_usize_add 7#usize 1#usize 8#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (8#usize < 8#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- index_mut function 0
  simp only [k_vec_idx_mut0, bind_ok, k_prod_cases, k_vec_len3, Bool.false_eq_true, ↓reduceIte]
  -- loop7: rewrite blocks 0, 1, 2
  unfold opt.unbox.unbox_ints_loop7
  -- blk 0: params=[], instrs=[ConstSmall 0 5, ConstSmall 1 10, CmpLt 2 0 1] (none in {4,6,7})
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop7.body, show (0#usize < 3#usize) by decide,
    ↓reduceIte, k_vec_idx_mut0, k_vec_idx0, intBranchUnboxBlk0, bind_ok, k_prod_cases, core.mem.replace, k_vec_len3,
    k_usize_add 3#usize 2#usize 5#usize rfl, k_vec_with_capacity, k_vec_new,
    k_vec_clone ssa.ValId.Insts.CoreCloneClone _ (fun _ => rfl)]
  unfold opt.unbox.unbox_ints_loop7_loop0
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop7_loop0.body, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  unfold opt.unbox.unbox_ints_loop7_loop1
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop7_loop1.body, k_vec_len3, k_vec_len1,
    show (0#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases,
    ssa.SsaInstr.Insts.CoreCloneClone.clone, ssa.ValId.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneI64.clone, opt.ir.instr_defs, k_vec_new, k_vec_push0,
    lift, k_cast_u32_usize 0#u32 0#usize rfl, show (0#usize < 8#usize) by decide, hc0,
    Bool.false_eq_true, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1,
    k_vec_idx0, bind_ok, k_vec_len1, k_prod_cases, k_vec_push1,
    k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 8#usize) by decide, hc1,
    Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2,
    k_vec_idx0, bind_ok, k_vec_len1, k_prod_cases, k_vec_push2,
    k_cast_u32_usize 2#u32 2#usize rfl, show (2#usize < 8#usize) by decide, hc2,
    Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- blk 1: params=[3] (not in {4,6,7}), instrs=[BoxI64 4 3, UnboxI64 5 4 2, ConstSmall 6 1, Add 7 4 6 none]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte,
    k_vec_idx_mut1, k_vec_idx1, bind_ok, k_prod_cases, core.mem.replace, k_vec_len4,
    k_usize_add 4#usize 2#usize 6#usize rfl, k_vec_with_capacity, k_vec_new,
    k_vec_clone ssa.ValId.Insts.CoreCloneClone _ (fun _ => rfl)]
  rw [loop.eq_1]; simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_cast_u32_usize 3#u32 3#usize rfl, show (3#usize < 8#usize) by decide,
    hc3, Bool.false_eq_true, k_vec_push0, k_prod_cases, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- instr 0: BoxI64 4 3 (Kind.Box 3 -> keep)
  rw [loop.eq_1]; simp only [k_vec_len4, show (0#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_vec_len1, k_prod_cases, k_vec_push0,
    k_cast_u32_usize 4#u32 4#usize rfl, show (4#usize < 8#usize) by decide, hc4,
    k_vec_idx4, Bool.false_eq_true, k_usize_add 0#usize 1#usize 1#usize rfl]
  -- instr 1: UnboxI64 5 4 2 (not in {4,6,7} -> keep)
  rw [loop.eq_1]; simp only [show (1#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx1, k_vec_idx0, bind_ok, k_vec_len1, k_prod_cases, k_vec_push1,
    ssa.BlockId.Insts.CoreCloneClone.clone,
    k_cast_u32_usize 5#u32 5#usize rfl, show (5#usize < 8#usize) by decide, hc5,
    Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  -- instr 2: ConstSmall 6 1 (Kind.Const 1 -> keep + ConstSmall 8 1)
  rw [loop.eq_1]; simp only [show (2#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx2, k_vec_idx0, bind_ok, k_vec_len1, k_prod_cases, k_vec_push2, k_vec_push3,
    k_cast_u32_usize 6#u32 6#usize rfl, show (6#usize < 8#usize) by decide, hc6,
    k_vec_idx6, k_usize_add 2#usize 1#usize 3#usize rfl]
  -- instr 3: Add 7 4 6 none (Kind.Arith 0 4 6 -> Add 9 3 8 none + BoxI64 7 9, count = 1)
  rw [loop.eq_1]; simp only [show (3#usize < 4#usize) by decide, ↓reduceIte,
    k_vec_idx3, k_vec_idx0, bind_ok, k_vec_len1,
    core.option.Option.Insts.CoreCloneClone.clone,
    k_cast_u32_usize 7#u32 7#usize rfl, show (7#usize < 8#usize) by decide, hc7,
    k_vec_idx7, k_cast_u32_usize 4#u32 4#usize rfl, k_cast_u32_usize 6#u32 6#usize rfl,
    k_vec_idx4, k_vec_idx6]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  rw [k_vec_push _ _ _ (by scalar_tac), bind_ok]
  simp only [List.cons_append, List.nil_append, k_u32_add 0#u32 1#u32 1#u32 rfl,
    k_usize_add 3#usize 1#usize 4#usize rfl, bind_ok, k_prod_cases, ↓reduceIte]
  rw [loop.eq_1]; simp only [show ¬ (4#usize < 4#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 2: params=[], instrs=[]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte,
    k_vec_idx_mut2, k_vec_idx2, bind_ok, k_prod_cases, core.mem.replace, intBranchUnboxBlk2,
    k_vec_len0, k_usize_add 0#usize 2#usize 2#usize rfl, k_vec_with_capacity, k_vec_new,
    k_vec_clone ssa.ValId.Insts.CoreCloneClone _ (fun _ => rfl)]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop8: blankMasks = [[], [false], []]
  unfold opt.unbox.unbox_ints_loop8
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop8.body, show (0#usize < 3#usize) by decide,
    ↓reduceIte, opt.unbox.edge_len, k_vec_idx0, bind_ok, k_vec_len0]
  rw [k_vec_resize0 core.clone.CloneBool false rfl, bind_ok]
  simp only [k_vec_push0, bind_ok, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok, k_vec_len1]
  rw [k_vec_resize1 core.clone.CloneBool false rfl, bind_ok]
  simp only [k_vec_push1, bind_ok, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx2, bind_ok, k_vec_len0]
  rw [k_vec_resize0 core.clone.CloneBool false rfl, bind_ok]
  simp only [k_vec_push2, bind_ok, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  -- loop9: no params in {4, 6, 7} -> masks unchanged
  unfold opt.unbox.unbox_ints_loop9
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop9.body, show (0#usize < 8#usize) by decide,
    ↓reduceIte, hc0, bind_ok, Bool.false_eq_true, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 8#usize) by decide, ↓reduceIte, hc1, bind_ok,
    Bool.false_eq_true, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show (2#usize < 8#usize) by decide, ↓reduceIte, hc2, bind_ok,
    Bool.false_eq_true, k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show (3#usize < 8#usize) by decide, ↓reduceIte, hc3, bind_ok,
    Bool.false_eq_true, k_usize_add 3#usize 1#usize 4#usize rfl]
  rw [loop.eq_1]; simp only [show (4#usize < 8#usize) by decide, ↓reduceIte, hc4, bind_ok,
    k_vec_idx4, k_kind_eq_box_param, Bool.false_eq_true, k_usize_add 4#usize 1#usize 5#usize rfl]
  rw [loop.eq_1]; simp only [show (5#usize < 8#usize) by decide, ↓reduceIte, hc5, bind_ok,
    Bool.false_eq_true, k_usize_add 5#usize 1#usize 6#usize rfl]
  rw [loop.eq_1]; simp only [show (6#usize < 8#usize) by decide, ↓reduceIte, hc6, bind_ok,
    k_vec_idx6, k_kind_eq_const_param, Bool.false_eq_true, k_usize_add 6#usize 1#usize 7#usize rfl]
  rw [loop.eq_1]; simp only [show (7#usize < 8#usize) by decide, ↓reduceIte, hc7, bind_ok,
    k_vec_idx7, k_kind_eq_arith_param, Bool.false_eq_true, k_usize_add 7#usize 1#usize 8#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (8#usize < 8#usize) by decide, ↓reduceIte, bind_ok]
  -- loop10: remap terminators
  have hremap1 : ∀ sh, opt.unbox.remap_args
      (Slice.from [false] (by scalar_tac)) (Slice.from [0#u32] (by scalar_tac)) sh =
      ok (alloc.vec.Vec.from [0#u32] (by scalar_tac)) := by
    intro sh
    unfold opt.unbox.remap_args opt.unbox.remap_args_loop
    simp only [k_slice_len1, k_vec_with_capacity]
    rw [loop.eq_1]; simp only [opt.unbox.remap_args_loop.body, k_slice_len1,
      show (0#usize < 1#usize) by decide, ↓reduceIte, k_slice_idx0, bind_ok, Bool.false_eq_true,
      k_vec_push0, k_usize_add 0#usize 1#usize 1#usize rfl]
    rw [loop.eq_1]; simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  have hremap0 : ∀ sh, opt.unbox.remap_args
      (Slice.from ([] : List Bool) (by scalar_tac)) (Slice.from ([] : List U32) (by scalar_tac)) sh =
      ok (alloc.vec.Vec.from ([] : List U32) (by scalar_tac)) := by
    intro sh
    unfold opt.unbox.remap_args opt.unbox.remap_args_loop
    simp only [k_slice_len0, k_vec_with_capacity]
    rw [loop.eq_1]; simp only [opt.unbox.remap_args_loop.body, k_slice_len0,
      show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]
  unfold opt.unbox.unbox_ints_loop10
  -- blk 0: Branch 2 1 [0] 2 []
  rw [loop.eq_1]; simp only [opt.unbox.unbox_ints_loop10.body, show (0#usize < 3#usize) by decide,
    ↓reduceIte, k_vec_idx_mut0, opt.unbox.remap_terminator, opt.ir.term_arms, k_vec_new,
    k_vec_push0, k_vec_push1, opt.unbox.remap_terminator_loop, bind_ok, k_prod_cases]
  simp only [show ssa.TERM_ARM_THEN = opt.ir.ARM_THEN by unfold opt.ir.ARM_THEN; rfl,
    show ssa.TERM_ARM_ELSE = opt.ir.ARM_ELSE by unfold opt.ir.ARM_ELSE; rfl]
  rw [loop.eq_1]; simp only [opt.unbox.remap_terminator_loop.body, k_vec_len2,
    show (0#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases,
    opt.ir.arm_args_mut, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    k_vec_deref, k_slice_idx1, hremap1, k_usize_add 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]; simp only [show (1#usize < 2#usize) by decide, ↓reduceIte, k_vec_idx1, bind_ok,
    k_prod_cases, opt.ir.arm_args_mut,
    show ¬ (opt.ir.ARM_ELSE = opt.ir.ARM_THEN) by unfold opt.ir.ARM_ELSE opt.ir.ARM_THEN ssa.TERM_ARM_ELSE ssa.TERM_ARM_THEN; decide,
    k_cast_u32_usize 2#u32 2#usize rfl, k_vec_deref,
    k_slice_idx2, hremap0, k_usize_add 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 0#usize 1#usize 1#usize rfl]
  -- blk 1: Return [7]
  rw [loop.eq_1]; simp only [show (1#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx_mut1,
    bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 1#usize 1#usize 2#usize rfl]
  -- blk 2: Unreachable
  rw [loop.eq_1]; simp only [show (2#usize < 3#usize) by decide, ↓reduceIte, k_vec_idx_mut2,
    bind_ok, k_prod_cases]
  rw [loop.eq_1]; simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_usize_add 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]; simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  rfl

end BeamcProofs.Opt.Extracted.UnboxScalar
