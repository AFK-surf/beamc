import BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTraceWitness
import BeamcProofs.Opt.FullPassSound.ExtractedCleanupPassesFullTrace

/-! # First Real `source ≠ target` Non-Reflexive Closed-Loop `FullTraceRefines` Witness (`opt.rewrite.merge_blocks`)

Purely symbolic (**zero-`cbv`**, **zero-`*Cbv`-dependency**, **zero-`.missing`**,
**zero-`FullTraceRefines.refl`**) end-to-end closed-loop witness running real
Aeneas-extracted `BeamcCore.Opt.opt.rewrite.merge_blocks` on a concrete
non-empty 1-function, 1-export, 2-block program `witnessJumpProg` (`m:f/0`):

- Source `witnessJumpFn`:
  - `bb0`: `Jump bb1 []`
  - `bb1`: `v0 := ConstSmall 42; Return [v0]`
- Target `witnessMergedFn` (`opt.rewrite.merge_blocks witnessJumpFn = ok (1#u32, witnessMergedFn)`):
  - `bb0`: `v0 := ConstSmall 42; Return [v0]`
  - `bb1`: `Unreachable`

After lowering BOTH programs through real `CoreToFullSsa.program`:
1. **`source ≠ target`** (at `pc = 0`, `source` has `.control (.jump ...)` while
   `target` has `.prim ⟨.move, ...⟩`), so `FullTraceRefines.refl` is impossible;
2. Drives the real non-trivial `Relocation` (`pc 0 → pc 1` removed edge,
   `pc 1 ↔ pc 0`, `pc 2 ↔ pc 1`) and both `MergeBlocks.Site.merged` and
   `MergeBlocks.Site.unchanged` (`.primitive` + `.returns`, **0 `.missing`**)
   through **`extracted_merge_blocks_fullTraceRefines`** (asymmetric 3-step
   source vs 2-step target stuttering);
3. Executes real exported call `witnessJumpCall` (`m:f/0` → `⟨0, 0⟩`) on
   `target` to `[Event.evReturn (.int 42)]` and transfers that observable trace
   back to `source` via `hft.finite`.
-/

namespace BeamcProofs.Opt.FullPassSound.NonReflexiveMergeBlocksWitness

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open Spec FullMachine FullSsa Opt.Extracted Opt.Extracted.ProgramSimulation
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTraceWitness
open BeamcProofs.Opt.FullPassSound.ExtractedCleanupPassesFullTrace

/-! ## Section 1: Concrete 2-Block Non-Empty `SsaProgram` Pair (`source ≠ target`) -/

/-- Entry block `bb0`: unconditional jump to `bb1` with no args. -/
def witnessJumpBlock0 : ssa.SsaBlock where
  id := 0#u32
  params := alloc.vec.Vec.new _
  instrs := alloc.vec.Vec.new _
  term := .Jump 1#u32 (alloc.vec.Vec.new _)

/-- Single-predecessor block `bb1`: `v0 := ConstSmall 42; Return [v0]`. -/
def witnessJumpBlock1 : ssa.SsaBlock where
  id := 1#u32
  params := alloc.vec.Vec.new _
  instrs := alloc.vec.Vec.from [.ConstSmall 0#u32 42#i64] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac))

/-- Merged entry block `bb0'`: `v0 := ConstSmall 42; Return [v0]`. -/
def witnessMergedBlock0 : ssa.SsaBlock where
  id := 0#u32
  params := alloc.vec.Vec.new _
  instrs := alloc.vec.Vec.from [.ConstSmall 0#u32 42#i64] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac))

/-- Emptied successor block `bb1'`: `Unreachable`. -/
def witnessMergedBlock1 : ssa.SsaBlock where
  id := 1#u32
  params := alloc.vec.Vec.new _
  instrs := alloc.vec.Vec.new _
  term := .Unreachable

def witnessJumpFn : ssa.SsaFunction where
  id := 0#u32
  mod_atom := 0#u32
  fun_atom := 1#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.new _
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [witnessJumpBlock0, witnessJumpBlock1] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.Term] (by scalar_tac)

def witnessMergedFn : ssa.SsaFunction where
  id := 0#u32
  mod_atom := 0#u32
  fun_atom := 1#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.new _
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [witnessMergedBlock0, witnessMergedBlock1] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.Term] (by scalar_tac)

def witnessJumpProg : ssa.SsaProgram where
  atom_table := alloc.vec.Vec.from ["m", "f"] (by scalar_tac)
  functions := alloc.vec.Vec.from [witnessJumpFn] (by scalar_tac)
  exports := alloc.vec.Vec.from [(0#u32, 1#u32, 0#u32, 0#u32)] (by scalar_tac)
  literals := alloc.vec.Vec.new _
  on_load := alloc.vec.Vec.new _
  records := alloc.vec.Vec.new _

def witnessMergedProg : ssa.SsaProgram where
  atom_table := alloc.vec.Vec.from ["m", "f"] (by scalar_tac)
  functions := alloc.vec.Vec.from [witnessMergedFn] (by scalar_tac)
  exports := alloc.vec.Vec.from [(0#u32, 1#u32, 0#u32, 0#u32)] (by scalar_tac)
  literals := alloc.vec.Vec.new _
  on_load := alloc.vec.Vec.new _
  records := alloc.vec.Vec.new _

/-- Dedicated exported call `m:f/0` targeting `witnessJumpProg` / `witnessMergedProg`. -/
def witnessJumpCall : ExportedCall where
  modAtom := 0
  funAtom := 1
  args := []

/-! ## Section 2: Pure-Symbolic (0 `cbv`) Evaluation of Real `opt.rewrite.merge_blocks` -/

private theorem loop_cont {α β : Type} (body : α → Result (ControlFlow α β)) (x y : α)
    (h : body x = ok (cont y)) : loop body x = loop body y := by
  rw [loop.eq_1, h, bind_ok]

private theorem loop_done {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (r : β)
    (h : body x = ok (done r)) : loop body x = ok r := by
  rw [loop.eq_1, h, bind_ok]

private theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (g : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); g x y) = g a b := by
  rw [bind_ok]; rfl

private theorem bind_ok_triple {α β γ δ : Type} (a : α) (b : β) (c : γ) (g : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); g x y z) = g a b c := by
  rw [bind_ok]; rfl

private theorem usize_zero_add_one : (0#usize + 1#usize : Result Usize) = ok 1#usize := by
  have h := UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac)
  cases hadd : (0#usize + 1#usize : Result Usize) with
  | ret r =>
    rw [hadd] at h
    have hv : r.val = (0#usize).val + (1#usize).val := (Aeneas.Std.WP.spec_ok r).mp h
    exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  | vis e f => rw [hadd] at h; exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div => rw [hadd] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem usize_one_add_one : (1#usize + 1#usize : Result Usize) = ok 2#usize := by
  have h := UScalar.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac)
  cases hadd : (1#usize + 1#usize : Result Usize) with
  | ret r =>
    rw [hadd] at h
    have hv : r.val = (1#usize).val + (1#usize).val := (Aeneas.Std.WP.spec_ok r).mp h
    exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  | vis e f => rw [hadd] at h; exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div => rw [hadd] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem u32_zero_add_one : (0#u32 + 1#u32 : Result U32) = ok 1#u32 := by
  have h := UScalar.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac)
  cases hadd : (0#u32 + 1#u32 : Result U32) with
  | ret r =>
    rw [hadd] at h
    have hv : r.val = (0#u32).val + (1#u32).val := (Aeneas.Std.WP.spec_ok r).mp h
    exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  | vis e f => rw [hadd] at h; exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div => rw [hadd] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem u32_cast_usize_zero : (UScalar.cast .Usize 0#u32 : Usize) = 0#usize :=
  UScalar.eq_of_val_eq (by scalar_tac)

private theorem u32_cast_usize_one : (UScalar.cast .Usize 1#u32 : Usize) = 1#usize :=
  UScalar.eq_of_val_eq (by scalar_tac)

private theorem usize_cast_u32_zero : (UScalar.cast .U32 0#usize : U32) = 0#u32 :=
  UScalar.eq_of_val_eq (by scalar_tac)

private theorem vec_push_singleton {T : Type} (x : T) :
    alloc.vec.Vec.push (alloc.vec.Vec.new T) x =
      ok (alloc.vec.Vec.from [x] (by scalar_tac)) := by
  have hlt : (alloc.vec.Vec.new T).length < Usize.max := by
    change 0 < Usize.max; scalar_tac
  have h := alloc.vec.Vec.push_spec (alloc.vec.Vec.new T) x hlt
  cases hp : alloc.vec.Vec.push (alloc.vec.Vec.new T) x with
  | ret v =>
    rw [hp] at h
    have hv := (Aeneas.Std.WP.spec_ok v).mp h
    apply congrArg ok
    apply alloc.vec.Vec.ext
    rw [hv]; rfl
  | vis e f => rw [hp] at h; exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div => rw [hp] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem vec_resize_to_zero {T : Type} (cl : core.clone.Clone T)
    (v : alloc.vec.Vec T) (x : T) (hcl : cl.clone x = ok x) :
    alloc.vec.Vec.resize cl v 0#usize x = ok (alloc.vec.Vec.new T) := by
  have h := alloc.vec.Vec.resize_spec cl v 0#usize x hcl
  cases hr : alloc.vec.Vec.resize cl v 0#usize x with
  | ret nv =>
    rw [hr] at h
    have hv := (Aeneas.Std.WP.spec_ok nv).mp h
    apply congrArg ok
    apply alloc.vec.Vec.ext
    rw [hv]; simp [alloc.vec.Vec.new, List.resize]
  | vis e f => rw [hr] at h; exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div => rw [hr] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem vec_resize_from_empty_two {T : Type} (cl : core.clone.Clone T)
    (x : T) (hcl : cl.clone x = ok x) :
    alloc.vec.Vec.resize cl (alloc.vec.Vec.new T) 2#usize x =
      ok (alloc.vec.Vec.from [x, x] (by scalar_tac)) := by
  have h := alloc.vec.Vec.resize_spec cl (alloc.vec.Vec.new T) 2#usize x hcl
  cases hr : alloc.vec.Vec.resize cl (alloc.vec.Vec.new T) 2#usize x with
  | ret nv =>
    rw [hr] at h
    have hv := (Aeneas.Std.WP.spec_ok nv).mp h
    apply congrArg ok
    apply alloc.vec.Vec.ext
    rw [hv]; rfl
  | vis e f => rw [hr] at h; exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div => rw [hr] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim

private theorem vec_index_mut_at {T : Type} (v : alloc.vec.Vec T) (i : Usize) (x : T)
    (hlt : i.val < v.val.length) (hget : v.val[i.val] = x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
      ok (x, fun y => v.set i y) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  have hspec := alloc.vec.Vec.index_mut_usize_spec v i hlt
  cases hm : alloc.vec.Vec.index_mut_usize v i with
  | ret p =>
    rw [hm] at hspec
    obtain ⟨h1, h2⟩ := (Aeneas.Std.WP.spec_ok p).mp hspec
    exact congrArg ok (Prod.ext (h1.trans hget) h2)
  | vis e f => rw [hm] at hspec; exact ((Aeneas.Std.WP.spec_vis e f).mp hspec).elim
  | div => rw [hm] at hspec; exact (Aeneas.Std.WP.spec_div.mp hspec).elim

private theorem slice_index_mut_zero {T : Type} (s : Slice T) (x : T) (h : s.val = [x]) :
    Slice.index_mut_usize s 0#usize = ok (x, fun y => s.set 0#usize y) := by
  have hlt : (0#usize).val < s.length := by
    simp only [Slice.length, h, List.length_singleton, UScalar.ofNatCore_val_eq]; omega
  have hspec := Slice.index_mut_usize_spec s 0#usize hlt
  cases hm : Slice.index_mut_usize s 0#usize with
  | ret p =>
    rw [hm] at hspec
    obtain ⟨h1, h2⟩ := (Aeneas.Std.WP.spec_ok p).mp hspec
    have hx : p.1 = x := by
      rw [h1]; simp only [UScalar.ofNatCore_val_eq, h, List.getElem_cons_zero]
    exact congrArg ok (Prod.ext hx h2)
  | vis e f => rw [hm] at hspec; exact ((Aeneas.Std.WP.spec_vis e f).mp hspec).elim
  | div => rw [hm] at hspec; exact (Aeneas.Std.WP.spec_div.mp hspec).elim

private def preds01 : alloc.vec.Vec U32 := alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac)
private def subst0 : alloc.vec.Vec ssa.ValId := alloc.vec.Vec.from [0#u32] (by scalar_tac)

private theorem witnessJump_pred_counts :
    opt.rewrite.pred_counts witnessJumpFn = ok preds01 := by
  let c0 : alloc.vec.Vec U32 := alloc.vec.Vec.from [0#u32, 0#u32] (by scalar_tac)
  let arm0 : alloc.vec.Vec (U32 × ssa.BlockId) :=
    alloc.vec.Vec.from [(opt.ir.ARM_JUMP, 1#u32)] (by scalar_tac)
  have h00_0 : opt.rewrite.pred_counts_loop0_loop0 2#usize c0 witnessJumpBlock0 0#usize =
      ok (c0, witnessJumpBlock0.term) := by
    unfold opt.rewrite.pred_counts_loop0_loop0
    have hlen : alloc.vec.Vec.len witnessJumpBlock0.instrs = 0#usize := rfl
    rw [loop_done _ _ (c0, witnessJumpBlock0.term) (by
      simp only [opt.rewrite.pred_counts_loop0_loop0.body, hlen,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have h01_0 : opt.rewrite.pred_counts_loop0_loop1 2#usize c0 arm0 0#usize = ok preds01 := by
    unfold opt.rewrite.pred_counts_loop0_loop1
    have halen : alloc.vec.Vec.len arm0 = 1#usize := rfl
    have ha0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U32 × ssa.BlockId))
        arm0 0#usize = ok (opt.ir.ARM_JUMP, 1#u32) := rfl
    have hmut1 := vec_index_mut_at c0 1#usize 0#u32 (by decide) rfl
    have hset1 : c0.set 1#usize 1#u32 = preds01 := by
      apply alloc.vec.Vec.ext; simp only [alloc.vec.Vec.set_val_eq, c0, preds01]; rfl
    rw [loop_cont _ _ (preds01, 1#usize) (by
      unfold opt.rewrite.pred_counts_loop0_loop1.body
      simp only [halen, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte]
      rw [ha0, bind_ok_pair]
      simp only [lift, u32_cast_usize_one, bind_ok, UScalar.ofNatCore_val_eq,
        show (1 : Nat) < 2 by omega, ↓reduceIte]
      rw [hmut1, bind_ok_pair, u32_zero_add_one, bind_ok, bind_ok, usize_zero_add_one, bind_ok]
      exact congrArg (fun v => ok (cont (v, 1#usize))) hset1)]
    rw [loop_done _ _ preds01 (by
      simp only [opt.rewrite.pred_counts_loop0_loop1.body, halen,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have h00_1 : opt.rewrite.pred_counts_loop0_loop0 2#usize preds01 witnessJumpBlock1 0#usize =
      ok (preds01, witnessJumpBlock1.term) := by
    unfold opt.rewrite.pred_counts_loop0_loop0
    have hlen : alloc.vec.Vec.len witnessJumpBlock1.instrs = 1#usize := rfl
    have hi0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        witnessJumpBlock1.instrs 0#usize = ok (.ConstSmall 0#u32 42#i64) := rfl
    rw [loop_cont _ _ (preds01, 1#usize) (by
      unfold opt.rewrite.pred_counts_loop0_loop0.body
      simp only [hlen, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
        hi0, opt.ir.instr_side_exit, bind_ok, usize_zero_add_one])]
    rw [loop_done _ _ (preds01, witnessJumpBlock1.term) (by
      simp only [opt.rewrite.pred_counts_loop0_loop0.body, hlen,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have h01_1 : opt.rewrite.pred_counts_loop0_loop1 2#usize preds01
      (alloc.vec.Vec.new (U32 × ssa.BlockId)) 0#usize = ok preds01 := by
    unfold opt.rewrite.pred_counts_loop0_loop1
    have halen : alloc.vec.Vec.len (alloc.vec.Vec.new (U32 × ssa.BlockId)) = 0#usize := rfl
    rw [loop_done _ _ preds01 (by
      simp only [opt.rewrite.pred_counts_loop0_loop1.body, halen,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have hloop0 : opt.rewrite.pred_counts_loop0 witnessJumpFn.blocks 2#usize c0
      (alloc.vec.Vec.new (U32 × ssa.BlockId)) 0#usize = ok preds01 := by
    unfold opt.rewrite.pred_counts_loop0
    have hb0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        witnessJumpFn.blocks 0#usize = ok witnessJumpBlock0 := rfl
    have hb1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        witnessJumpFn.blocks 1#usize = ok witnessJumpBlock1 := rfl
    rw [loop_cont _ _ (preds01, arm0, 1#usize) (by
      unfold opt.rewrite.pred_counts_loop0.body
      simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq, show (0 : Nat) < 2 by omega, ↓reduceIte]
      rw [hb0, bind_ok, h00_0, bind_ok_pair,
        vec_resize_to_zero (BuiltinClone (U32 × ssa.BlockId)) _ (0#u32, 0#u32) rfl, bind_ok]
      have hpush : alloc.vec.Vec.push (alloc.vec.Vec.new (U32 × ssa.BlockId))
          (opt.ir.ARM_JUMP, 1#u32) = ok arm0 := vec_push_singleton _
      have harms : opt.ir.term_arms witnessJumpBlock0.term
          (alloc.vec.Vec.new (U32 × ssa.BlockId)) = ok arm0 := by
        unfold opt.ir.term_arms; unfold opt.ir.ARM_JUMP at hpush; exact hpush
      rw [harms, bind_ok, h01_0, bind_ok, usize_zero_add_one, bind_ok])]
    rw [loop_cont _ _ (preds01, alloc.vec.Vec.new (U32 × ssa.BlockId), 2#usize) (by
      unfold opt.rewrite.pred_counts_loop0.body
      simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq, show (1 : Nat) < 2 by omega, ↓reduceIte]
      rw [hb1, bind_ok, h00_1, bind_ok_pair,
        vec_resize_to_zero (BuiltinClone (U32 × ssa.BlockId)) _ (0#u32, 0#u32) rfl, bind_ok]
      have harms : opt.ir.term_arms witnessJumpBlock1.term
          (alloc.vec.Vec.new (U32 × ssa.BlockId)) = ok (alloc.vec.Vec.new (U32 × ssa.BlockId)) := rfl
      rw [harms, bind_ok, h01_1, bind_ok, usize_one_add_one, bind_ok])]
    rw [loop_done _ _ preds01 (by
      simp only [opt.rewrite.pred_counts_loop0.body,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  unfold opt.rewrite.pred_counts
  have hnb : alloc.vec.Vec.len witnessJumpFn.blocks = 2#usize := rfl
  rw [hnb]
  dsimp only
  have hres : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) 2#usize 0#u32 = ok c0 :=
    vec_resize_from_empty_two core.clone.CloneU32 0#u32 rfl
  rw [hres, bind_ok, hloop0]

private theorem witnessJump_identity_subst :
    opt.rewrite.identity_subst 1#usize = ok subst0 := by
  unfold opt.rewrite.identity_subst opt.rewrite.identity_subst_loop
  change loop _ (alloc.vec.Vec.new ssa.ValId, 0#usize) = ok subst0
  rw [loop_cont _ _ (subst0, 1#usize) (by
    unfold opt.rewrite.identity_subst_loop.body
    simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
      lift, usize_cast_u32_zero, bind_ok]
    have hpush : alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) 0#u32 = ok subst0 :=
      vec_push_singleton _
    rw [hpush, bind_ok, usize_zero_add_one, bind_ok])]
  rw [loop_done _ _ subst0 (by
    simp only [opt.rewrite.identity_subst_loop.body,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]

private theorem witnessMerged_apply_subst :
    opt.rewrite.apply_subst witnessMergedFn (alloc.vec.Vec.deref subst0) =
      ok (witnessMergedFn, alloc.vec.Vec.deref subst0) := by
  have hresInner : opt.rewrite.resolve_subst_loop0_loop0 (alloc.vec.Vec.deref subst0)
      1#usize 0#u32 0#usize = ok 0#u32 := by
    unfold opt.rewrite.resolve_subst_loop0_loop0
    have hs0 : Slice.index_usize (alloc.vec.Vec.deref subst0) 0#usize = ok 0#u32 := rfl
    have hne : core.cmp.PartialEq.ne.trait_default ssa.ValId.Insts.CoreCmpPartialEqValId
        0#u32 0#u32 = ok false := by
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      simp [ssa.ValId.Insts.CoreCmpPartialEqValId.eq]
    rw [loop_done _ _ 0#u32 (by
      unfold opt.rewrite.resolve_subst_loop0_loop0.body
      simp only [lift, u32_cast_usize_zero, bind_ok, UScalar.lt_equiv, UScalar.ofNatCore_val_eq,
        Nat.zero_lt_one, ↓reduceIte, hs0, hne, Bool.false_eq_true])]
  have hres : opt.rewrite.resolve_subst (alloc.vec.Vec.deref subst0) =
      ok (alloc.vec.Vec.deref subst0) := by
    unfold opt.rewrite.resolve_subst opt.rewrite.resolve_subst_loop0
    have hslen : Slice.len (alloc.vec.Vec.deref subst0) = 1#usize := rfl
    rw [hslen]
    dsimp only
    have hs0 : Slice.index_usize (alloc.vec.Vec.deref subst0) 0#usize = ok 0#u32 := rfl
    have hupd : Slice.update (alloc.vec.Vec.deref subst0) 0#usize 0#u32 =
        ok (alloc.vec.Vec.deref subst0) := by
      have hspec := Slice.update_spec (alloc.vec.Vec.deref subst0) 0#usize 0#u32 (by decide)
      cases hu : Slice.update (alloc.vec.Vec.deref subst0) 0#usize 0#u32 with
      | ret s' =>
        rw [hu] at hspec
        have hv := (Aeneas.Std.WP.spec_ok s').mp hspec
        apply congrArg ok
        apply Slice.ext
        rw [hv]; rfl
      | vis e f => rw [hu] at hspec; exact ((Aeneas.Std.WP.spec_vis e f).mp hspec).elim
      | div => rw [hu] at hspec; exact (Aeneas.Std.WP.spec_div.mp hspec).elim
    rw [loop_cont _ _ (alloc.vec.Vec.deref subst0, 1#usize) (by
      unfold opt.rewrite.resolve_subst_loop0.body
      simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte]
      rw [hs0, bind_ok, hresInner, bind_ok, hupd, bind_ok, usize_zero_add_one, bind_ok])]
    rw [loop_done _ _ (alloc.vec.Vec.deref subst0) (by
      simp only [opt.rewrite.resolve_subst_loop0.body,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have hr0 : opt.ir.r 0#u32 (alloc.vec.Vec.deref subst0) = ok 0#u32 := by
    unfold opt.ir.r
    have hslen : Slice.len (alloc.vec.Vec.deref subst0) = 1#usize := rfl
    have hs0 : Slice.index_usize (alloc.vec.Vec.deref subst0) 0#usize = ok 0#u32 := rfl
    simp only [lift, u32_cast_usize_zero, bind_ok, hslen, UScalar.lt_equiv,
      UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte, hs0]
  have hrall0 : opt.ir.r_all (alloc.vec.Vec.deref subst0) (alloc.vec.Vec.deref subst0) =
      ok (alloc.vec.Vec.deref subst0) := by
    unfold opt.ir.r_all opt.ir.r_all_loop
    have hslen : Slice.len (alloc.vec.Vec.deref subst0) = 1#usize := rfl
    have hmut := slice_index_mut_zero (alloc.vec.Vec.deref subst0) 0#u32 rfl
    have hset : (alloc.vec.Vec.deref subst0).set 0#usize 0#u32 = alloc.vec.Vec.deref subst0 := by
      apply Slice.ext
      rw [Slice.set_val_eq]
      rfl
    rw [loop_cont _ _ (alloc.vec.Vec.deref subst0, 1#usize) (by
      unfold opt.ir.r_all_loop.body
      simp only [hslen, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte]
      rw [hmut, bind_ok_pair, hr0, bind_ok, usize_zero_add_one, bind_ok]
      exact congrArg (fun s => ok (cont (s, 1#usize))) hset)]
    rw [loop_done _ _ (alloc.vec.Vec.deref subst0) (by
      simp only [opt.ir.r_all_loop.body, hslen,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have hinner0 : opt.rewrite.apply_subst_loop0_loop0 witnessMergedFn.blocks
      (alloc.vec.Vec.deref subst0) 0#usize 0#usize = ok witnessMergedFn.blocks := by
    unfold opt.rewrite.apply_subst_loop0_loop0
    have hb0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        witnessMergedFn.blocks 0#usize = ok witnessMergedBlock0 := rfl
    have hilen : alloc.vec.Vec.len witnessMergedBlock0.instrs = 1#usize := rfl
    have hmutB := vec_index_mut_at witnessMergedFn.blocks 0#usize witnessMergedBlock0 (by decide) rfl
    have hmutI := vec_index_mut_at witnessMergedBlock0.instrs 0#usize (.ConstSmall 0#u32 42#i64)
      (by decide) rfl
    have hsetB : witnessMergedFn.blocks.set 0#usize
        { witnessMergedBlock0 with
          instrs := witnessMergedBlock0.instrs.set 0#usize (.ConstSmall 0#u32 42#i64) } =
        witnessMergedFn.blocks := by
      apply alloc.vec.Vec.ext
      simp only [alloc.vec.Vec.set_val_eq, witnessMergedFn, witnessMergedBlock0]
      rfl
    rw [loop_cont _ _ (witnessMergedFn.blocks, 1#usize) (by
      unfold opt.rewrite.apply_subst_loop0_loop0.body
      dsimp only
      rw [hb0, bind_ok]
      simp only [hilen, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte]
      rw [hmutB, bind_ok_pair, hmutI, bind_ok_pair]
      have hisub : opt.ir.instr_subst_uses (.ConstSmall 0#u32 42#i64) (alloc.vec.Vec.deref subst0) =
          ok (.ConstSmall 0#u32 42#i64) := rfl
      rw [hisub, bind_ok, usize_zero_add_one, bind_ok]
      exact congrArg (fun v => ok (cont (v, 1#usize))) hsetB)]
    rw [loop_done _ _ witnessMergedFn.blocks (by
      unfold opt.rewrite.apply_subst_loop0_loop0.body
      dsimp only
      rw [hb0, bind_ok]
      simp only [hilen, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have hinner1 : opt.rewrite.apply_subst_loop0_loop0 witnessMergedFn.blocks
      (alloc.vec.Vec.deref subst0) 1#usize 0#usize = ok witnessMergedFn.blocks := by
    unfold opt.rewrite.apply_subst_loop0_loop0
    have hb1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        witnessMergedFn.blocks 1#usize = ok witnessMergedBlock1 := rfl
    have hilen : alloc.vec.Vec.len witnessMergedBlock1.instrs = 0#usize := rfl
    rw [loop_done _ _ witnessMergedFn.blocks (by
      unfold opt.rewrite.apply_subst_loop0_loop0.body
      dsimp only
      rw [hb1, bind_ok]
      simp only [hilen, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have htsub0 : opt.ir.term_subst_uses witnessMergedBlock0.term (alloc.vec.Vec.deref subst0) =
      ok witnessMergedBlock0.term := by
    unfold opt.ir.term_subst_uses
    dsimp only [witnessMergedBlock0]
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
    have hr' : opt.ir.r_all subst0.slice (alloc.vec.Vec.deref subst0) = ok subst0.slice := hrall0
    change (do
      let s1 ← opt.ir.r_all subst0.slice (alloc.vec.Vec.deref subst0)
      ok (ssa.SsaTerm.Return ({ slice := s1 } : alloc.vec.Vec ssa.ValId))) = ok (ssa.SsaTerm.Return subst0)
    rw [hr', bind_ok]
  have houter : opt.rewrite.apply_subst_loop0 witnessMergedFn (alloc.vec.Vec.deref subst0) 0#usize =
      ok (witnessMergedFn.id, witnessMergedFn.mod_atom, witnessMergedFn.fun_atom,
        witnessMergedFn.arity, witnessMergedFn.conv, witnessMergedFn.param_types,
        witnessMergedFn.ret_types, witnessMergedFn.blocks, witnessMergedFn.val_types) := by
    unfold opt.rewrite.apply_subst_loop0
    have hblen : alloc.vec.Vec.len witnessMergedFn.blocks = 2#usize := rfl
    have hmut0 := vec_index_mut_at witnessMergedFn.blocks 0#usize witnessMergedBlock0 (by decide) rfl
    have hmut1 := vec_index_mut_at witnessMergedFn.blocks 1#usize witnessMergedBlock1 (by decide) rfl
    have hset0 : witnessMergedFn.blocks.set 0#usize witnessMergedBlock0 = witnessMergedFn.blocks := by
      apply alloc.vec.Vec.ext; simp only [alloc.vec.Vec.set_val_eq, witnessMergedFn]; rfl
    have hset1 : witnessMergedFn.blocks.set 1#usize witnessMergedBlock1 = witnessMergedFn.blocks := by
      apply alloc.vec.Vec.ext; simp only [alloc.vec.Vec.set_val_eq, witnessMergedFn]; rfl
    rw [loop_cont _ _ (witnessMergedFn, 1#usize) (by
      unfold opt.rewrite.apply_subst_loop0.body
      simp only [hblen, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, show (0 : Nat) < 2 by omega, ↓reduceIte]
      rw [hinner0, bind_ok, hmut0, bind_ok_pair, htsub0, bind_ok, usize_zero_add_one, bind_ok]
      exact congrArg (fun v => ok (cont ({ witnessMergedFn with blocks := v }, 1#usize))) hset0)]
    rw [loop_cont _ _ (witnessMergedFn, 2#usize) (by
      unfold opt.rewrite.apply_subst_loop0.body
      simp only [hblen, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, show (1 : Nat) < 2 by omega, ↓reduceIte]
      rw [hinner1, bind_ok, hmut1, bind_ok_pair]
      have htsub1 : opt.ir.term_subst_uses witnessMergedBlock1.term (alloc.vec.Vec.deref subst0) =
          ok witnessMergedBlock1.term := rfl
      rw [htsub1, bind_ok, usize_one_add_one, bind_ok]
      exact congrArg (fun v => ok (cont ({ witnessMergedFn with blocks := v }, 2#usize))) hset1)]
    rw [loop_done _ _ _ (by
      simp only [opt.rewrite.apply_subst_loop0.body, hblen,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte]; rfl)]
  unfold opt.rewrite.apply_subst
  rw [hres, bind_ok, houter, bind_ok]
  rfl

/-- Purely symbolic (0 `cbv`) evaluation of the real Aeneas-extracted
`BeamcCore.Opt.opt.rewrite.merge_blocks` on `witnessJumpFn`, proving
`merged = 1#u32` and `output = witnessMergedFn`. -/
theorem witnessJump_merge_blocks_run :
    opt.rewrite.merge_blocks witnessJumpFn = ok (1#u32, witnessMergedFn) := by
  let b1Empty : ssa.SsaBlock := { witnessJumpBlock1 with instrs := alloc.vec.Vec.new _ }
  let b1Unreach : ssa.SsaBlock := { b1Empty with term := .Unreachable }
  let blocksAfterEmpty : alloc.vec.Vec ssa.SsaBlock :=
    alloc.vec.Vec.from [witnessJumpBlock0, b1Empty] (by scalar_tac)
  let blocksAfterMove : alloc.vec.Vec ssa.SsaBlock :=
    alloc.vec.Vec.from [{ witnessJumpBlock0 with instrs := witnessJumpBlock1.instrs }, b1Empty] (by scalar_tac)
  let blocksAfterTerm : alloc.vec.Vec ssa.SsaBlock :=
    alloc.vec.Vec.from [{ witnessJumpBlock0 with instrs := witnessJumpBlock1.instrs }, b1Unreach] (by scalar_tac)
  have hloop000 : opt.rewrite.merge_blocks_loop0_loop0_loop0 subst0
      (alloc.vec.Vec.new ssa.ValId) (alloc.vec.Vec.new ssa.ValId) 0#usize = ok subst0 := by
    unfold opt.rewrite.merge_blocks_loop0_loop0_loop0
    have hplen : alloc.vec.Vec.len (alloc.vec.Vec.new ssa.ValId) = 0#usize := rfl
    rw [loop_done _ _ subst0 (by
      simp only [opt.rewrite.merge_blocks_loop0_loop0_loop0.body, hplen,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have hloop001 : opt.rewrite.merge_blocks_loop0_loop0_loop1 blocksAfterEmpty 0#usize
      witnessJumpBlock1.instrs 0#usize = ok blocksAfterMove := by
    unfold opt.rewrite.merge_blocks_loop0_loop0_loop1
    have hmlen : alloc.vec.Vec.len witnessJumpBlock1.instrs = 1#usize := rfl
    have hmut0 := vec_index_mut_at blocksAfterEmpty 0#usize witnessJumpBlock0 (by decide) rfl
    have hm0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        witnessJumpBlock1.instrs 0#usize = ok (.ConstSmall 0#u32 42#i64) := rfl
    have hcl : ssa.SsaInstr.Insts.CoreCloneClone.clone (.ConstSmall 0#u32 42#i64) =
        ok (.ConstSmall 0#u32 42#i64) := MergeBlocks.clone_instr _
    have hpush : alloc.vec.Vec.push witnessJumpBlock0.instrs (.ConstSmall 0#u32 42#i64) =
        ok witnessJumpBlock1.instrs := vec_push_singleton _
    have hset : blocksAfterEmpty.set 0#usize { witnessJumpBlock0 with instrs := witnessJumpBlock1.instrs } =
        blocksAfterMove := by
      apply alloc.vec.Vec.ext
      simp only [alloc.vec.Vec.set_val_eq, blocksAfterEmpty, blocksAfterMove]
      rfl
    rw [loop_cont _ _ (blocksAfterMove, 1#usize) (by
      unfold opt.rewrite.merge_blocks_loop0_loop0_loop1.body
      simp only [hmlen, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte]
      rw [hmut0, bind_ok_pair, hm0, bind_ok, hcl, bind_ok, hpush, bind_ok,
        usize_zero_add_one, bind_ok]
      exact congrArg (fun v => ok (cont (v, 1#usize))) hset)]
    rw [loop_done _ _ blocksAfterMove (by
      simp only [opt.rewrite.merge_blocks_loop0_loop0_loop1.body, hmlen,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  have hrow0 : opt.rewrite.merge_blocks_loop0_loop0 witnessJumpFn.blocks 2#usize preds01
      0#u32 subst0 0#usize true 0#usize = ok (witnessMergedFn.blocks, 1#u32, subst0) := by
    unfold opt.rewrite.merge_blocks_loop0_loop0
    have hb0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        witnessJumpFn.blocks 0#usize = ok witnessJumpBlock0 := rfl
    have hb1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        witnessJumpFn.blocks 1#usize = ok witnessJumpBlock1 := rfl
    have hp1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
        preds01 1#usize = ok 1#u32 := rfl
    have hclJump : ssa.SsaTerm.Insts.CoreCloneClone.clone witnessJumpBlock0.term =
        ok witnessJumpBlock0.term := MergeBlocks.clone_term _
    have hclPs : alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone witnessJumpBlock1.params =
        ok (alloc.vec.Vec.new ssa.ValId) := MergeBlocks.clone_vals _
    have hmutB1 := vec_index_mut_at witnessJumpFn.blocks 1#usize witnessJumpBlock1 (by decide) rfl
    have hsetEmpty : witnessJumpFn.blocks.set 1#usize b1Empty = blocksAfterEmpty := by
      apply alloc.vec.Vec.ext
      simp only [alloc.vec.Vec.set_val_eq, witnessJumpFn, blocksAfterEmpty, b1Empty]
      rfl
    have hmutB1' := vec_index_mut_at blocksAfterMove 1#usize b1Empty (by decide) rfl
    have hsetTerm : blocksAfterMove.set 1#usize b1Unreach = blocksAfterTerm := by
      apply alloc.vec.Vec.ext
      simp only [alloc.vec.Vec.set_val_eq, blocksAfterMove, blocksAfterTerm, b1Unreach]
      rfl
    have hmutB1'' := vec_index_mut_at blocksAfterTerm 1#usize b1Unreach (by decide) rfl
    have hsetParams : blocksAfterTerm.set 1#usize
        { b1Unreach with params := alloc.vec.Vec.new ssa.ValId } = blocksAfterTerm := by
      apply alloc.vec.Vec.ext
      simp only [alloc.vec.Vec.set_val_eq, blocksAfterTerm, b1Unreach, b1Empty, witnessJumpBlock1]
      rfl
    have hmutB0 := vec_index_mut_at blocksAfterTerm 0#usize
      { witnessJumpBlock0 with instrs := witnessJumpBlock1.instrs } (by decide) rfl
    have hsetFinal : blocksAfterTerm.set 0#usize
        { witnessJumpBlock0 with instrs := witnessJumpBlock1.instrs, term := witnessJumpBlock1.term } =
        witnessMergedFn.blocks := by
      apply alloc.vec.Vec.ext
      simp only [alloc.vec.Vec.set_val_eq, blocksAfterTerm, witnessMergedFn, witnessMergedBlock0,
        witnessMergedBlock1, witnessJumpBlock0, witnessJumpBlock1, b1Unreach, b1Empty]
      rfl
    rw [loop_cont _ _ (witnessMergedFn.blocks, 1#u32, subst0, true, 1#usize) (by
      unfold opt.rewrite.merge_blocks_loop0_loop0.body
      simp only [↓reduceIte, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, show (0 : Nat) < 2 by omega]
      rw [usize_zero_add_one, bind_ok, hb0, bind_ok, hclJump, bind_ok]
      dsimp only [witnessJumpBlock0]
      simp only [lift, u32_cast_usize_one, bind_ok, bne_iff_ne, ne_eq,
        show (1#usize : Usize) ≠ 0#usize by decide]
      rw [hp1, bind_ok]
      simp only [not_false_eq_true, ↓reduceIte]
      rw [hb1, bind_ok, hclPs, bind_ok, hloop000, bind_ok, hmutB1, bind_ok_pair]
      simp only [core.mem.replace]
      change Std.bind (opt.rewrite.merge_blocks_loop0_loop0_loop1
        (witnessJumpFn.blocks.set 1#usize b1Empty) 0#usize witnessJumpBlock1.instrs 0#usize) _ = _
      rw [hsetEmpty, hloop001, bind_ok, hmutB1', bind_ok_pair]
      change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        (blocksAfterMove.set 1#usize b1Unreach) 1#usize) _ = _
      rw [hsetTerm, hmutB1'', bind_ok_pair]
      simp only [hsetParams]
      rw [hmutB0, bind_ok_pair, u32_zero_add_one, bind_ok]
      exact congrArg (fun v => ok (cont (v, 1#u32, subst0, true, 1#usize))) hsetFinal)]
    have hmb0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        witnessMergedFn.blocks 0#usize = ok witnessMergedBlock0 := rfl
    have hclRet : ssa.SsaTerm.Insts.CoreCloneClone.clone witnessMergedBlock0.term =
        ok witnessMergedBlock0.term := MergeBlocks.clone_term _
    rw [loop_cont _ _ (witnessMergedFn.blocks, 1#u32, subst0, false, 2#usize) (by
      unfold opt.rewrite.merge_blocks_loop0_loop0.body
      simp only [↓reduceIte, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, show (1 : Nat) < 2 by omega]
      rw [usize_one_add_one, bind_ok, hmb0, bind_ok, hclRet, bind_ok]
      rfl)]
    rw [loop_done _ _ (witnessMergedFn.blocks, 1#u32, subst0) (by
      simp only [opt.rewrite.merge_blocks_loop0_loop0.body, Bool.false_eq_true, ↓reduceIte])]
  have hrow1 : opt.rewrite.merge_blocks_loop0_loop0 witnessMergedFn.blocks 2#usize preds01
      1#u32 subst0 1#usize true 0#usize = ok (witnessMergedFn.blocks, 1#u32, subst0) := by
    unfold opt.rewrite.merge_blocks_loop0_loop0
    have hmb1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        witnessMergedFn.blocks 1#usize = ok witnessMergedBlock1 := rfl
    have hclUnr : ssa.SsaTerm.Insts.CoreCloneClone.clone witnessMergedBlock1.term =
        ok witnessMergedBlock1.term := MergeBlocks.clone_term _
    rw [loop_cont _ _ (witnessMergedFn.blocks, 1#u32, subst0, false, 1#usize) (by
      unfold opt.rewrite.merge_blocks_loop0_loop0.body
      simp only [↓reduceIte, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, show (0 : Nat) < 2 by omega]
      rw [usize_zero_add_one, bind_ok, hmb1, bind_ok, hclUnr, bind_ok]
      rfl)]
    rw [loop_done _ _ (witnessMergedFn.blocks, 1#u32, subst0) (by
      simp only [opt.rewrite.merge_blocks_loop0_loop0.body, Bool.false_eq_true, ↓reduceIte])]
  have houter : opt.rewrite.merge_blocks_loop0 witnessJumpFn.blocks 2#usize preds01
      0#u32 subst0 0#usize = ok (witnessMergedFn.blocks, 1#u32, subst0) := by
    unfold opt.rewrite.merge_blocks_loop0
    rw [loop_cont _ _ (witnessMergedFn.blocks, 1#u32, subst0, 1#usize) (by
      unfold opt.rewrite.merge_blocks_loop0.body
      simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq, show (0 : Nat) < 2 by omega, ↓reduceIte]
      rw [hrow0, bind_ok_triple, usize_zero_add_one, bind_ok])]
    rw [loop_cont _ _ (witnessMergedFn.blocks, 1#u32, subst0, 2#usize) (by
      unfold opt.rewrite.merge_blocks_loop0.body
      simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq, show (1 : Nat) < 2 by omega, ↓reduceIte]
      rw [hrow1, bind_ok_triple, usize_one_add_one, bind_ok])]
    rw [loop_done _ _ (witnessMergedFn.blocks, 1#u32, subst0) (by
      simp only [opt.rewrite.merge_blocks_loop0.body,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.lt_irrefl, ↓reduceIte])]
  unfold opt.rewrite.merge_blocks
  have hblen : alloc.vec.Vec.len witnessJumpFn.blocks = 2#usize := rfl
  have hvlen : alloc.vec.Vec.len witnessJumpFn.val_types = 1#usize := rfl
  rw [hblen, witnessJump_pred_counts, bind_ok, hvlen]
  dsimp only
  rw [witnessJump_identity_subst, bind_ok, houter, bind_ok_triple]
  simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq, Nat.zero_lt_one, ↓reduceIte,
    lift, alloc.vec.Vec.deref_mut, bind_ok]
  have happ : opt.rewrite.apply_subst witnessMergedFn subst0.slice =
      ok (witnessMergedFn, subst0.slice) := witnessMerged_apply_subst
  change (do
    let (f1, _) ← opt.rewrite.apply_subst witnessMergedFn subst0.slice
    ok (1#u32, f1)) = ok (1#u32, witnessMergedFn)
  rw [happ, bind_ok_pair]

/-! ## Section 3: Lowering (`source ≠ target`), Non-Trivial `MergeBlocks.Site`, & Closed Loop -/

private theorem witnessJump_lowered :
    ∃ source : Program,
      CoreToFullSsa.program (funIndex := none) witnessJumpProg witnessEmptyExports = some source ∧
      source.blocks 0 =
        #[.control (.condBr (.constant (.bool true)) { target := 1 } { target := 1 }),
          .prim ⟨.move, [.constant (.int 42)], [CoreToFullSsa.slot [] 0#u32], none⟩,
          .control (.retMany [CoreToFullSsa.operand [] 0#u32])] ∧
      witnessJumpCall.ValidFor source ∧
      witnessJumpCall.entry source = some ⟨0, 0⟩ := by
  have hSome : (CoreToFullSsa.program (funIndex := none) witnessJumpProg witnessEmptyExports).isSome = true := rfl
  let source := (CoreToFullSsa.program (funIndex := none) witnessJumpProg witnessEmptyExports).get hSome
  refine ⟨source, (Option.some_get hSome).symm, rfl, (fun _ h => by cases h), rfl⟩

private theorem witnessMerged_lowered :
    ∃ target : Program,
      CoreToFullSsa.program (funIndex := none) witnessMergedProg witnessEmptyExports = some target ∧
      (target.blocks 0)[0]? =
        some (.prim ⟨.move, [.constant (.int 42)], [CoreToFullSsa.slot [] 0#u32], none⟩) ∧
      (target.blocks 0)[1]? =
        some (.control (.retMany [CoreToFullSsa.operand [] 0#u32])) ∧
      witnessJumpCall.ValidFor target ∧
      witnessJumpCall.entry target = some ⟨0, 0⟩ := by
  have hSome : (CoreToFullSsa.program (funIndex := none) witnessMergedProg witnessEmptyExports).isSome = true := rfl
  let target := (CoreToFullSsa.program (funIndex := none) witnessMergedProg witnessEmptyExports).get hSome
  refine ⟨target, (Option.some_get hSome).symm, rfl, rfl, (fun _ h => by cases h), rfl⟩

private theorem u32_add_one_val {x y : U32} (h : (x + 1#u32 : Result U32) = ok y) :
    x.val + 1 = y.val := by
  have heq := UScalar.add_equiv x 1#u32
  rw [h] at heq
  simpa using heq.2.1.symm

private theorem history_count_mono_plan {preds : alloc.vec.Vec U32}
    {p0 p1 : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId}
    (h : MergeBlocks.History preds p0 p1) : p0.2.1.val ≤ p1.2.1.val := by
  induction h with
  | refl => exact Nat.le_refl _
  | join _ _ _ _ inc ih =>
    have hval := u32_add_one_val inc
    dsimp only at ih ⊢
    omega

private theorem history_single_join {preds : alloc.vec.Vec U32}
    {b0 b1 : alloc.vec.Vec ssa.SsaBlock} {t0 t1 : alloc.vec.Vec ssa.ValId}
    {p0 p1 : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId}
    (h : MergeBlocks.History preds p0 p1)
    (hp0 : p0 = (b0, 0#u32, t0)) (hp1 : p1 = (b1, 1#u32, t1)) :
    ∃ (a : Usize) (edit : MergeBlocks.Join b0 b1 a t0 t1),
      edit.b ≠ 0#usize ∧ preds.val[edit.b.val]? = some 1#u32 ∧
      (0#u32 + 1#u32 : Result U32) = ok 1#u32 := by
  cases h with
  | refl =>
    rw [hp0] at hp1
    cases hp1
  | @join before after count count' oldTable newTable a past edit nonEntry oneInc inc =>
    cases hp1
    have hcount0 : count = 0#u32 := by
      have hv := u32_add_one_val inc
      exact UScalar.eq_of_val_eq (by scalar_tac)
    subst hcount0
    cases past with
    | refl =>
      cases hp0
      exact ⟨a, edit, nonEntry, oneInc, inc⟩
    | join past' _ _ _ inc' =>
      have hle := history_count_mono_plan past'
      rw [hp0] at hle
      have hv := u32_add_one_val inc'
      dsimp only at hle
      scalar_tac

/-- Non-trivial relocation connecting `witnessJumpProg` (`source`) and
`witnessMergedProg` (`target`):
- `(0, 0)` (entry, before eliminated jump),
- `(1, 0)` (after eliminated jump, aligned on `ConstSmall 42`),
- `(2, 1)` (aligned on `Return [0]`). -/
private def mergeJumpLayout : Relocation where
  points sp tp :=
    sp.modAtom = 0 ∧ tp.modAtom = 0 ∧
      ((sp.pc = 0 ∧ tp.pc = 0) ∨ (sp.pc = 1 ∧ tp.pc = 0) ∨ (sp.pc = 2 ∧ tp.pc = 1))
  slots _ _ r := some r
  injective := fun _ _ _ _ _ h1 h2 => by cases h1; cases h2; rfl

/-- **First real `source ≠ target` non-reflexive closed-loop `FullTraceRefines` witness**:
1. Runs real `opt.rewrite.merge_blocks witnessJumpFn = ok (1#u32, witnessMergedFn)`
   purely symbolically (0 `cbv`);
2. Lowers BOTH `witnessJumpProg` and `witnessMergedProg` through real
   `CoreToFullSsa.program` and proves **`source ≠ target`** (making
   `FullTraceRefines.refl` impossible);
3. Drives **`extracted_merge_blocks_fullTraceRefines`** with non-trivial
   `mergeJumpLayout` and BOTH `MergeBlocks.Site.merged` (eliminated jump edge)
   and `MergeBlocks.Site.unchanged` (`.primitive` + `.returns`, **0 `.missing`**);
4. Executes real exported call `witnessJumpCall` (`m:f/0` → `⟨0, 0⟩`) on
   `target` to `[Event.evReturn (.int 42)]` and transfers that observable trace
   back to `source` via `hft.finite`. -/
theorem witnessJump_merge_blocks_nonreflexive_closed_loop
    {World : Type} (runtime : Runtime World) (process : Process World) :
    ∃ (source target : Program),
      opt.rewrite.merge_blocks witnessJumpFn = ok (1#u32, witnessMergedFn) ∧
      CoreToFullSsa.program (funIndex := none) witnessJumpProg witnessEmptyExports = some source ∧
      CoreToFullSsa.program (funIndex := none) witnessMergedProg witnessEmptyExports = some target ∧
      source ≠ target ∧
      witnessJumpCall.ValidFor target ∧
      witnessJumpCall.entry target = some ⟨0, 0⟩ ∧
      FullTraceRefines runtime source target
        (State.initial ⟨0, 0⟩ process witnessJumpCall.args)
        (State.initial ⟨0, 0⟩ process witnessJumpCall.args) ∧
      executionTraces runtime target
        (State.initial ⟨0, 0⟩ process witnessJumpCall.args)
        [Event.evReturn (.int 42)] ∧
      observableTraces
        (executionTraces runtime source (State.initial ⟨0, 0⟩ process witnessJumpCall.args))
        [Event.evReturn (.int 42)] := by
  have hrun := witnessJump_merge_blocks_run
  obtain ⟨source, hlowS, hblkS, _, _⟩ := witnessJump_lowered
  obtain ⟨target, hlowT, hblkT0, hblkT1, hvalidT, hentryT⟩ := witnessMerged_lowered
  have hne : source ≠ target := by
    intro h
    have hb := congrArg (fun p => (p.blocks 0)[0]?) h
    rw [hblkS, hblkT0] at hb
    simp at hb
  let s0 : State World := State.initial ⟨0, 0⟩ process []
  let r0 : Nat := CoreToFullSsa.slot [] 0#u32
  let t1 : State World := s0.advance.withRegs (s0.frame.regs.write r0 (.int 42))
  have htStep0 : FullSsa.step runtime target s0 = .next [] t1 := by
    unfold FullSsa.step
    change (match (target.blocks 0)[0]? with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target s0 block) = _
    rw [hblkT0]
    simp [FullSsa.exec, FullSsa.execPrim, Operand.read, Prim.eval, bindResults, s0, t1, r0]
  have htStep1 : FullSsa.step runtime target t1 =
      .done [Event.evReturn (.int 42)] (.returned (.int 42)) := by
    unfold FullSsa.step
    change (match (target.blocks 0)[1]? with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t1 block) = _
    rw [hblkT1]
    simp [FullSsa.exec, FullSsa.execTerm, CoreToFullSsa.operand, Operand.read,
      RegFile.write, returnValues, t1, s0, r0, State.advance, State.atPc,
      State.withRegs, State.initial]
  have hexecT : executionTraces runtime target s0 [Event.evReturn (.int 42)] :=
    ⟨2, by simp [TracedStep.run, htStep0, htStep1]⟩
  have hStart : StateAgreement mergeJumpLayout s0 s0 :=
    ⟨⟨⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩, fun _ _ h => by cases h; rfl, rfl, rfl, rfl, rfl⟩,
      List.Forall₂.nil, rfl⟩
  have hTargetReach : ∀ s t,
      PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s0 s0 s t →
      (t = s0 ∨ t = t1) := by
    intro s t hreach
    obtain ⟨_, targetEvents, _, targetSteps, _⟩ := hreach
    have haux : ∀ u v evs, Steps (FullSsa.step runtime target) u evs v → u = s0 → (v = s0 ∨ v = t1) := by
      intro u v evs hsteps hu
      cases hsteps with
      | refl => exact .inl hu
      | @next _ _ b _ _ hstep hrest =>
        subst hu
        rw [htStep0] at hstep
        cases hstep
        cases hrest with
        | refl => exact .inr rfl
        | @next _ _ _ _ _ hstep1 _ =>
          rw [htStep1] at hstep1
          cases hstep1
    exact haux s0 t targetEvents targetSteps rfl
  have hft : FullTraceRefines runtime source target s0 s0 := by
    refine extracted_merge_blocks_fullTraceRefines runtime hrun source target mergeJumpLayout
      s0 s0 hStart ?_
    intro outputRows s t reached rel
    have htCases := hTargetReach s t reached
    rcases htCases with rfl | rfl
    · -- Case 1: t = s0 (pc = 0). By `rel`, s.pc is 0 or 1; if 0 we emit `.merged`, then `.unchanged (.primitive)`.
      have hModS : s.frame.point.modAtom = 0 := rel.frame.location.1
      have hPcS : s.frame.point.pc = 0 ∨ s.frame.point.pc = 1 := by
        rcases rel.frame.location.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hbad⟩
        · exact .inl h0
        · exact .inr h1
        · change (0 : Nat) = 1 at hbad; omega
      have hPrimSite : ∀ (s' : State World),
          s'.frame.point = ⟨0, 1⟩ →
          StateAgreement mergeJumpLayout s' s0 →
          MergeBlocks.Site runtime source target mergeJumpLayout outputRows s' s0 := by
        intro s' hpt' rel'
        have hcodeS : CoreToFullSsa.codeAt source s' =
            some (.prim ⟨.move, [.constant (.int 42)], [r0], none⟩) := by
          unfold CoreToFullSsa.codeAt State.currentModule
          rw [hpt']; dsimp only; rw [hblkS]; rfl
        have hcodeT : CoreToFullSsa.codeAt target s0 =
            some (.prim ⟨.move, [.constant (.int 42)], [r0], none⟩) := by
          unfold CoreToFullSsa.codeAt
          exact hblkT0
        refine .unchanged (.primitive hcodeS hcodeT
          (.cons (.constant (.int 42)) .nil) rfl rfl rfl rfl rel'.process ?_ ?_
          (.cons rfl .nil) rfl)
        · refine ⟨by rw [State.advance, State.atPc, hpt'], rfl, .inr (.inr ⟨?_, rfl⟩)⟩
          simp [State.advance, State.atPc, hpt']
        · intro l r hlr; cases hlr; exact rel'.frame.regs l l rfl
      rcases hPcS with hpc0 | hpc1
      · -- s.pc = 0: construct real `MergeBlocks.RemovedEdge` from `outputRows.history`!
        have hpt0 : s.frame.point = ⟨0, 0⟩ := by
          cases hp : s.frame.point; simp only [hp] at hModS hpc0; subst hModS hpc0; rfl
        obtain ⟨a, edit, nonEntry, oneInc, inc⟩ :=
          history_single_join outputRows.history rfl rfl
        have ha0 : a = 0#usize := by
          have hbp := edit.beforePred
          have hj := edit.jump
          rcases Nat.lt_or_ge a.val 2 with hlt | hge
          · rcases Nat.eq_zero_or_pos a.val with ha0Val | haPos
            · exact UScalar.eq_of_val_eq ha0Val
            · have ha1Val : a.val = 1 := by omega
              simp [witnessJumpFn, ha1Val] at hbp
              rw [← hbp] at hj
              cases hj
          · have : witnessJumpFn.blocks.val[a.val]? = none :=
              List.getElem?_eq_none (by simpa [witnessJumpFn] using hge)
            rw [this] at hbp; cases hbp
        subst ha0
        have hpredEq : edit.predecessor = witnessJumpBlock0 := by
          have h := edit.beforePred
          change some witnessJumpBlock0 = some edit.predecessor at h
          exact (Option.some.inj h).symm
        have hb1 : edit.b = 1#usize := by
          have hj := edit.jump
          rw [hpredEq] at hj
          simp only [witnessJumpBlock0, ssa.SsaTerm.Jump.injEq] at hj
          have hv := edit.indexVal
          rw [← hj.1] at hv
          exact UScalar.eq_of_val_eq hv.symm
        have hsuccEq : edit.successor = witnessJumpBlock1 := by
          have h := edit.beforeSucc
          rw [hb1] at h
          change some witnessJumpBlock1 = some edit.successor at h
          exact (Option.some.inj h).symm
        have hargsEq : edit.args = alloc.vec.Vec.new ssa.ValId := by
          have hj := edit.jump
          rw [hpredEq] at hj
          simp only [witnessJumpBlock0, ssa.SsaTerm.Jump.injEq] at hj
          exact hj.2.symm
        let edge : MergeBlocks.RemovedEdge outputRows source s :=
          { before := witnessJumpFn.blocks
            after := outputRows.rows
            oldTable := outputRows.initial
            newTable := outputRows.table
            oldCount := 0#u32
            newCount := 1#u32
            a := 0#usize
            edit := edit
            prefixPlan := MergeBlocks.History.refl _
            suffixPlan := MergeBlocks.History.refl _
            nonEntry := nonEntry
            oneIncoming := oneInc
            increment := inc
            f := witnessJumpFn
            rows := rfl
            base := 0
            entry := []
            localEntry := fun _ => none
            point := by rw [hpt0, hpredEq]; rfl
            arity := by rw [hsuccEq, hargsEq]; rfl
            code := by
              unfold CoreToFullSsa.codeAt State.currentModule
              rw [hpt0, hpredEq]; dsimp only; rw [hblkS]; rfl
            values := []
            read := by rw [hsuccEq, hargsEq]; rfl }
        have hnotle : ¬ (edge.edit.b.val ≤ edge.a.val) := by
          simp only [edge, hb1]; decide
        have htransEq : (edge.transfer runtime).2 = s.atPc 1 := by
          simp only [MergeBlocks.RemovedEdge.transfer, hnotle, ↓reduceIte]
          have hwr : s.withRegs (InstDceFull.writeArguments s.frame.regs edge.values) = s := by
            cases s with
            | mk frame stack proc =>
              cases frame; rfl
          rw [hwr]
          have hpc1 : CoreToFullSsa.blockPc edge.f edge.base edge.edit.b.val = 1 := by
            simp only [edge, hb1]; rfl
          rw [hpc1]
        have htransPt : (edge.transfer runtime).2.frame.point = ⟨0, 1⟩ := by
          rw [htransEq]; simp [State.atPc, hpt0]
        have htransRel : StateAgreement mergeJumpLayout (edge.transfer runtime).2 s0 := by
          rw [htransEq]
          refine ⟨⟨⟨by simp [State.atPc, hpt0], rfl, .inr (.inl ⟨by simp [State.atPc], rfl⟩)⟩,
            fun l r hlr => by cases hlr; exact rel.frame.regs l l rfl,
            rel.frame.sourceHandlers, rel.frame.targetHandlers,
            rel.frame.sourceCaught, rel.frame.targetCaught⟩,
            rel.stack, rel.process⟩
        exact .merged edge (hPrimSite _ htransPt htransRel) htransRel
      · have hpt1 : s.frame.point = ⟨0, 1⟩ := by
          cases hp : s.frame.point; simp only [hp] at hModS hpc1; subst hModS hpc1; rfl
        exact hPrimSite s hpt1 rel
    · -- Case 2: t = t1 (pc = 1). By `rel`, s.pc = 2, both execute `.returns`.
      have hModS : s.frame.point.modAtom = 0 := rel.frame.location.1
      have hPcS : s.frame.point.pc = 2 := by
        rcases rel.frame.location.2.2 with ⟨_, hbad⟩ | ⟨_, hbad⟩ | ⟨h2, _⟩
        · change (1 : Nat) = 0 at hbad; omega
        · change (1 : Nat) = 0 at hbad; omega
        · exact h2
      have hpt2 : s.frame.point = ⟨0, 2⟩ := by
        cases hp : s.frame.point; simp only [hp] at hModS hPcS; subst hModS hPcS; rfl
      have hcodeS : CoreToFullSsa.codeAt source s =
          some (.control (.retMany [CoreToFullSsa.operand [] 0#u32])) := by
        unfold CoreToFullSsa.codeAt State.currentModule; rw [hpt2]; dsimp only; rw [hblkS]; rfl
      have hcodeT : CoreToFullSsa.codeAt target t1 =
          some (.control (.retMany [CoreToFullSsa.operand [] 0#u32])) := by
        unfold CoreToFullSsa.codeAt
        exact hblkT1
      exact .unchanged (.returns hcodeS hcodeT (.cons (.register rfl) .nil))
  exact ⟨source, target, hrun, hlowS, hlowT, hne, hvalidT, hentryT, hft, hexecT,
    hft.finite [Event.evReturn (.int 42)] ⟨[Event.evReturn (.int 42)], hexecT, rfl⟩⟩

end BeamcProofs.Opt.FullPassSound.NonReflexiveMergeBlocksWitness
