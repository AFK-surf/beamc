/-
  End-to-end non-vacuous kernel witness (`0 native_decide`, `0 cbv`, `0 sorry`) for
  `ProductionOptStage.ofUnboxFloatsConcrete`:

  Constructs a concrete 2-block float-phi CoreSSA program `floatPhiProg`:
  - `blk0`: `params = []`, `instrs = [.ConstFloatBits 0#u32 4607182418800017408#u64]`,
            `term = .Jump 1#u32 [0#u32]`
  - `blk1`: `params = [1#u32]`, `instrs = []`, `term = .Return [1#u32]`
  - `val_types = [.Term, .Term]`

  Proves purely in the Lean kernel (zero `cbv`, zero `native_decide`, zero `sorry`) that:
  1. `opt.unbox.unbox_floats floatPhiProg 0#usize initFacts = ok (1#u32, floatPhiTargetProg, nextFacts)`
     (a nontrivial rewrite with `count = 1#u32`: `blk0` emits `.ConstFloatBits 2#u32 ...` and
      jumps with `[2#u32]`; `blk1` receives raw `.F64` parameter `3#u32` and boxes it into `1#u32`);
  2. `CoreToFullSsa.program floatPhiProg noExternal = some floatPhiSource` and
     `CoreToFullSsa.program floatPhiTargetProg noExternal = some floatPhiTarget`;
  3. `UnboxFloatsProgramWf floatPhiProg 0#usize noExternal`;
  4. `ProductionOptStage.ofUnboxFloatsConcrete` produces a full `ProductionOptStage contract
     floatPhiSource floatPhiTarget` (finite `Refines` + `InfiniteTraceRefinesAt` +
     `PreemptionCertificate` + `StageBoundary`) with ZERO manual callbacks.

  Also constructs a second concrete witness `floatBoxReuseProg` that genuinely triggers
  `FKind.Box raw` (`ShadowSource.reuse`) on a pre-existing `.Prim [1#u32] .FloatBox [0#u32] none`
  instruction (reusing `0#u32` as the shadow of `1#u32` without allocating a fresh shadow for `1#u32`),
  and instantiates `ProductionOptStage.ofUnboxFloatsConcrete` on it purely in the Lean kernel.
-/
import BeamcProofs.Opt.Extracted.UnboxFloatsDriver
import BeamcProofs.Opt.Extracted.UnboxFloatsVerifyBridge
import BeamcProofs.Opt.Extracted.KernelEvalHelpers

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa BeamcProofs.Spec.FullMachine
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcProofs.Opt.Extracted.KernelEval

/-! ### 1. Concrete 2-block float-phi source and target programs -/

def oneFloatBits : U64 := 4607182418800017408#u64

def floatPhiBlk0 : ssa.SsaBlock := {
  id := 0#u32
  params := alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)
  instrs := alloc.vec.Vec.from [.ConstFloatBits 0#u32 oneFloatBits] (by scalar_tac)
  term := .Jump 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac))
}

def floatPhiBlk1 : ssa.SsaBlock := {
  id := 1#u32
  params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
  instrs := alloc.vec.Vec.from ([] : List ssa.SsaInstr) (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac))
}

def floatPhiFn : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 1#u32
  fun_atom := 2#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.from ([] : List ssa.ValType) (by scalar_tac)
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [floatPhiBlk0, floatPhiBlk1] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac)
}

def floatPhiProg : ssa.SsaProgram := {
  atom_table := alloc.vec.Vec.from ["", "m", "f"] (by scalar_tac)
  functions := alloc.vec.Vec.from [floatPhiFn] (by scalar_tac)
  exports := alloc.vec.Vec.from [(1#u32, 2#u32, 0#u32, 0#u32)] (by scalar_tac)
  literals := alloc.vec.Vec.from ([] : List ssa.LitNode) (by scalar_tac)
  on_load := alloc.vec.Vec.from ([] : List ssa.FuncId) (by scalar_tac)
  records := alloc.vec.Vec.from ([] : List ssa.SsaRecordDef) (by scalar_tac)
}

def floatPhiTargetBlk0 : ssa.SsaBlock := {
  id := 0#u32
  params := alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)
  instrs := alloc.vec.Vec.from [.ConstFloatBits 0#u32 oneFloatBits, .ConstFloatBits 2#u32 oneFloatBits] (by scalar_tac)
  term := .Jump 1#u32 (alloc.vec.Vec.from [2#u32] (by scalar_tac))
}

def floatPhiTargetBlk1 : ssa.SsaBlock := {
  id := 1#u32
  params := alloc.vec.Vec.from [3#u32] (by scalar_tac)
  instrs := alloc.vec.Vec.from [
    .Prim (alloc.vec.Vec.from [1#u32] (by scalar_tac)) .FloatBox
      (alloc.vec.Vec.from [3#u32] (by scalar_tac)) none
  ] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac))
}

def floatPhiTargetFn : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 1#u32
  fun_atom := 2#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.from ([] : List ssa.ValType) (by scalar_tac)
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [floatPhiTargetBlk0, floatPhiTargetBlk1] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.Term, .Term, .F64, .F64] (by scalar_tac)
}

def floatPhiTargetProg : ssa.SsaProgram :=
  { floatPhiProg with functions := alloc.vec.Vec.from [floatPhiTargetFn] (by scalar_tac) }

def initFacts : opt.facts.Facts := {
  vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any] (by scalar_tac)] (by scalar_tac)
  rets := alloc.vec.Vec.from ([] : List (alloc.vec.Vec witness.ValFact)) (by scalar_tac)
  exec := alloc.vec.Vec.from ([] : List opt.util.BitSet) (by scalar_tac)
  accepted := { words := alloc.vec.Vec.from ([] : List U64) (by scalar_tac) }
}

def nextFacts : opt.facts.Facts := {
  initFacts with
  vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any, .Float, .Float] (by scalar_tac)] (by scalar_tac)
}

def noExternal : Exports := fun _ _ _ => .undefined

/-! ### 2. Unbox-specific pure-Lean kernel evaluation lemmas (shared `k_*` helpers in `KernelEvalHelpers`) -/

private theorem k_defsite_eq_undef :
    opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq .Undef .Undef = ok true := by
  unfold opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq opt.cfg.DefSite.read_discriminant
  simp

private theorem k_fkind_ne_lit_no :
    core.cmp.PartialEq.ne.trait_default opt.unbox.FKind.Insts.CoreCmpPartialEqFKind
      (.Lit oneFloatBits) .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq opt.unbox.FKind.read_discriminant
  simp [show ¬ (2#isize = 0#isize) by scalar_tac]

private theorem k_fkind_ne_box_no (r : ssa.ValId) :
    core.cmp.PartialEq.ne.trait_default opt.unbox.FKind.Insts.CoreCmpPartialEqFKind
      (.Box r) .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq opt.unbox.FKind.read_discriminant
  simp [show ¬ (1#isize = 0#isize) by scalar_tac]

private theorem k_fkind_ne_param_no :
    core.cmp.PartialEq.ne.trait_default opt.unbox.FKind.Insts.CoreCmpPartialEqFKind
      .Param .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq opt.unbox.FKind.read_discriminant
  simp [show ¬ (3#isize = 0#isize) by scalar_tac]

private theorem k_fkind_eq_lit_param :
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq (.Lit oneFloatBits) .Param = ok false := by
  unfold opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq opt.unbox.FKind.read_discriminant
  simp [show ¬ (2#isize = 3#isize) by scalar_tac]

private theorem k_fkind_eq_box_param (r : ssa.ValId) :
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq (.Box r) .Param = ok false := by
  unfold opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq opt.unbox.FKind.read_discriminant
  simp [show ¬ (1#isize = 3#isize) by scalar_tac]

private theorem k_fkind_eq_param_param :
    opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq .Param .Param = ok true := by
  unfold opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq opt.unbox.FKind.read_discriminant
  simp

private theorem k_slice_get0 {α : Type} (a : α) (l : List α) (h : (a :: l).length ≤ Usize.max) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.deref (alloc.vec.Vec.from (a :: l) h)) 0#usize = ok (some a) := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    BeamcProofs.Ssa.deref_val]

/-! ### 3. Pure-Lean kernel evaluation of `opt.unbox.unbox_floats floatPhiProg 0#usize initFacts` -/

private def expectedDefs : alloc.vec.Vec opt.cfg.DefSite :=
  alloc.vec.Vec.from [.Instr 0#u32 0#u32, .Param 1#u32 0#u32] (by scalar_tac)

private theorem k_def_sites :
    opt.cfg.def_sites floatPhiFn = ok expectedDefs := by
  unfold opt.cfg.def_sites
  simp only [floatPhiFn, k_vec_len2]
  rw [k_vec_resize2 opt.cfg.DefSite.Insts.CoreCloneClone .Undef rfl, bind_ok]
  unfold opt.cfg.def_sites_loop0
  -- b = 0
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, floatPhiBlk0]
  -- params loop (0 params)
  unfold opt.cfg.def_sites_loop0_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0_loop0.body, k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  -- instrs loop (1 instr: ConstFloatBits 0)
  unfold opt.cfg.def_sites_loop0_loop1
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0_loop1.body, k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, opt.ir.instr_defs, k_vec_new, k_vec_resize_zero ssa.ValId.Insts.CoreCloneClone _ _ rfl, k_vec_push0]
  unfold opt.cfg.def_sites_loop0_loop1_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0_loop1_loop0.body, k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, opt.cfg.set_def, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_len2,
    show ¬ (0#usize ≥ 2#usize) by decide, k_vec_idx_mut0, k_defsite_eq_undef, k_cast_usize_u32 0#usize 0#u32 rfl,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases, lift]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    bind_ok]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, floatPhiBlk1]
  -- params loop (1 param: 1#u32)
  rw [loop.eq_1]
  simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len2,
    show ¬ (1#usize ≥ 2#usize) by decide, k_vec_idx_mut1, k_defsite_eq_undef, k_cast_usize_u32 1#usize 1#u32 rfl,
    k_cast_usize_u32 0#usize 0#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  -- instrs loop (0 instrs)
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  -- done (b = 2)
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private def expectedInEdges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32)) :=
  alloc.vec.Vec.from [
    alloc.vec.Vec.from ([] : List (U32 × U32)) (by scalar_tac),
    alloc.vec.Vec.from [(0#u32, opt.ir.ARM_JUMP)] (by scalar_tac)
  ] (by scalar_tac)

private theorem k_in_edges :
    opt.rewrite.in_edges floatPhiFn = ok expectedInEdges := by
  unfold opt.rewrite.in_edges
  simp only [floatPhiFn, k_vec_len2, k_vec_with_capacity]
  -- loop0: 2 empty vecs
  unfold opt.rewrite.in_edges_loop0
  rw [loop.eq_1]
  simp only [opt.rewrite.in_edges_loop0.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_new, k_vec_push0, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_push1, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop1: b = 0, b = 1
  unfold opt.rewrite.in_edges_loop1
  rw [loop.eq_1]
  simp only [opt.rewrite.in_edges_loop1.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, floatPhiBlk0, opt.ir.term_arms, k_vec_new,
    k_vec_resize_zero (BuiltinClone (U32 × ssa.BlockId)) _ _ rfl, k_vec_push0]
  unfold opt.rewrite.in_edges_loop1_loop0
  rw [loop.eq_1]
  simp only [opt.rewrite.in_edges_loop1_loop0.body, k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, lift, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len2, show (1#usize < 2#usize) by decide,
    k_vec_idx_mut1, k_cast_usize_u32 0#usize 0#u32 rfl, k_vec_push0,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    bind_ok]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, floatPhiBlk1]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  -- done
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  simp only [expectedInEdges, opt.ir.ARM_JUMP]

private def expectedKinds : Kinds :=
  alloc.vec.Vec.from [.Lit oneFloatBits, .Param] (by scalar_tac)

def expectedSuccs : alloc.vec.Vec (alloc.vec.Vec U32) :=
  alloc.vec.Vec.from [
    alloc.vec.Vec.from [1#u32] (by scalar_tac),
    alloc.vec.Vec.from ([] : List U32) (by scalar_tac)
  ] (by scalar_tac)

private theorem k_all_succs : opt.cfg.all_succs floatPhiFn = ok expectedSuccs := by
  unfold opt.cfg.all_succs opt.cfg.Dedup.new
  simp only [floatPhiFn, k_vec_len2, k_vec_with_capacity]
  rw [k_vec_resize2 core.clone.CloneU32 opt.cfg.NONE rfl, bind_ok]
  simp only [bind_ok]
  unfold opt.cfg.all_succs_loop
  -- b = 0
  rw [loop.eq_1]
  simp only [opt.cfg.all_succs_loop.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    opt.cfg.block_succs_dedup, opt.cfg.Dedup.next_list, k_add_u32 0#u32 1#u32 1#u32 rfl, bind_ok,
    show ¬ (1#u32 = opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    opt.cfg.push_block_succs, lift, k_vec_len2, k_cast_usize_u32 2#usize 2#u32 rfl,
    k_vec_idx0, floatPhiBlk0, k_vec_new, k_vec_push0]
  unfold opt.cfg.push_block_succs_loop
  rw [loop.eq_1]
  simp only [opt.cfg.push_block_succs_loop.body, k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, opt.ir.instr_side_exit, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases, opt.cfg.push_term_succs, opt.cfg.Dedup.push, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    show (1#u32 < 2#u32) by decide, k_vec_idx1,
    show (opt.cfg.NONE != 1#u32) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx_mut1, k_vec_push0]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_add_u32 1#u32 1#u32 2#u32 rfl, bind_ok,
    show ¬ (2#u32 = opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx1, floatPhiBlk1, k_vec_new]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases, k_vec_push1, k_add_usize 1#usize 1#usize 2#usize rfl]
  -- done
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private theorem k_stack_new {T : Type} (inst : core.marker.Copy T) :
    opt.util.Stack.new inst = ok { items := alloc.vec.Vec.from ([] : List T) h_len0, len := 0#usize } := by
  unfold opt.util.Stack.new; simp [k_vec_new]

private theorem k_stack_push0 {T : Type} (inst : core.marker.Copy T) (x : T) :
    opt.util.Stack.push inst { items := alloc.vec.Vec.from ([] : List T) h_len0, len := 0#usize } x =
      ok { items := alloc.vec.Vec.from [x] (h_len1 x), len := 1#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_vec_push0, bind_ok,
    k_add_usize 0#usize 1#usize 1#usize rfl]

private theorem k_stack_push1 {T : Type} (inst : core.marker.Copy T) (a x : T) :
    opt.util.Stack.push inst { items := alloc.vec.Vec.from [a] (h_len1 a), len := 1#usize } x =
      ok { items := alloc.vec.Vec.from [a, x] (h_len2 a x), len := 2#usize } := by
  unfold opt.util.Stack.push
  simp only [k_vec_len1, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, k_vec_push1, bind_ok,
    k_add_usize 1#usize 1#usize 2#usize rfl]

private theorem k_post_order :
    opt.cfg.post_order expectedSuccs.deref = ok (alloc.vec.Vec.from [1#u32, 0#u32] (h_len2 _ _)) := by
  obtain ⟨v0, hv0, hv0Mem⟩ := BeamcCore.Opt.InterfProofs.new_spec 2#usize
  obtain ⟨v1, hv1, hv1Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec v0 0#usize
  obtain ⟨v2, hv2, hv2Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec v1 1#usize
  have hv0_0 : BeamcCore.Opt.InterfProofs.bmem v0 0 = false := hv0Mem 0
  have hv1_1 : BeamcCore.Opt.InterfProofs.bmem v1 1 = false := by rw [hv1Mem]; simp [hv0Mem 1]
  unfold opt.cfg.post_order expectedSuccs
  simp only [k_vec_deref, k_slice_len2, k_vec_with_capacity, hv0, bind_ok, show (2#usize > 0#usize) by decide, ↓reduceIte,
    k_stack_new]
  -- BitSet.insert v0 0 = ok (true, v1)
  have hins0 : opt.util.BitSet.insert v0 0#usize = ok (true, v1) := by
    simpa [hv0_0] using hv1
  rw [hins0, bind_ok]
  simp only [k_prod_cases, k_stack_push0, bind_ok]
  unfold opt.cfg.post_order_loop
  -- iter 1: top = (0, 0), succ 0 = 1 -> push (1, 0), update top to (0, 1)
  rw [loop.eq_1]
  simp only [opt.cfg.post_order_loop.body, opt.util.Stack.is_empty, show ¬ (1#usize = 0#usize) by decide,
    decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, opt.util.Stack.top_mut,
    k_sub_usize 1#usize 1#usize 0#usize (by decide) rfl,
    k_vec_idx_mut0, k_prod_cases, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_slice_idx0, k_vec_len1,
    show (0#usize < 1#usize) by decide, k_add_u32 0#u32 1#u32 1#u32 rfl, k_vec_idx0,
    k_cast_u32_usize 1#u32 1#usize rfl]
  have hins1 : opt.util.BitSet.insert v1 1#usize = ok (true, v2) := by
    simpa [hv1_1] using hv2
  rw [hins1, bind_ok]
  simp only [k_prod_cases, ↓reduceIte, k_stack_push1, bind_ok]
  -- iter 2: top = (1, 0), succs[1] = [] -> push 1 to post, pop
  rw [loop.eq_1]
  simp only [show ¬ (2#usize = 0#usize) by decide,
    decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, 
    k_sub_usize 2#usize 1#usize 1#usize (by decide) rfl,
    k_vec_idx_mut1, k_prod_cases, k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl,
    k_slice_idx1, k_vec_len0, show ¬ (0#usize < 0#usize) by decide, k_vec_push0, opt.util.Stack.take, k_vec_idx1]
  -- iter 3: top = (0, 1), len succs[0] = 1 -> push 0 to post, pop
  rw [loop.eq_1]
  simp only [show ¬ (1#usize = 0#usize) by decide,
    decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, 
    k_sub_usize 1#usize 1#usize 0#usize (by decide) rfl,
    k_vec_idx_mut0, k_prod_cases, k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl,
    k_slice_idx0, k_vec_len1, show ¬ (1#usize < 1#usize) by decide, k_vec_push1, k_vec_idx0]
  -- iter 4: empty -> done [1, 0]
  rw [loop.eq_1]
  simp only [
    decide_true, ↓reduceIte, bind_ok]

def expectedCfg : opt.cfg.Cfg := {
  succs := expectedSuccs
  preds := alloc.vec.Vec.from [
    alloc.vec.Vec.from ([] : List U32) h_len0,
    alloc.vec.Vec.from [0#u32] (h_len1 _)
  ] (h_len2 _ _)
  rpo := alloc.vec.Vec.from [0#u32, 1#u32] (h_len2 _ _)
  rpo_index := alloc.vec.Vec.from [0#u32, 1#u32] (h_len2 _ _)
  idom := alloc.vec.Vec.from [0#u32, 0#u32] (h_len2 _ _)
  dom_pre := alloc.vec.Vec.from [0#u32, 1#u32] (h_len2 _ _)
  dom_last := alloc.vec.Vec.from [1#u32, 1#u32] (h_len2 _ _)
}

theorem k_build_graph_expected : opt.cfg.build_graph expectedSuccs = ok expectedCfg := by
  unfold opt.cfg.build_graph expectedSuccs
  simp only [k_vec_len2]
  rw [k_vec_resize2 core.clone.CloneU32 0#u32 rfl, bind_ok]
  -- loop0: indeg = [0, 1]
  unfold opt.cfg.build_graph_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop0.body, show (0#usize < 2#usize) by decide, ↓reduceIte]
  unfold opt.cfg.build_graph_loop0_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop0_loop0.body, k_vec_idx0, bind_ok, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_add_u32 0#u32 1#u32 1#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [bind_ok, 
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]
  simp only [k_vec_idx1, bind_ok, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_with_capacity]
  -- loop1: preds = [[], []]
  unfold opt.cfg.build_graph_loop1
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop1.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, lift, k_vec_with_capacity, k_vec_push0,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_vec_push1,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop2: preds = [[], [0]]
  unfold opt.cfg.build_graph_loop2
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop2.body, show (0#usize < 2#usize) by decide, ↓reduceIte]
  unfold opt.cfg.build_graph_loop2_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop2_loop0.body, k_vec_idx0, bind_ok, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_cast_usize_u32 0#usize 0#u32 rfl, k_vec_push0,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [bind_ok, 
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte]
  rw [loop.eq_1]
  simp only [k_vec_idx1, bind_ok, k_vec_len0,
    show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- post_order + reverse_in_place
  have hpo : opt.cfg.post_order (alloc.vec.Vec.from [
      alloc.vec.Vec.from [1#u32] (h_len1 _),
      alloc.vec.Vec.from ([] : List U32) h_len0] (h_len2 _ _)).deref =
      ok (alloc.vec.Vec.from [1#u32, 0#u32] (h_len2 _ _)) := k_post_order
  rw [hpo, bind_ok]
  -- reverse_in_place [1, 0] -> [0, 1]
  have hrev : opt.cfg.reverse_in_place (Slice.from [1#u32, 0#u32] (h_len2 _ _)) =
      ok (Slice.from [0#u32, 1#u32] (h_len2 _ _)) := by
    unfold opt.cfg.reverse_in_place
    have hlen : Slice.len (Slice.from [1#u32, 0#u32] (h_len2 _ _)) = 2#usize := by
      apply UScalar.eq_of_val_eq; rfl
    simp only [hlen]
    unfold opt.cfg.reverse_in_place_loop
    rw [loop.eq_1]
    simp only [opt.cfg.reverse_in_place_loop.body, k_div_usize 2#usize 2#usize 1#usize (by decide) rfl,
      bind_ok, show (0#usize < 1#usize) by decide, ↓reduceIte,
      k_sub_usize 2#usize 1#usize 1#usize (by decide) rfl,
      k_sub_usize 1#usize 0#usize 1#usize (by decide) rfl]
    have hsw : core.slice.Slice.swap (Slice.from [1#u32, 0#u32] (h_len2 _ _)) 0#usize 1#usize =
        ok (Slice.from [0#u32, 1#u32] (h_len2 _ _)) := by
      unfold core.slice.Slice.swap
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, Slice.update]
    rw [hsw, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl]
    simp only [bind_ok]
    rw [loop.eq_1]
    simp only [
      bind_ok, show ¬ (1#usize < 1#usize) by decide, ↓reduceIte]
  simp only [k_vec_deref_mut, bind_ok, k_prod_cases, hrev, k_slice_val_from]
  -- rpo_index resize
  rw [k_vec_resize2 core.clone.CloneU32 opt.cfg.NONE rfl, bind_ok]
  -- loop3: rpo_index = [0, 1]
  unfold opt.cfg.build_graph_loop3
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop3.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut0, k_prod_cases,
    k_cast_usize_u32 0#usize 0#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx_mut1, k_prod_cases,
    k_cast_usize_u32 1#usize 1#u32 rfl, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- idom already resized & initialized above
  -- loop4: idom = [0, 0]
  unfold opt.cfg.build_graph_loop4
  -- pass 1 (changed = true)
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop4.body, ↓reduceIte]
  unfold opt.cfg.build_graph_loop4_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop4_loop0.body, k_vec_len2, show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, lift, k_cast_u32_usize 1#u32 1#usize rfl]
  unfold opt.cfg.build_graph_loop4_loop0_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop4_loop0_loop0.body, k_vec_idx1, bind_ok, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    show (0#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [bind_ok, 
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    show (0#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx_mut1, k_prod_cases, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  -- pass 2 (changed = true, converges to changed = false)
  rw [loop.eq_1]
  simp only [↓reduceIte]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl]
  rw [loop.eq_1]
  simp only [bind_ok, k_vec_len1,
    show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, k_cast_u32_usize 0#u32 0#usize rfl,
    show (0#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [bind_ok, 
    show ¬ (1#usize < 1#usize) by decide, ↓reduceIte,
    show (0#u32 != 0#u32) = false by decide, Bool.false_eq_true,
    k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  -- pass 3 (changed = false -> done)
  rw [loop.eq_1]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok,
    k_add_usize 2#usize 1#usize 3#usize rfl]
  -- kid_start resize (3)
  rw [k_vec_resize3 core.clone.CloneU32 0#u32 rfl, bind_ok]
  -- loop5: kid_start = [0, 1, 0]
  unfold opt.cfg.build_graph_loop5
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop5.body, k_vec_len2, show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    show (0#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_cast_u32_usize 0#u32 0#usize rfl, k_add_usize 0#usize 1#usize 1#usize rfl,
    k_vec_idx_mut1, k_prod_cases, k_add_u32 0#u32 1#u32 1#u32 rfl, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop6: kid_start = [0, 1, 1]
  unfold opt.cfg.build_graph_loop6
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop6.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl, k_vec_idx_mut1, k_prod_cases,
    k_add_u32 1#u32 0#u32 1#u32 rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl, k_vec_idx_mut2, k_prod_cases,
    k_add_u32 0#u32 1#u32 1#u32 rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop7: indeg2 = [0, 1]
  unfold opt.cfg.build_graph_loop7
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop7.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_vec_idx_mut0, k_prod_cases, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_vec_idx_mut1, k_prod_cases, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    k_vec_idx2, k_cast_u32_usize 1#u32 1#usize rfl]
  -- kids resize (1)
  rw [k_vec_resize1 core.clone.CloneU32 0#u32 rfl, bind_ok]
  -- loop8: kids = [1]
  unfold opt.cfg.build_graph_loop8
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop8.body, k_vec_len2, show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    show (0#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0, k_vec_idx_mut0, k_prod_cases,
    k_add_u32 0#u32 1#u32 1#u32 rfl, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- dom_pre already resized above; n > 0
  simp only [k_stack_new, bind_ok, 
    k_stack_push0]
  -- loop9: DFS Euler tour of dom tree (0 -> 1)
  unfold opt.cfg.build_graph_loop9
  -- iter 1: (0, 0), lo=0, hi=1 -> push (1, 0), dom_pre[1]=1, counter=2
  rw [loop.eq_1]
  simp only [opt.cfg.build_graph_loop9.body, opt.util.Stack.is_empty, show ¬ (1#usize = 0#usize) by decide,
    decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, opt.util.Stack.top_mut,
    k_sub_usize 1#usize 1#usize 0#usize (by decide) rfl,
    k_vec_idx_mut0, k_prod_cases, lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_vec_idx1, k_add_u32 0#u32 0#u32 0#u32 rfl,
    show (0#u32 < 1#u32) by decide, k_add_u32 0#u32 1#u32 1#u32 rfl,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx_mut1, k_add_u32 1#u32 1#u32 2#u32 rfl, k_stack_push1]
  -- iter 2: (1, 0), lo=1, hi=1 -> dom_last[1]=1, pop
  rw [loop.eq_1]
  simp only [show ¬ (2#usize = 0#usize) by decide,
    decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, 
    k_sub_usize 2#usize 1#usize 1#usize (by decide) rfl,
    k_vec_idx_mut1, k_prod_cases, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_idx1,
    k_add_usize 1#usize 1#usize 2#usize rfl, k_vec_idx2, k_add_u32 1#u32 0#u32 1#u32 rfl,
    show ¬ (1#u32 < 1#u32) by decide, k_sub_u32 2#u32 1#u32 1#u32 (by decide) rfl,
    opt.util.Stack.take]
  -- iter 3: (0, 1), lo=0, hi=1 -> dom_last[0]=1, pop
  rw [loop.eq_1]
  simp only [show ¬ (1#usize = 0#usize) by decide,
    decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, 
    k_sub_usize 1#usize 1#usize 0#usize (by decide) rfl,
    k_vec_idx_mut0, k_prod_cases, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx0,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_vec_idx1, k_add_u32 0#u32 1#u32 1#u32 rfl,
    show ¬ (1#u32 < 1#u32) by decide, k_sub_u32 2#u32 1#u32 1#u32 (by decide) rfl]
  -- iter 4: empty -> done
  rw [loop.eq_1]
  simp only [
    decide_true, ↓reduceIte, bind_ok, k_prod_cases]
  rfl

private theorem k_cfg_build_eq : opt.cfg.build floatPhiFn = ok expectedCfg := by
  unfold opt.cfg.build; rw [k_all_succs, bind_ok]; exact k_build_graph_expected

private theorem k_cfg_build : ∃ cfg, opt.cfg.build floatPhiFn = ok cfg :=
  ⟨expectedCfg, k_cfg_build_eq⟩

private theorem k_float_kinds_exists :
    ∃ cf, opt.unbox.float_kinds floatPhiFn floatPhiProg.literals.deref = ok (expectedKinds, cf) ∧
      opt.util.BitSet.contains cf 0#usize = ok true ∧
      opt.util.BitSet.contains cf 1#usize = ok true := by
  obtain ⟨blank, hblank, _⟩ := BeamcCore.Opt.InterfProofs.new_spec 2#usize
  obtain ⟨cf1, hcf1, hcf1Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec blank 0#usize
  obtain ⟨cf2, hcf2, hcf2Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec cf1 1#usize
  have hc0 : opt.util.BitSet.contains cf2 0#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h1 : BeamcCore.Opt.InterfProofs.bmem cf1 0 = true := by rw [hcf1Mem]; simp
    have h2 : BeamcCore.Opt.InterfProofs.bmem cf2 0 = true := by rw [hcf2Mem]; simp [h1]
    simpa using congrArg Result.ok h2
  have hc1 : opt.util.BitSet.contains cf2 1#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h2 : BeamcCore.Opt.InterfProofs.bmem cf2 1 = true := by rw [hcf2Mem]; simp
    simpa using congrArg Result.ok h2
  refine ⟨cf2, ?_, hc0, hc1⟩
  unfold opt.unbox.float_kinds
  rw [k_def_sites, bind_ok, k_in_edges, bind_ok, k_cfg_build_eq, bind_ok]
  simp only [floatPhiFn, k_vec_len2]
  rw [k_vec_resize2 opt.unbox.FKind.Insts.CoreCloneClone .No rfl, bind_ok]
  -- loop0: classify 0 (.Lit oneFloatBits) and 1 (.Param)
  unfold opt.unbox.float_kinds_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop0.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, ssa.ValType.Insts.CoreCmpPartialEqValType.eq, decide_true, expectedDefs,
    k_cast_u32_usize 0#u32 0#usize rfl, floatPhiBlk0, lift,
    k_vec_idx_mut0, k_prod_cases, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [↓reduceIte,
    k_vec_idx1, bind_ok, decide_true, expectedInEdges,
    opt.cfg.Cfg.reachable, expectedCfg, k_vec_len2, show (1#usize < 2#usize) by decide,
    show (1#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    show (1#u32 != 0#u32) by decide, 
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_is_empty_cons, Bool.false_eq_true,
    k_vec_idx_mut1, k_prod_cases, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- BitSet.new + loop1
  rw [hblank, bind_ok]
  unfold opt.unbox.float_kinds_loop1
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop1.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_fkind_ne_lit_no, hcf1, k_prod_cases, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_fkind_ne_param_no, hcf2, k_prod_cases, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2: 1 fixpoint pass, nothing removed!
  unfold opt.unbox.float_kinds_loop2
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop2.body, ↓reduceIte]
  unfold opt.unbox.float_kinds_loop2_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop2_loop0.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, k_vec_idx0, k_fkind_eq_lit_param, Bool.false_eq_true, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_fkind_eq_param_param, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_prod_cases]
  unfold opt.unbox.float_kinds_loop2_loop0_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop2_loop0_loop0.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, opt.rewrite.edge_arg, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    opt.ir.arm_args, hc0, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide,
    ↓reduceIte, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  rfl

private theorem k_push_val_2 :
    opt.facts.Facts.push_val initFacts 0#usize .Float =
      ok { initFacts with vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any, .Float] (h_len3 _ _ _)] (h_len1 _) } := by
  unfold opt.facts.Facts.push_val initFacts
  simp only [k_vec_idx_mut0, bind_ok, k_prod_cases, k_vec_push2]

private theorem k_push_val_3 :
    opt.facts.Facts.push_val
      { initFacts with vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any, .Float] (h_len3 _ _ _)] (h_len1 _) }
      0#usize .Float = ok nextFacts := by
  unfold opt.facts.Facts.push_val nextFacts initFacts
  simp only [k_vec_idx_mut0, bind_ok, k_prod_cases, k_vec_push3]

theorem floatPhi_unbox_run :
    opt.unbox.unbox_floats floatPhiProg 0#usize initFacts =
      ok (1#u32, floatPhiTargetProg, nextFacts) := by
  obtain ⟨cf, hfk, hc0, hc1⟩ := k_float_kinds_exists
  unfold opt.unbox.unbox_floats
  simp only [floatPhiProg, k_vec_idx0, bind_ok]
  rw [k_def_sites, bind_ok]
  have hfk' : opt.unbox.float_kinds floatPhiFn (alloc.vec.Vec.from ([] : List ssa.LitNode) h_len0).deref =
      ok (expectedKinds, cf) := hfk
  rw [hfk', bind_ok]
  simp only [k_prod_cases, floatPhiFn, k_vec_len2]
  -- loop0: finds val 1 is .Param -> true
  unfold opt.unbox.unbox_floats_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop0.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, expectedKinds, k_vec_idx0, k_fkind_eq_lit_param,
    Bool.false_eq_true, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_fkind_eq_param_param,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- shadow resize
  rw [k_vec_resize2 ssa.ValId.Insts.CoreCloneClone core.num.U32.MAX rfl, bind_ok]
  -- loop1: allocate shadows 2#u32 and 3#u32
  unfold opt.unbox.unbox_floats_loop1
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop1.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, k_vec_idx0, k_vec_idx_mut0, opt.rewrite.new_val, k_vec_len2,
    lift, k_cast_usize_u32 2#usize 2#u32 rfl, k_vec_push2, k_push_val_2, k_prod_cases,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_vec_idx_mut0, k_vec_len3,
    k_cast_usize_u32 3#usize 3#u32 rfl, k_vec_push3, k_push_val_3, k_prod_cases,
    k_vec_idx_mut1, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- index_mut function 0
  simp only [k_vec_idx_mut0, bind_ok, k_prod_cases, k_vec_len2]
  -- loop2: rewrite blk0 and blk1
  unfold opt.unbox.unbox_floats_loop2
  -- b = 0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop2.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut0, k_vec_idx0, bind_ok, k_prod_cases, floatPhiBlk0, core.mem.replace, k_vec_len1,
    k_add_usize 1#usize 2#usize 3#usize rfl, k_vec_with_capacity, k_vec_new,
    k_vec_clone ssa.ValId.Insts.CoreCloneClone _ (fun _ => rfl)]
  unfold opt.unbox.unbox_floats_loop2_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop2_loop0.body, k_vec_len0, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, bind_ok, k_prod_cases]
  unfold opt.unbox.unbox_floats_loop2_loop1
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop2_loop1.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, ssa.SsaInstr.Insts.CoreCloneClone.clone,
    ssa.ValId.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone, opt.ir.instr_defs,
    k_vec_new, k_vec_push0, k_vec_push1,
    lift, k_cast_u32_usize 0#u32 0#usize rfl, show (0#usize < 2#usize) by decide, hc0,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide,
    ↓reduceIte, bind_ok]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut1, k_vec_idx1, bind_ok, floatPhiBlk1, k_vec_len0, k_vec_len1,
    k_add_usize 0#usize 2#usize 2#usize rfl, k_vec_new, k_prod_cases,
    k_vec_clone ssa.ValId.Insts.CoreCloneClone _ (fun _ => rfl)]
  rw [loop.eq_1]
  simp only [show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 2#usize) by decide,
    hc1, k_vec_idx1, k_fkind_eq_param_param, opt.unbox.singleton, k_vec_with_capacity,
    k_vec_resize_one ssa.ValId.Insts.CoreCloneClone _ _ rfl, k_vec_push0, 
    k_add_u32 0#u32 1#u32 1#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide,
    ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  -- loop2 done
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok,
    k_prod_cases]
  -- loop3: blankMasks = [[], [false]]
  unfold opt.unbox.unbox_floats_loop3
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop3.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_vec_len0]
  rw [k_vec_resize0 core.clone.CloneBool false rfl, bind_ok]
  simp only [k_vec_push0, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_vec_len1]
  rw [k_vec_resize1 core.clone.CloneBool false rfl, bind_ok]
  simp only [k_vec_push1, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop4: masks = [[], [true]]
  unfold opt.unbox.unbox_floats_loop4
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop4.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, k_vec_idx0, k_fkind_eq_lit_param, Bool.false_eq_true,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_fkind_eq_param_param, expectedDefs, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut1, k_vec_idx_mut0,
    k_vec_len1, show (0#usize < 1#usize) by decide, k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop5: remap blk0's .Jump 1 [0] -> .Jump 1 [2]
  unfold opt.unbox.unbox_floats_loop5
  -- b = 0: .Jump 1 [0] -> .Jump 1 [2]
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop5.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut0, bind_ok, k_prod_cases, opt.unbox.remap_terminator, opt.ir.term_arms,
    k_vec_new, k_vec_push0]
  unfold opt.unbox.remap_terminator_loop
  rw [loop.eq_1]
  simp only [opt.unbox.remap_terminator_loop.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases, opt.ir.arm_args_mut, opt.ir.ARM_JUMP, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_deref, k_slice_idx1, opt.unbox.remap_args, 
    k_vec_with_capacity]
  unfold opt.unbox.remap_args_loop
  rw [loop.eq_1]
  simp only [opt.unbox.remap_args_loop.body, k_slice_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_slice_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_push0, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide,
    ↓reduceIte, bind_ok]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide,
    ↓reduceIte, bind_ok]
  -- b = 1: .Return [1] unchanged
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut1, bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  -- done
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

/-! ### 4. Concrete `CoreToFullSsa.program` lowerings & `UnboxFloatsProgramWf` -/

theorem floatPhi_source_isSome :
    (CoreToFullSsa.program (funIndex := none) floatPhiProg noExternal).isSome = true := by rfl

theorem floatPhi_source_lower_exists :
    ∃ source, CoreToFullSsa.program (funIndex := none) floatPhiProg noExternal = some source :=
  Option.isSome_iff_exists.mp floatPhi_source_isSome

def floatPhiSource : Program :=
  (CoreToFullSsa.program (funIndex := none) floatPhiProg noExternal).get floatPhi_source_isSome

theorem floatPhi_source_lower :
    CoreToFullSsa.program (funIndex := none) floatPhiProg noExternal = some floatPhiSource := by
  simp [floatPhiSource]

theorem floatPhi_target_isSome :
    (CoreToFullSsa.program (funIndex := none) floatPhiTargetProg noExternal).isSome = true := by rfl

theorem floatPhi_target_lower_exists :
    ∃ target, CoreToFullSsa.program (funIndex := none) floatPhiTargetProg noExternal = some target :=
  Option.isSome_iff_exists.mp floatPhi_target_isSome

def floatPhiTarget : Program :=
  (CoreToFullSsa.program (funIndex := none) floatPhiTargetProg noExternal).get floatPhi_target_isSome

theorem floatPhi_target_lower :
    CoreToFullSsa.program (funIndex := none) floatPhiTargetProg noExternal = some floatPhiTarget := by
  simp [floatPhiTarget]

theorem floatPhi_wf : UnboxFloatsProgramWf floatPhiProg 0#usize noExternal where
  idMatchesIndex := by
    intro i f hf
    cases i with
    | zero => simp [floatPhiProg] at hf; subst hf; rfl
    | succ i' => simp [floatPhiProg] at hf
  entryParamLenEq := by
    intro f eb hf heb
    simp [floatPhiProg] at hf; subst hf
    simp [floatPhiFn] at heb; subst heb
    rfl
  exportArityFi := by
    intro m n a id heid _ f hf
    simp [floatPhiProg] at hf; subst hf
    rw [CoreToFullSsa.programLink_exportId] at heid
    simp [floatPhiProg] at heid
    exact heid.2.2.1
  externalNoMod := by
    intro f _ n a pc h
    cases h
  blocksBound := by
    intro f hf; simp [floatPhiProg] at hf; subst hf; decide
  instrsBound := by
    intro f hf b hb
    simp [floatPhiProg] at hf; subst hf
    simp [floatPhiFn] at hb
    rcases hb with rfl | rfl <;> decide
  valTypesBound := by
    intro f hf; simp [floatPhiProg] at hf; subst hf; decide
  defsUnique := by
    intro f hf; simp [floatPhiProg] at hf; subst hf
    decide
  defsInBounds := by
    intro f hf v hv
    simp [floatPhiProg] at hf; subst hf
    simp [floatPhiFn, floatPhiBlk0, floatPhiBlk1, verifierBlockDefinitions, verifierDestinations] at hv
    rcases hv with rfl | rfl <;> decide
  usesInBounds := by
    intro f hf blk hblk
    simp [floatPhiProg] at hf; subst hf
    simp [floatPhiFn] at hblk
    rcases hblk with rfl | rfl
    · constructor
      · intro ins hins u hu
        simp [floatPhiBlk0, allInstrOperands] at hins hu
        subst hins; cases hu
      · intro u hu
        simp [floatPhiBlk0, allTermOperands] at hu
        subst hu; decide
    · constructor
      · intro ins hins; simp [floatPhiBlk1] at hins
      · intro u hu
        simp [floatPhiBlk1, allTermOperands] at hu
        subst hu; decide
  boxReuseDom := by
    intro f hf
    simp [floatPhiProg] at hf; subst hf
    refine ⟨BoxReuseDom.ofNoFloatBox ?_⟩
    intro blk hblk ins hins
    simp [floatPhiFn] at hblk
    rcases hblk with rfl | rfl
    · simp [floatPhiBlk0] at hins; subst hins; trivial
    · simp [floatPhiBlk1] at hins

/-! ### 5. End-to-end zero-callback `ProductionOptStage` instantiation -/

/-- Non-vacuous end-to-end `ProductionOptStage` instantiation of `opt.unbox.unbox_floats`
on `floatPhiProg` (`count = 1#u32`), using ZERO manual callbacks, ZERO `cbv`, ZERO `native_decide`. -/
theorem floatPhi_productionOptStage (contract : ProgramPassContract) :
    ProductionOptStage contract floatPhiSource floatPhiTarget :=
  ProductionOptStage.ofUnboxFloatsConcrete
    floatPhi_unbox_run floatPhi_source_lower floatPhi_target_lower floatPhi_wf

/-! ### 6. Second pure-Lean kernel witness: `FKind.Box raw` (`ShadowSource.reuse`) -/

def floatBoxReuseBlk0 : ssa.SsaBlock := {
  id := 0#u32
  params := alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)
  instrs := alloc.vec.Vec.from [
    .ConstFloatBits 0#u32 oneFloatBits,
    .Prim (alloc.vec.Vec.from [1#u32] (by scalar_tac)) .FloatBox
      (alloc.vec.Vec.from [0#u32] (by scalar_tac)) none
  ] (by scalar_tac)
  term := .Jump 1#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac))
}

def floatBoxReuseBlk1 : ssa.SsaBlock := {
  id := 1#u32
  params := alloc.vec.Vec.from [2#u32] (by scalar_tac)
  instrs := alloc.vec.Vec.from ([] : List ssa.SsaInstr) (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [2#u32] (by scalar_tac))
}

def floatBoxReuseFn : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 1#u32
  fun_atom := 2#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.from ([] : List ssa.ValType) (by scalar_tac)
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [floatBoxReuseBlk0, floatBoxReuseBlk1] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.F64, .Term, .Term] (by scalar_tac)
}

def floatBoxReuseProg : ssa.SsaProgram := {
  atom_table := alloc.vec.Vec.from ["", "m", "f"] (by scalar_tac)
  functions := alloc.vec.Vec.from [floatBoxReuseFn] (by scalar_tac)
  exports := alloc.vec.Vec.from [(1#u32, 2#u32, 0#u32, 0#u32)] (by scalar_tac)
  literals := alloc.vec.Vec.from ([] : List ssa.LitNode) (by scalar_tac)
  on_load := alloc.vec.Vec.from ([] : List ssa.FuncId) (by scalar_tac)
  records := alloc.vec.Vec.from ([] : List ssa.SsaRecordDef) (by scalar_tac)
}

/-- Target of `opt.unbox.unbox_floats` on `floatBoxReuseProg`:
- `1#u32` (`.Prim [1] .FloatBox [0] none`) is classified as `FKind.Box 0#u32` and REUSES
  existing `0#u32` via `ShadowSource.reuse` (no fresh shadow allocated for `1#u32`, no extra
  `.ConstFloatBits` emitted in `blk0`);
- `blk0`'s terminator remaps `.Jump 1 [1]` → `.Jump 1 [0]`;
- `blk1`'s phi param `2#u32` allocates a single fresh shadow `3#u32` and boxes it into `2#u32`. -/
def floatBoxReuseTargetBlk0 : ssa.SsaBlock := {
  floatBoxReuseBlk0 with
  term := .Jump 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac))
}

def floatBoxReuseTargetBlk1 : ssa.SsaBlock := {
  id := 1#u32
  params := alloc.vec.Vec.from [3#u32] (by scalar_tac)
  instrs := alloc.vec.Vec.from [
    .Prim (alloc.vec.Vec.from [2#u32] (by scalar_tac)) .FloatBox
      (alloc.vec.Vec.from [3#u32] (by scalar_tac)) none
  ] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [2#u32] (by scalar_tac))
}

def floatBoxReuseTargetFn : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 1#u32
  fun_atom := 2#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.from ([] : List ssa.ValType) (by scalar_tac)
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [floatBoxReuseTargetBlk0, floatBoxReuseTargetBlk1] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.F64, .Term, .Term, .F64] (by scalar_tac)
}

def floatBoxReuseTargetProg : ssa.SsaProgram :=
  { floatBoxReuseProg with functions := alloc.vec.Vec.from [floatBoxReuseTargetFn] (by scalar_tac) }

def boxReuseInitFacts : opt.facts.Facts := {
  initFacts with
  vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any, .Any] (by scalar_tac)] (by scalar_tac)
}

def boxReuseNextFacts : opt.facts.Facts := {
  initFacts with
  vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any, .Any, .Float] (by scalar_tac)] (by scalar_tac)
}

private def expectedBoxReuseDefs : alloc.vec.Vec opt.cfg.DefSite :=
  alloc.vec.Vec.from [.Instr 0#u32 0#u32, .Instr 0#u32 1#u32, .Param 1#u32 0#u32] (by scalar_tac)

private theorem k_push_all_1 (x : ssa.ValId) (h : [x].length ≤ Usize.max) :
    opt.ir.push_all (alloc.vec.Vec.from ([] : List ssa.ValId) h_len0) (alloc.vec.Vec.from [x] h).deref =
      ok (alloc.vec.Vec.from [x] (h_len1 x)) := by
  unfold opt.ir.push_all opt.ir.push_all_loop
  rw [loop.eq_1]
  simp only [opt.ir.push_all_loop.body, k_vec_deref, k_slice_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_slice_idx0, bind_ok, k_vec_push0, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]

private theorem k_boxReuse_def_sites :
    opt.cfg.def_sites floatBoxReuseFn = ok expectedBoxReuseDefs := by
  unfold opt.cfg.def_sites
  simp only [floatBoxReuseFn, k_vec_len3]
  rw [k_vec_resize3 opt.cfg.DefSite.Insts.CoreCloneClone .Undef rfl, bind_ok]
  unfold opt.cfg.def_sites_loop0
  -- b = 0
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, floatBoxReuseBlk0]
  unfold opt.cfg.def_sites_loop0_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0_loop0.body, k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
  -- instr 0: ConstFloatBits 0#u32
  unfold opt.cfg.def_sites_loop0_loop1
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0_loop1.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, opt.ir.instr_defs, k_vec_new, k_vec_resize_zero ssa.ValId.Insts.CoreCloneClone _ _ rfl, k_vec_push0]
  unfold opt.cfg.def_sites_loop0_loop1_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0_loop1_loop0.body, k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, opt.cfg.set_def, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_len3,
    show ¬ (0#usize ≥ 3#usize) by decide, k_vec_idx_mut0, k_defsite_eq_undef, k_cast_usize_u32 0#usize 0#u32 rfl,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases, lift]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- instr 1: Prim [1#u32] .FloatBox [0#u32] none
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_push_all_1]
  rw [loop.eq_1]
  simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len3,
    show ¬ (1#usize ≥ 3#usize) by decide, k_vec_idx_mut1, k_defsite_eq_undef,
    k_cast_usize_u32 1#usize 1#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, floatBoxReuseBlk1]
  rw [loop.eq_1]
  simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_vec_idx2, bind_ok, k_cast_u32_usize 2#u32 2#usize rfl, k_vec_len3,
    show ¬ (2#usize ≥ 3#usize) by decide, k_vec_idx_mut2, k_defsite_eq_undef, k_cast_usize_u32 1#usize 1#u32 rfl,
    k_cast_usize_u32 0#usize 0#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private theorem k_boxReuse_in_edges :
    opt.rewrite.in_edges floatBoxReuseFn = ok expectedInEdges := by
  unfold opt.rewrite.in_edges
  simp only [floatBoxReuseFn, k_vec_len2, k_vec_with_capacity]
  unfold opt.rewrite.in_edges_loop0
  rw [loop.eq_1]
  simp only [opt.rewrite.in_edges_loop0.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_new, k_vec_push0, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_push1, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  unfold opt.rewrite.in_edges_loop1
  rw [loop.eq_1]
  simp only [opt.rewrite.in_edges_loop1.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, floatBoxReuseBlk0, opt.ir.term_arms, k_vec_new,
    k_vec_resize_zero (BuiltinClone (U32 × ssa.BlockId)) _ _ rfl, k_vec_push0]
  unfold opt.rewrite.in_edges_loop1_loop0
  rw [loop.eq_1]
  simp only [opt.rewrite.in_edges_loop1_loop0.body, k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_prod_cases, lift, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len2,
    show (1#usize < 2#usize) by decide, k_vec_idx_mut1, k_cast_usize_u32 0#usize 0#u32 rfl, k_vec_push0,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, floatBoxReuseBlk1]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  simp only [expectedInEdges, opt.ir.ARM_JUMP]

private theorem k_boxReuse_all_succs : opt.cfg.all_succs floatBoxReuseFn = ok expectedSuccs := by
  unfold opt.cfg.all_succs opt.cfg.Dedup.new
  simp only [floatBoxReuseFn, k_vec_len2, k_vec_with_capacity]
  rw [k_vec_resize2 core.clone.CloneU32 opt.cfg.NONE rfl, bind_ok]
  simp only [bind_ok]
  unfold opt.cfg.all_succs_loop
  -- b = 0
  rw [loop.eq_1]
  simp only [opt.cfg.all_succs_loop.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    opt.cfg.block_succs_dedup, opt.cfg.Dedup.next_list, k_add_u32 0#u32 1#u32 1#u32 rfl, bind_ok,
    show ¬ (1#u32 = opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    opt.cfg.push_block_succs, lift, k_vec_len2, k_cast_usize_u32 2#usize 2#u32 rfl,
    k_vec_idx0, floatBoxReuseBlk0, k_vec_new, k_vec_push0]
  unfold opt.cfg.push_block_succs_loop
  rw [loop.eq_1]
  simp only [opt.cfg.push_block_succs_loop.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, opt.ir.instr_side_exit, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases, opt.cfg.push_term_succs, opt.cfg.Dedup.push, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    show (1#u32 < 2#u32) by decide, k_vec_idx1,
    show (opt.cfg.NONE != 1#u32) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx_mut1, k_vec_push0]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_add_u32 1#u32 1#u32 2#u32 rfl, bind_ok,
    show ¬ (2#u32 = opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx1, floatBoxReuseBlk1, k_vec_new]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases, k_vec_push1, k_add_usize 1#usize 1#usize 2#usize rfl]
  -- done
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private theorem k_boxReuse_cfg_build_eq : opt.cfg.build floatBoxReuseFn = ok expectedCfg := by
  unfold opt.cfg.build; rw [k_boxReuse_all_succs, bind_ok]; exact k_build_graph_expected

private def expectedBoxReuseKinds : Kinds :=
  alloc.vec.Vec.from [.No, .Box 0#u32, .Param] (by scalar_tac)

private theorem k_boxReuse_float_kinds_exists :
    ∃ cf, opt.unbox.float_kinds floatBoxReuseFn floatBoxReuseProg.literals.deref = ok (expectedBoxReuseKinds, cf) ∧
      opt.util.BitSet.contains cf 0#usize = ok false ∧
      opt.util.BitSet.contains cf 1#usize = ok true ∧
      opt.util.BitSet.contains cf 2#usize = ok true := by
  obtain ⟨blank, hblank, hblankMem⟩ := BeamcCore.Opt.InterfProofs.new_spec 3#usize
  obtain ⟨cf1, hcf1, hcf1Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec blank 1#usize
  obtain ⟨cf2, hcf2, hcf2Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec cf1 2#usize
  have hc0 : opt.util.BitSet.contains cf2 0#usize = ok false := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h0 : BeamcCore.Opt.InterfProofs.bmem blank 0 = false := hblankMem 0
    have h1 : BeamcCore.Opt.InterfProofs.bmem cf1 0 = false := by rw [hcf1Mem]; simp [h0]
    have h2 : BeamcCore.Opt.InterfProofs.bmem cf2 0 = false := by rw [hcf2Mem]; simp [h1]
    simpa using congrArg Result.ok h2
  have hc1 : opt.util.BitSet.contains cf2 1#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h1 : BeamcCore.Opt.InterfProofs.bmem cf1 1 = true := by rw [hcf1Mem]; simp
    have h2 : BeamcCore.Opt.InterfProofs.bmem cf2 1 = true := by rw [hcf2Mem]; simp [h1]
    simpa using congrArg Result.ok h2
  have hc2 : opt.util.BitSet.contains cf2 2#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h2 : BeamcCore.Opt.InterfProofs.bmem cf2 2 = true := by rw [hcf2Mem]; simp
    simpa using congrArg Result.ok h2
  refine ⟨cf2, ?_, hc0, hc1, hc2⟩
  unfold opt.unbox.float_kinds
  rw [k_boxReuse_def_sites, bind_ok, k_boxReuse_in_edges, bind_ok, k_boxReuse_cfg_build_eq, bind_ok]
  simp only [floatBoxReuseFn, k_vec_len3]
  rw [k_vec_resize3 opt.unbox.FKind.Insts.CoreCloneClone .No rfl, bind_ok]
  -- loop0: val 0 (.F64 -> .No), val 1 (.Prim [1] .FloatBox [0] none -> .Box 0), val 2 (.Param -> .Param)
  unfold opt.unbox.float_kinds_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop0.body, show (0#usize < 3#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant,
    show ¬ (2#isize = 0#isize) by scalar_tac, decide_false, Bool.false_eq_true,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 3#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, decide_true, expectedBoxReuseDefs,
    k_cast_u32_usize 0#u32 0#usize rfl, k_cast_u32_usize 1#u32 1#usize rfl,
    floatBoxReuseBlk0, lift, k_vec_len1, k_vec_idx0,
    k_vec_idx_mut1, k_prod_cases, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show (2#usize < 3#usize) by decide, ↓reduceIte,
    k_vec_idx1, k_vec_idx2, bind_ok, decide_true, expectedInEdges,
    opt.cfg.Cfg.reachable, expectedCfg, k_vec_len2, show (1#usize < 2#usize) by decide,
    show (1#u32 != opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    show (1#u32 != 0#u32) by decide,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_is_empty_cons, Bool.false_eq_true,
    k_vec_idx_mut2, k_prod_cases, k_add_usize 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  -- BitSet.new + loop1: insert 1 and 2
  have hneNo : core.cmp.PartialEq.ne.trait_default opt.unbox.FKind.Insts.CoreCmpPartialEqFKind
      .No .No = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      opt.unbox.FKind.Insts.CoreCmpPartialEqFKind opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq
      opt.unbox.FKind.read_discriminant
    simp
  rw [hblank, bind_ok]
  unfold opt.unbox.float_kinds_loop1
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop1.body, show (0#usize < 3#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, hneNo, Bool.false_eq_true, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 3#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_fkind_ne_box_no, hcf1, k_prod_cases, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show (2#usize < 3#usize) by decide, ↓reduceIte,
    k_vec_idx2, bind_ok, k_fkind_ne_param_no, hcf2, k_prod_cases, k_add_usize 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2: 1 fixpoint pass, nothing removed (incoming edge to param 2#u32 is 1#u32 ∈ cf2)!
  unfold opt.unbox.float_kinds_loop2
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop2.body, ↓reduceIte]
  unfold opt.unbox.float_kinds_loop2_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop2_loop0.body, show (0#usize < 3#usize) by decide, ↓reduceIte,
    hc0, bind_ok, Bool.false_eq_true, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 3#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_fkind_eq_box_param, Bool.false_eq_true,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show (2#usize < 3#usize) by decide, ↓reduceIte,
    hc2, bind_ok, k_vec_idx1, k_vec_idx2, k_fkind_eq_param_param, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_prod_cases]
  unfold opt.unbox.float_kinds_loop2_loop0_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.float_kinds_loop2_loop0_loop0.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, opt.rewrite.edge_arg, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    opt.ir.arm_args, k_cast_u32_usize 1#u32 1#usize rfl, hc1, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok,
    k_add_usize 2#usize 1#usize 3#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  rfl

private theorem k_boxReuse_push_val_3 :
    opt.facts.Facts.push_val boxReuseInitFacts 0#usize .Float = ok boxReuseNextFacts := by
  unfold opt.facts.Facts.push_val boxReuseInitFacts boxReuseNextFacts initFacts
  simp only [k_vec_idx_mut0, bind_ok, k_prod_cases, k_vec_push3]

/-- Pure-Lean kernel proof (`0 cbv`, `0 native_decide`, `0 sorry`) that `opt.unbox.unbox_floats`
on `floatBoxReuseProg` triggers `FKind.Box 0#u32` (`ShadowSource.reuse`), allocating only 1 fresh
shadow (`3#u32` for phi `2#u32`) and remapping `.Jump 1 [1]` directly to `.Jump 1 [0]`. -/
theorem floatBoxReuse_unbox_run :
    opt.unbox.unbox_floats floatBoxReuseProg 0#usize boxReuseInitFacts =
      ok (1#u32, floatBoxReuseTargetProg, boxReuseNextFacts) := by
  obtain ⟨cf, hfk, hc0, hc1, hc2⟩ := k_boxReuse_float_kinds_exists
  unfold opt.unbox.unbox_floats
  simp only [floatBoxReuseProg, k_vec_idx0, bind_ok]
  rw [k_boxReuse_def_sites, bind_ok]
  have hfk' : opt.unbox.float_kinds floatBoxReuseFn (alloc.vec.Vec.from ([] : List ssa.LitNode) h_len0).deref =
      ok (expectedBoxReuseKinds, cf) := hfk
  rw [hfk', bind_ok]
  simp only [k_prod_cases, floatBoxReuseFn, k_vec_len3]
  -- loop0: val 0 not in cf, val 1 is .Box 0 (not .Param), val 2 is .Param -> true
  unfold opt.unbox.unbox_floats_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop0.body, show (0#usize < 3#usize) by decide, ↓reduceIte,
    hc0, bind_ok, Bool.false_eq_true, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 3#usize) by decide, ↓reduceIte,
    hc1, bind_ok, expectedBoxReuseKinds, k_vec_idx1, k_fkind_eq_box_param,
    Bool.false_eq_true, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show (2#usize < 3#usize) by decide, ↓reduceIte,
    hc2, bind_ok, k_vec_idx2, k_fkind_eq_param_param,
    k_add_usize 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  -- shadow resize (3)
  rw [k_vec_resize3 ssa.ValId.Insts.CoreCloneClone core.num.U32.MAX rfl, bind_ok]
  -- loop1: val 0 skipped, val 1 REUSES 0#u32 (FKind.Box 0#u32!), val 2 allocates fresh 3#u32
  unfold opt.unbox.unbox_floats_loop1
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop1.body, show (0#usize < 3#usize) by decide, ↓reduceIte,
    hc0, bind_ok, Bool.false_eq_true, k_prod_cases, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 3#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_vec_idx_mut1, k_prod_cases,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show (2#usize < 3#usize) by decide, ↓reduceIte,
    hc2, bind_ok, k_vec_idx2, k_vec_idx_mut0, opt.rewrite.new_val, k_vec_len3,
    lift, k_cast_usize_u32 3#usize 3#u32 rfl, k_vec_push3, k_boxReuse_push_val_3, k_prod_cases,
    k_vec_idx_mut2, k_add_usize 2#usize 1#usize 3#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- index_mut function 0
  simp only [k_vec_idx_mut0, bind_ok, k_prod_cases, k_vec_len2]
  -- loop2: blk0 (both instrs copied verbatim!), blk1 (param 2 -> 3 + FloatBox 2 3)
  unfold opt.unbox.unbox_floats_loop2
  -- b = 0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop2.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut0, k_vec_idx0, bind_ok, k_prod_cases, floatBoxReuseBlk0, core.mem.replace, k_vec_len2,
    k_add_usize 2#usize 2#usize 4#usize rfl, k_vec_with_capacity, k_vec_new,
    k_vec_clone ssa.ValId.Insts.CoreCloneClone _ (fun _ => rfl)]
  unfold opt.unbox.unbox_floats_loop2_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop2_loop0.body, k_vec_len0, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, bind_ok, k_prod_cases]
  unfold opt.unbox.unbox_floats_loop2_loop1
  -- instr 0: ConstFloatBits 0#u32 (not in cf -> copied)
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop2_loop1.body, k_vec_len2, show (0#usize < 2#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, ssa.SsaInstr.Insts.CoreCloneClone.clone,
    ssa.ValId.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone, opt.ir.instr_defs,
    k_vec_new, k_vec_push0, k_vec_len1, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    show (0#usize < 3#usize) by decide, hc0, Bool.false_eq_true,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  -- instr 1: Prim [1] .FloatBox [0] none (in cf, kind = .Box 0 != .Lit -> copied!)
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide,
    ↓reduceIte, k_vec_idx1, bind_ok,
    k_vec_clone ssa.ValId.Insts.CoreCloneClone _ (fun _ => rfl),
    ssa.PrimOp.Insts.CoreCloneClone.clone, core.option.Option.Insts.CoreCloneClone.clone,
    k_push_all_1, k_vec_len1, k_vec_idx0, k_vec_push1,
    k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 3#usize) by decide, hc1,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut1, k_vec_idx1, bind_ok, floatBoxReuseBlk1, k_vec_len0, k_vec_len1,
    k_add_usize 0#usize 2#usize 2#usize rfl, k_vec_new, k_prod_cases]
  rw [loop.eq_1]
  simp only [show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_cast_u32_usize 2#u32 2#usize rfl, show (2#usize < 3#usize) by decide,
    hc2, k_vec_idx2, k_fkind_eq_param_param, opt.unbox.singleton, k_vec_with_capacity,
    k_vec_resize_one ssa.ValId.Insts.CoreCloneClone _ _ rfl, k_vec_push0,
    k_add_u32 0#u32 1#u32 1#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop3: blankMasks = [[], [false]]
  unfold opt.unbox.unbox_floats_loop3
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop3.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_vec_len0]
  rw [k_vec_resize0 core.clone.CloneBool false rfl, bind_ok]
  simp only [k_vec_push0, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_vec_len1]
  rw [k_vec_resize1 core.clone.CloneBool false rfl, bind_ok]
  simp only [k_vec_push1, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop4: masks = [[], [true]]
  unfold opt.unbox.unbox_floats_loop4
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop4.body, show (0#usize < 3#usize) by decide, ↓reduceIte,
    hc0, bind_ok, Bool.false_eq_true, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 3#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_fkind_eq_box_param, Bool.false_eq_true,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show (2#usize < 3#usize) by decide, ↓reduceIte,
    hc2, bind_ok, k_vec_idx2, k_fkind_eq_param_param, expectedBoxReuseDefs, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_idx_mut1, k_vec_idx_mut0,
    k_vec_len1, show (0#usize < 1#usize) by decide, k_add_usize 2#usize 1#usize 3#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (3#usize < 3#usize) by decide, ↓reduceIte, bind_ok]
  -- loop5: remap blk0's .Jump 1 [1] -> .Jump 1 [0] (reused shadow!)
  unfold opt.unbox.unbox_floats_loop5
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_floats_loop5.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut0, bind_ok, k_prod_cases, opt.unbox.remap_terminator, opt.ir.term_arms,
    k_vec_new, k_vec_push0]
  unfold opt.unbox.remap_terminator_loop
  rw [loop.eq_1]
  simp only [opt.unbox.remap_terminator_loop.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases, opt.ir.arm_args_mut, opt.ir.ARM_JUMP, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_deref, k_slice_idx1, opt.unbox.remap_args, k_vec_with_capacity]
  unfold opt.unbox.remap_args_loop
  rw [loop.eq_1]
  simp only [opt.unbox.remap_args_loop.body, k_slice_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_slice_idx0, bind_ok, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    k_slice_idx1, k_vec_push0, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut1, bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

theorem floatBoxReuse_source_isSome :
    (CoreToFullSsa.program (funIndex := none) floatBoxReuseProg noExternal).isSome = true := by rfl

def floatBoxReuseSource : Program :=
  (CoreToFullSsa.program (funIndex := none) floatBoxReuseProg noExternal).get floatBoxReuse_source_isSome

theorem floatBoxReuse_source_lower :
    CoreToFullSsa.program (funIndex := none) floatBoxReuseProg noExternal = some floatBoxReuseSource := by
  simp [floatBoxReuseSource]

theorem floatBoxReuse_target_isSome :
    (CoreToFullSsa.program (funIndex := none) floatBoxReuseTargetProg noExternal).isSome = true := by rfl

def floatBoxReuseTarget : Program :=
  (CoreToFullSsa.program (funIndex := none) floatBoxReuseTargetProg noExternal).get floatBoxReuse_target_isSome

theorem floatBoxReuse_target_lower :
    CoreToFullSsa.program (funIndex := none) floatBoxReuseTargetProg noExternal = some floatBoxReuseTarget := by
  simp [floatBoxReuseTarget]

private theorem floatBoxReuse_isFloatBoxDef {v raw : ssa.ValId}
    (h : IsFloatBoxDef floatBoxReuseFn v raw) : v = 1#u32 ∧ raw = 0#u32 := by
  obtain ⟨bv, pv, blkv, dsts, args, hblk, hins, hd, ha⟩ := h
  match bv with
  | 0 =>
    simp [floatBoxReuseFn] at hblk; subst hblk
    match pv with
    | 0 => simp [floatBoxReuseBlk0] at hins
    | 1 =>
      simp [floatBoxReuseBlk0] at hins
      rcases hins with ⟨rfl, rfl⟩
      simp at hd ha
      exact ⟨hd.symm, ha.symm⟩
    | _ + 2 => simp [floatBoxReuseBlk0] at hins
  | 1 =>
    simp [floatBoxReuseFn] at hblk; subst hblk
    simp [floatBoxReuseBlk1] at hins
  | _ + 2 => simp [floatBoxReuseFn] at hblk

def floatBoxReuse_dom : BoxReuseDom floatBoxReuseFn where
  reach _ _ := True
  avail b pos v := v = 1#u32 ∧ ((b = 0 ∧ 2 ≤ pos) ∨ b = 1)
  reach_entry := trivial
  reach_step_instr _ _ _ _ _ _ _ := trivial
  reach_step_jump _ _ _ _ _ _ _ _ _ := trivial
  reach_step_fail _ _ _ _ _ _ _ _ _ _ _ := trivial
  box_ne_raw v raw hbox := by
    obtain ⟨rfl, rfl⟩ := floatBoxReuse_isFloatBoxDef hbox; decide
  entry_no_box v raw hbox := by
    rintro ⟨_, ⟨_, h2⟩ | h1⟩ <;> omega
  box_raw_not_param_at_avail b blk v raw hblk _ hbox hav := by
    obtain ⟨rfl, rfl⟩ := floatBoxReuse_isFloatBoxDef hbox
    rcases hav.2 with ⟨rfl, h2⟩ | rfl
    · omega
    · simp [floatBoxReuseFn] at hblk; subst hblk; simp [floatBoxReuseBlk1]
  step_instr b pos blk ins v raw hblk hins _ hbox hav := by
    obtain ⟨rfl, rfl⟩ := floatBoxReuse_isFloatBoxDef hbox
    match b with
    | 0 =>
      simp [floatBoxReuseFn] at hblk; subst hblk
      match pos with
      | 0 =>
        rcases hav.2 with ⟨_, h2⟩ | h1 <;> omega
      | 1 =>
        simp [floatBoxReuseBlk0] at hins; subst hins
        exact Or.inl (by simp [verifierDestinations])
      | _ + 2 => simp [floatBoxReuseBlk0] at hins
    | 1 =>
      simp [floatBoxReuseFn] at hblk; subst hblk
      simp [floatBoxReuseBlk1] at hins
    | _ + 2 => simp [floatBoxReuseFn] at hblk
  step_jump b blk dst dstBlk args v raw hblk hedge _ _ hbox hav := by
    obtain ⟨rfl, rfl⟩ := floatBoxReuse_isFloatBoxDef hbox
    match b with
    | 0 =>
      simp [floatBoxReuseFn] at hblk; subst hblk
      exact ⟨rfl, Or.inl ⟨rfl, by simp [floatBoxReuseBlk0]⟩⟩
    | 1 =>
      simp [floatBoxReuseFn] at hblk; subst hblk
      simp [floatBoxReuseBlk1] at hedge; cases hedge
    | _ + 2 => simp [floatBoxReuseFn] at hblk
  step_fail b pos blk ins fb fbBlk v raw hblk hins hfail _ _ _ _ := by
    match b with
    | 0 =>
      simp [floatBoxReuseFn] at hblk; subst hblk
      match pos with
      | 0 => simp [floatBoxReuseBlk0] at hins; subst hins; simp [Bsm.InstrFailBlock] at hfail
      | 1 => simp [floatBoxReuseBlk0] at hins; subst hins; simp [Bsm.InstrFailBlock] at hfail
      | _ + 2 => simp [floatBoxReuseBlk0] at hins
    | 1 =>
      simp [floatBoxReuseFn] at hblk; subst hblk
      simp [floatBoxReuseBlk1] at hins
    | _ + 2 => simp [floatBoxReuseFn] at hblk
  term_arg_avail b blk dst args v raw hblk hedge _ _ hbox := by
    obtain ⟨rfl, rfl⟩ := floatBoxReuse_isFloatBoxDef hbox
    match b with
    | 0 =>
      simp [floatBoxReuseFn] at hblk; subst hblk
      exact ⟨rfl, Or.inl ⟨rfl, by simp [floatBoxReuseBlk0]⟩⟩
    | 1 =>
      simp [floatBoxReuseFn] at hblk; subst hblk
      simp [floatBoxReuseBlk1] at hedge; cases hedge
    | _ + 2 => simp [floatBoxReuseFn] at hblk

theorem floatBoxReuse_wf : UnboxFloatsProgramWf floatBoxReuseProg 0#usize noExternal where
  idMatchesIndex := by
    intro i f hf
    cases i with
    | zero => simp [floatBoxReuseProg] at hf; subst hf; rfl
    | succ i' => simp [floatBoxReuseProg] at hf
  entryParamLenEq := by
    intro f eb hf heb
    simp [floatBoxReuseProg] at hf; subst hf
    simp [floatBoxReuseFn] at heb; subst heb
    rfl
  exportArityFi := by
    intro m n a id heid _ f hf
    simp [floatBoxReuseProg] at hf; subst hf
    rw [CoreToFullSsa.programLink_exportId] at heid
    simp [floatBoxReuseProg] at heid
    exact heid.2.2.1
  externalNoMod := by
    intro f _ n a pc h; cases h
  blocksBound := by
    intro f hf; simp [floatBoxReuseProg] at hf; subst hf; decide
  instrsBound := by
    intro f hf b hb
    simp [floatBoxReuseProg] at hf; subst hf
    simp [floatBoxReuseFn] at hb
    rcases hb with rfl | rfl <;> decide
  valTypesBound := by
    intro f hf; simp [floatBoxReuseProg] at hf; subst hf; decide
  defsUnique := by
    intro f hf; simp [floatBoxReuseProg] at hf; subst hf; decide
  defsInBounds := by
    intro f hf v hv
    simp [floatBoxReuseProg] at hf; subst hf
    simp [floatBoxReuseFn, floatBoxReuseBlk0, floatBoxReuseBlk1, verifierBlockDefinitions, verifierDestinations] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  usesInBounds := by
    intro f hf blk hblk
    simp [floatBoxReuseProg] at hf; subst hf
    simp [floatBoxReuseFn] at hblk
    rcases hblk with rfl | rfl
    · constructor
      · intro ins hins u hu
        simp [floatBoxReuseBlk0] at hins
        rcases hins with rfl | rfl
        · simp [allInstrOperands] at hu
        · simp [allInstrOperands] at hu; subst hu; decide
      · intro u hu
        simp [floatBoxReuseBlk0, allTermOperands] at hu
        subst hu; decide
    · constructor
      · intro ins hins; simp [floatBoxReuseBlk1] at hins
      · intro u hu
        simp [floatBoxReuseBlk1, allTermOperands] at hu
        subst hu; decide
  boxReuseDom := by
    intro f hf
    simp [floatBoxReuseProg] at hf; subst hf
    exact ⟨floatBoxReuse_dom⟩

/-- Non-vacuous end-to-end `ProductionOptStage` instantiation of `opt.unbox.unbox_floats`
on `floatBoxReuseProg` (genuinely exercising `FKind.Box 0#u32` / `ShadowSource.reuse`),
using ZERO manual callbacks, ZERO `cbv`, ZERO `native_decide`. -/
theorem floatBoxReuse_productionOptStage (contract : ProgramPassContract) :
    ProductionOptStage contract floatBoxReuseSource floatBoxReuseTarget :=
  ProductionOptStage.ofUnboxFloatsConcrete
    floatBoxReuse_unbox_run floatBoxReuse_source_lower floatBoxReuse_target_lower floatBoxReuse_wf

/-- Lightweight verified-entry corollary exercising `ProductionOptStage.ofUnboxFloatsVerified`
directly on `floatBoxReuseProg` (discharging `BoxReuseDom`, `blocksBound`, and `instrsBound`
automatically from `ssa.verify.verify_code floatBoxReuseFn = ok 0#u8`). -/
theorem floatBoxReuse_productionOptStage_verified (contract : ProgramPassContract)
    (hverify : ssa.verify.verify_code floatBoxReuseFn = ok 0#u8) :
    ProductionOptStage contract floatBoxReuseSource floatBoxReuseTarget :=
  ProductionOptStage.ofUnboxFloatsVerified
    floatBoxReuse_unbox_run floatBoxReuse_source_lower floatBoxReuse_target_lower
    floatBoxReuse_wf.idMatchesIndex floatBoxReuse_wf.entryParamLenEq
    floatBoxReuse_wf.exportArityFi floatBoxReuse_wf.externalNoMod
    floatBoxReuse_wf.valTypesBound floatBoxReuse_wf.defsUnique
    (fun f hf => by simp [floatBoxReuseProg] at hf; subst hf; exact hverify)
    (fun f hf => by simp [floatBoxReuseProg] at hf; subst hf; decide)

end BeamcProofs.Opt.Extracted.Unbox
