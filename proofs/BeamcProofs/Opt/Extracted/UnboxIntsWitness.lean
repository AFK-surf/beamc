/-
  End-to-end non-vacuous kernel witness (`0 native_decide`, `0 cbv`, `0 sorry`) for
  `ProductionOptStage.ofUnboxIntsConcrete`:

  Constructs a concrete 2-block integer-phi CoreSSA program `intPhiProg`:
  - `blk0`: `params = []`, `instrs = [.ConstSmall 0#u32 3#i64]`,
            `term = .Jump 1#u32 [0#u32]`
  - `blk1`: `params = [1#u32]`, `instrs = []`, `term = .Return [1#u32]`
  - `val_types = [.Term, .Term]`

  Proves purely in the Lean kernel (zero `cbv`, zero `native_decide`, zero `sorry`) that:
  1. `opt.unbox.unbox_ints intPhiProg 0#usize intPhiFacts = ok (1#u32, intPhiTargetProg, intPhiNextFacts)`
     (a nontrivial rewrite with `count = 1#u32`: `blk0` emits `.ConstSmall 2#u32 3#i64` and
      jumps with `[2#u32]`; `blk1` receives raw `.I64` parameter `3#u32` and boxes it into `1#u32`
      via `.BoxI64 1#u32 3#u32`);
  2. `CoreToFullSsa.program intPhiProg noExternal = some intPhiSource` and
     `CoreToFullSsa.program intPhiTargetProg noExternal = some intPhiTarget`;
  3. `UnboxIntsProgramWf intPhiProg 0#usize intPhiFacts noExternal`;
  4. `ProductionOptStage.ofUnboxIntsConcrete` produces a full `ProductionOptStage contract
     intPhiSource intPhiTarget` (finite `Refines` + `InfiniteTraceRefinesAt` +
     `PreemptionCertificate` + `StageBoundary`) with ZERO manual callbacks.
-/
import BeamcProofs.Opt.Extracted.UnboxIntsDriver
import BeamcProofs.Opt.Extracted.UnboxFloatsWitness
import BeamcProofs.Opt.Extracted.KernelEvalHelpers

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa BeamcProofs.Spec.FullMachine
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcProofs.Opt.Extracted.KernelEval
open BeamcProofs.Opt.Extracted.Unbox (allInstrOperands allTermOperands noExternal
  expectedSuccs expectedCfg k_build_graph_expected)

/-! ### 1. Concrete 2-block integer-phi source and target programs -/

def intPhiBlk0 : ssa.SsaBlock := {
  id := 0#u32
  params := alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)
  instrs := alloc.vec.Vec.from [.ConstSmall 0#u32 3#i64] (by scalar_tac)
  term := .Jump 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac))
}

def intPhiBlk1 : ssa.SsaBlock := {
  id := 1#u32
  params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
  instrs := alloc.vec.Vec.from ([] : List ssa.SsaInstr) (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac))
}

def intPhiFn : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 1#u32
  fun_atom := 2#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.from ([] : List ssa.ValType) (by scalar_tac)
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [intPhiBlk0, intPhiBlk1] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac)
}

def intPhiProg : ssa.SsaProgram := {
  atom_table := alloc.vec.Vec.from ["", "m", "f"] (by scalar_tac)
  functions := alloc.vec.Vec.from [intPhiFn] (by scalar_tac)
  exports := alloc.vec.Vec.from [(1#u32, 2#u32, 0#u32, 0#u32)] (by scalar_tac)
  literals := alloc.vec.Vec.from ([] : List ssa.LitNode) (by scalar_tac)
  on_load := alloc.vec.Vec.from ([] : List ssa.FuncId) (by scalar_tac)
  records := alloc.vec.Vec.from ([] : List ssa.SsaRecordDef) (by scalar_tac)
}

def intPhiTargetBlk0 : ssa.SsaBlock := {
  id := 0#u32
  params := alloc.vec.Vec.from ([] : List ssa.ValId) (by scalar_tac)
  instrs := alloc.vec.Vec.from [.ConstSmall 0#u32 3#i64, .ConstSmall 2#u32 3#i64] (by scalar_tac)
  term := .Jump 1#u32 (alloc.vec.Vec.from [2#u32] (by scalar_tac))
}

def intPhiTargetBlk1 : ssa.SsaBlock := {
  id := 1#u32
  params := alloc.vec.Vec.from [3#u32] (by scalar_tac)
  instrs := alloc.vec.Vec.from [.BoxI64 1#u32 3#u32] (by scalar_tac)
  term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac))
}

def intPhiTargetFn : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 1#u32
  fun_atom := 2#u32
  arity := 0#u16
  conv := .Boxed
  param_types := alloc.vec.Vec.from ([] : List ssa.ValType) (by scalar_tac)
  ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
  blocks := alloc.vec.Vec.from [intPhiTargetBlk0, intPhiTargetBlk1] (by scalar_tac)
  val_types := alloc.vec.Vec.from [.Term, .Term, .I64, .I64] (by scalar_tac)
}

def intPhiTargetProg : ssa.SsaProgram :=
  { intPhiProg with functions := alloc.vec.Vec.from [intPhiTargetFn] (by scalar_tac) }

def intPhiFacts : opt.facts.Facts := {
  vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any] (by scalar_tac)] (by scalar_tac)
  rets := alloc.vec.Vec.from ([] : List (alloc.vec.Vec witness.ValFact)) (by scalar_tac)
  exec := alloc.vec.Vec.from ([] : List opt.util.BitSet) (by scalar_tac)
  accepted := { words := alloc.vec.Vec.from ([] : List U64) (by scalar_tac) }
}

def intPhiNextFacts : opt.facts.Facts := {
  intPhiFacts with
  vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any, .Any, .Any] (by scalar_tac)] (by scalar_tac)
}

/-! ### 2. Pure-Lean kernel evaluation lemmas for `opt.unbox.Kind` and `intPhiFn` -/

private theorem k_defsite_eq_undef :
    opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq .Undef .Undef = ok true := by
  unfold opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq opt.cfg.DefSite.read_discriminant
  simp

private theorem k_kind_ne_const_no (c : I64) :
    core.cmp.PartialEq.ne.trait_default opt.unbox.Kind.Insts.CoreCmpPartialEqKind
      (.Const c) .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (2#isize = 0#isize) by scalar_tac]

private theorem k_kind_ne_param_no :
    core.cmp.PartialEq.ne.trait_default opt.unbox.Kind.Insts.CoreCmpPartialEqKind
      .Param .No = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (6#isize = 0#isize) by scalar_tac]

private theorem k_kind_eq_const_param (c : I64) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Const c) .Param = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (2#isize = 6#isize) by scalar_tac]

private theorem k_kind_eq_const_fix (c : I64) :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq (.Const c) .Fix = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (2#isize = 7#isize) by scalar_tac]

private theorem k_kind_eq_param_fix :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq .Param .Fix = ok false := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp [show ¬ (6#isize = 7#isize) by scalar_tac]

private theorem k_kind_eq_param_param :
    opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq .Param .Param = ok true := by
  unfold opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq opt.unbox.Kind.read_discriminant
  simp

private def intPhiDefs : alloc.vec.Vec opt.cfg.DefSite :=
  alloc.vec.Vec.from [.Instr 0#u32 0#u32, .Param 1#u32 0#u32] (by scalar_tac)

private def intPhiInEdges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32)) :=
  alloc.vec.Vec.from [
    alloc.vec.Vec.from ([] : List (U32 × U32)) (by scalar_tac),
    alloc.vec.Vec.from [(0#u32, opt.ir.ARM_JUMP)] (by scalar_tac)
  ] (by scalar_tac)

private def intPhiKinds : Kinds :=
  alloc.vec.Vec.from [.Const 3#i64, .Param] (by scalar_tac)

private theorem k_int_def_sites :
    opt.cfg.def_sites intPhiFn = ok intPhiDefs := by
  unfold opt.cfg.def_sites
  simp only [intPhiFn, k_vec_len2]
  rw [k_vec_resize2 opt.cfg.DefSite.Insts.CoreCloneClone .Undef rfl, bind_ok]
  unfold opt.cfg.def_sites_loop0
  -- b = 0
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0.body, k_vec_len2, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, intPhiBlk0]
  unfold opt.cfg.def_sites_loop0_loop0
  rw [loop.eq_1]
  simp only [opt.cfg.def_sites_loop0_loop0.body, k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases]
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
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, intPhiBlk1]
  rw [loop.eq_1]
  simp only [k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, k_vec_idx1, bind_ok, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len2,
    show ¬ (1#usize ≥ 2#usize) by decide, k_vec_idx_mut1, k_defsite_eq_undef, k_cast_usize_u32 1#usize 1#u32 rfl,
    k_cast_usize_u32 0#usize 0#u32 rfl, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private theorem k_int_in_edges :
    opt.rewrite.in_edges intPhiFn = ok intPhiInEdges := by
  unfold opt.rewrite.in_edges
  simp only [intPhiFn, k_vec_len2, k_vec_with_capacity]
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
    k_vec_idx0, bind_ok, intPhiBlk0, opt.ir.term_arms,
    show ssa.TERM_ARM_JUMP = opt.ir.ARM_JUMP by unfold opt.ir.ARM_JUMP; rfl, k_vec_new,
    k_vec_resize_zero (BuiltinClone (U32 × ssa.BlockId)) _ _ rfl, k_vec_push0]
  unfold opt.rewrite.in_edges_loop1_loop0
  rw [loop.eq_1]
  simp only [opt.rewrite.in_edges_loop1_loop0.body, k_vec_len1, show (0#usize < 1#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, lift, k_cast_u32_usize 1#u32 1#usize rfl, k_vec_len2, show (1#usize < 2#usize) by decide,
    k_vec_idx_mut1, k_cast_usize_u32 0#usize 0#u32 rfl, k_vec_push0,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, intPhiBlk1]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private theorem k_int_all_succs : opt.cfg.all_succs intPhiFn = ok expectedSuccs := by
  unfold opt.cfg.all_succs opt.cfg.Dedup.new
  simp only [intPhiFn, k_vec_len2, k_vec_with_capacity]
  rw [k_vec_resize2 core.clone.CloneU32 opt.cfg.NONE rfl, bind_ok]
  simp only [bind_ok]
  unfold opt.cfg.all_succs_loop
  rw [loop.eq_1]
  simp only [opt.cfg.all_succs_loop.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    opt.cfg.block_succs_dedup, opt.cfg.Dedup.next_list, k_add_u32 0#u32 1#u32 1#u32 rfl, bind_ok,
    show ¬ (1#u32 = opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    opt.cfg.push_block_succs, lift, k_vec_len2, k_cast_usize_u32 2#usize 2#u32 rfl,
    k_vec_idx0, intPhiBlk0, k_vec_new, k_vec_push0]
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
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_add_u32 1#u32 1#u32 2#u32 rfl, bind_ok,
    show ¬ (2#u32 = opt.cfg.NONE) by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    k_vec_idx1, intPhiBlk1, k_vec_new]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte,
    bind_ok, k_prod_cases, k_vec_push1, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

private theorem k_int_cfg : opt.cfg.build intPhiFn = ok expectedCfg := by
  unfold opt.cfg.build
  rw [k_int_all_succs, bind_ok]
  exact k_build_graph_expected

private theorem k_val_any_0 :
    opt.facts.Facts.val intPhiFacts 0#usize 0#u32 = ok .Any := by
  unfold opt.facts.Facts.val opt.facts.get intPhiFacts
  simp only [↓reduceIte, k_vec_idx0, bind_ok,
    lift, k_cast_u32_usize 0#u32 0#usize rfl, k_vec_deref, k_slice_len2,
    show (0#usize < 2#usize) by decide, k_slice_idx0]

private theorem k_valtype_ne_term :
    core.cmp.PartialEq.ne.trait_default ssa.ValType.Insts.CoreCmpPartialEqValType
      ssa.ValType.Term ssa.ValType.Term = ok false := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    ssa.ValType.Insts.CoreCmpPartialEqValType
    ssa.ValType.Insts.CoreCmpPartialEqValType.eq ssa.ValType.read_discriminant
  simp

private theorem k_val_any_1 :
    opt.facts.Facts.val { intPhiFacts with
      vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any, .Any] (h_len3 _ _ _)] (h_len1 _) }
      0#usize 1#u32 = ok .Any := by
  unfold opt.facts.Facts.val opt.facts.get intPhiFacts
  simp only [k_vec_idx0, bind_ok, lift, k_cast_u32_usize 1#u32 1#usize rfl,
    k_vec_deref, k_slice_idx1]
  split <;> rfl

private theorem k_push_val_2 :
    opt.facts.Facts.push_val intPhiFacts 0#usize .Any =
      ok { intPhiFacts with
        vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any, .Any] (h_len3 _ _ _)] (h_len1 _) } := by
  unfold opt.facts.Facts.push_val intPhiFacts
  simp only [k_vec_idx_mut0, bind_ok, k_vec_push2, k_prod_cases]

private theorem k_push_val_3 :
    opt.facts.Facts.push_val { intPhiFacts with
        vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any, .Any] (h_len3 _ _ _)] (h_len1 _) }
      0#usize .Any = ok intPhiNextFacts := by
  unfold opt.facts.Facts.push_val intPhiFacts intPhiNextFacts
  simp only [k_vec_idx_mut0, bind_ok, k_vec_push3, k_prod_cases]
  rfl

/-! ### 3. Pure-Lean kernel evaluation of `opt.unbox.unbox_ints intPhiProg 0#usize intPhiFacts` -/

theorem intPhi_unbox_run :
    opt.unbox.unbox_ints intPhiProg 0#usize intPhiFacts =
      ok (1#u32, intPhiTargetProg, intPhiNextFacts) := by
  obtain ⟨bs0, hbs0, _⟩ := BeamcCore.Opt.InterfProofs.new_spec 2#usize
  obtain ⟨bs1, hbs1, hbs1Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs0 0#usize
  obtain ⟨bs2, hbs2, hbs2Mem⟩ := BeamcCore.Opt.InterfProofs.insert_spec bs1 1#usize
  have hc0 : opt.util.BitSet.contains bs2 0#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h1 : BeamcCore.Opt.InterfProofs.bmem bs1 0 = true := by rw [hbs1Mem]; simp
    have h2 : BeamcCore.Opt.InterfProofs.bmem bs2 0 = true := by rw [hbs2Mem]; simp [h1]
    simpa using congrArg Result.ok h2
  have hc1 : opt.util.BitSet.contains bs2 1#usize = ok true := by
    rw [BeamcCore.Opt.InterfProofs.contains_eq]
    have h2 : BeamcCore.Opt.InterfProofs.bmem bs2 1 = true := by rw [hbs2Mem]; simp
    simpa using congrArg Result.ok h2
  unfold opt.unbox.unbox_ints
  simp only [intPhiProg, k_vec_idx0, bind_ok]
  rw [k_int_def_sites, bind_ok, k_int_in_edges, bind_ok, k_int_cfg, bind_ok]
  simp only [intPhiFn, k_vec_len2]
  rw [k_vec_resize2 opt.unbox.Kind.Insts.CoreCloneClone .No rfl, bind_ok]
  -- loop0: classify v=0 -> Const 3, v=1 -> Param
  unfold opt.unbox.unbox_ints_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop0.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    opt.unbox.classify_int_value, k_vec_idx0, bind_ok, k_valtype_ne_term, Bool.false_eq_true,
    intPhiDefs, k_vec_deref, k_slice_idx0, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    intPhiBlk0, k_vec_idx_mut0, k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  have hisEmpty1 : ∀ {α : Type} (x : α) (h : ([x] : List α).length ≤ Usize.max),
      alloc.vec.Vec.is_empty (alloc.vec.Vec.from [x] h) = ok false := fun _ _ => by
    simp [alloc.vec.Vec.is_empty]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_valtype_ne_term, Bool.false_eq_true,
    k_slice_idx1, k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize != 0#usize) = true by decide,
    opt.cfg.Cfg.reachable, expectedCfg, k_vec_len2,
    show (1#u32 != opt.cfg.NONE) = true by unfold opt.cfg.NONE core.num.U32.MAX; decide,
    intPhiInEdges, k_vec_deref, hisEmpty1,
    k_vec_idx_mut1, k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- BitSet.new 2
  rw [hbs0, bind_ok]
  -- loop1: insert 0 and 1 into cu -> (bs2, 2)
  unfold opt.unbox.unbox_ints_loop1
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop1.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx0, bind_ok, k_kind_ne_const_no, hbs1, k_prod_cases, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_kind_ne_param_no, hbs2, k_prod_cases, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2: fixed-point closure (1 pass, changed = false)
  unfold opt.unbox.unbox_ints_loop2
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop2.body, ↓reduceIte]
  unfold opt.unbox.unbox_ints_loop2_loop0
  -- v = 0 (Const -> stays)
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop2_loop0.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, k_vec_idx0, k_add_usize 0#usize 1#usize 1#usize rfl]
  -- v = 1 (Param -> check incoming edge (0, ARM_JUMP), arg 0 is in bs2 -> stays)
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_prod_cases, lift, k_cast_u32_usize 1#u32 1#usize rfl]
  unfold opt.unbox.unbox_ints_loop2_loop0_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop2_loop0_loop0.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases, opt.rewrite.edge_arg, opt.ir.arm_args,
    lift, k_cast_u32_usize 0#u32 0#usize rfl, hc0, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  -- loop2_loop0 done (v = 2)
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop2 done (changed = false)
  rw [loop.eq_1]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  -- loop3: interesting = true (from v = 1 Param)
  unfold opt.unbox.unbox_ints_loop3
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop3.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, k_vec_idx0, Bool.false_eq_true, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop4: used_fix = empty, any_fix = false
  unfold opt.unbox.unbox_ints_loop4
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop4.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, k_vec_idx0, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, lift, k_cast_u32_usize 1#u32 1#usize rfl]
  unfold opt.unbox.unbox_ints_loop4_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop4_loop0.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases, opt.rewrite.edge_arg, opt.ir.arm_args,
    lift, k_cast_u32_usize 0#u32 0#usize rfl, k_kind_eq_const_fix, Bool.false_eq_true,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop5: prune unused Fix (none present -> cu unchanged = bs2)
  unfold opt.unbox.unbox_ints_loop5
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop5.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, k_vec_idx0, k_kind_eq_const_fix, Bool.false_eq_true,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_kind_eq_param_fix, Bool.false_eq_true,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- shadow resize
  rw [k_vec_resize2 ssa.ValId.Insts.CoreCloneClone core.num.U32.MAX rfl, bind_ok]
  -- loop6: allocate shadows 2#u32 and 3#u32
  unfold opt.unbox.unbox_ints_loop6
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop6.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, k_vec_idx0, lift, k_cast_usize_u32 0#usize 0#u32 rfl, k_val_any_0,
    k_vec_idx_mut0, opt.rewrite.new_val, k_vec_len2,
    k_cast_usize_u32 2#usize 2#u32 rfl, k_vec_push2, k_push_val_2, k_prod_cases,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_cast_usize_u32 1#usize 1#u32 rfl, k_val_any_1,
    k_vec_idx_mut0, k_vec_len3, k_cast_usize_u32 3#usize 3#u32 rfl, k_vec_push3, k_push_val_3,
    k_prod_cases, k_vec_idx_mut1, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- index_mut function 0 (any_fix = false -> preRewriteBlocks = f.blocks)
  simp only [k_vec_idx_mut0, bind_ok, k_prod_cases, k_vec_len2]
  -- loop7: rewrite blk0 and blk1
  unfold opt.unbox.unbox_ints_loop7
  -- b = 0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop7.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut0, k_vec_idx0, bind_ok, k_prod_cases, core.mem.replace, k_vec_len1,
    k_add_usize 1#usize 2#usize 3#usize rfl, k_vec_with_capacity, k_vec_new,
    k_vec_clone ssa.ValId.Insts.CoreCloneClone _ (fun _ => rfl)]
  unfold opt.unbox.unbox_ints_loop7_loop0
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop7_loop0.body, k_vec_len0, show ¬ (0#usize < 0#usize) by decide,
    ↓reduceIte, bind_ok, k_prod_cases]
  unfold opt.unbox.unbox_ints_loop7_loop1
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop7_loop1.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases, ssa.SsaInstr.Insts.CoreCloneClone.clone,
    ssa.ValId.Insts.CoreCloneClone.clone, core.clone.impls.CloneI64.clone, opt.ir.instr_defs,
    k_vec_new, k_vec_push0, k_vec_push1,
    lift, k_cast_u32_usize 0#u32 0#usize rfl, show (0#usize < 2#usize) by decide, hc0,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- b = 1
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut1, k_vec_idx1, bind_ok, intPhiBlk1, k_vec_len0, k_vec_len1,
    k_add_usize 0#usize 2#usize 2#usize rfl, k_vec_new, k_prod_cases,
    k_vec_clone ssa.ValId.Insts.CoreCloneClone _ (fun _ => rfl)]
  rw [loop.eq_1]
  simp only [show (0#usize < 1#usize) by decide, ↓reduceIte, k_vec_idx0, bind_ok,
    k_cast_u32_usize 1#u32 1#usize rfl, show (1#usize < 2#usize) by decide, hc1, k_vec_idx1,
    k_kind_eq_param_param, k_vec_push0, k_add_u32 0#u32 1#u32 1#u32 rfl,
    k_add_usize 0#usize 1#usize 1#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  -- loop7 done
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, k_prod_cases]
  -- loop8: blankMasks = [[], [false]]
  unfold opt.unbox.unbox_ints_loop8
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop8.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    opt.unbox.edge_len, k_vec_idx0, bind_ok, k_vec_len0]
  rw [k_vec_resize0 core.clone.CloneBool false rfl, bind_ok]
  simp only [k_vec_push0, bind_ok, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx1, bind_ok, k_vec_len1]
  rw [k_vec_resize1 core.clone.CloneBool false rfl, bind_ok]
  simp only [k_vec_push1, bind_ok, k_add_usize 1#usize 1#usize 2#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop9: masks = [[], [true]]
  unfold opt.unbox.unbox_ints_loop9
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop9.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    hc0, bind_ok, k_vec_idx0, k_kind_eq_const_param, Bool.false_eq_true,
    k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    hc1, bind_ok, k_vec_idx1, k_kind_eq_param_param, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_idx_mut1, k_vec_idx_mut0, k_vec_len1, show ¬ (0#usize ≥ 1#usize) by decide,
    k_add_usize 1#usize 1#usize 2#usize rfl, k_prod_cases]
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  -- loop10: remap blk0's .Jump 1 [0] -> .Jump 1 [2]
  unfold opt.unbox.unbox_ints_loop10
  rw [loop.eq_1]
  simp only [opt.unbox.unbox_ints_loop10.body, show (0#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut0, bind_ok, k_prod_cases, opt.unbox.remap_terminator, opt.ir.term_arms,
    show ssa.TERM_ARM_JUMP = opt.ir.ARM_JUMP by unfold opt.ir.ARM_JUMP; rfl,
    k_vec_new, k_vec_push0]
  unfold opt.unbox.remap_terminator_loop
  rw [loop.eq_1]
  simp only [opt.unbox.remap_terminator_loop.body, k_vec_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_vec_idx0, bind_ok, k_prod_cases, opt.ir.arm_args_mut, lift,
    k_cast_u32_usize 1#u32 1#usize rfl, k_vec_deref, k_slice_idx1, opt.unbox.remap_args,
    k_vec_with_capacity]
  unfold opt.unbox.remap_args_loop
  rw [loop.eq_1]
  simp only [opt.unbox.remap_args_loop.body, k_slice_len1, show (0#usize < 1#usize) by decide,
    ↓reduceIte, k_slice_idx0, bind_ok, lift, k_cast_u32_usize 0#u32 0#usize rfl,
    k_vec_push0, k_add_usize 0#usize 1#usize 1#usize rfl]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  rw [loop.eq_1]
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, bind_ok]
  -- b = 1: .Return [1] (no arms)
  rw [loop.eq_1]
  simp only [show (1#usize < 2#usize) by decide, ↓reduceIte,
    k_vec_idx_mut1, bind_ok, k_prod_cases]
  rw [loop.eq_1]
  simp only [k_vec_len0, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok,
    k_add_usize 1#usize 1#usize 2#usize rfl]
  -- loop8 done
  rw [loop.eq_1]
  simp only [show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok]
  rfl

/-! ### 4. CoreToFullSsa projections, `UnboxIntsProgramWf`, and `ProductionOptStage` -/

def intPhiSource : FullSsa.Program :=
  (CoreToFullSsa.program (funIndex := none) intPhiProg noExternal).get (by
    decide +kernel)

def intPhiTarget : FullSsa.Program :=
  (CoreToFullSsa.program (funIndex := none) intPhiTargetProg noExternal).get (by
    decide +kernel)

theorem intPhi_source_proj :
    CoreToFullSsa.program (funIndex := none) intPhiProg noExternal = some intPhiSource :=
  (Option.some_get _).symm

theorem intPhi_target_proj :
    CoreToFullSsa.program (funIndex := none) intPhiTargetProg noExternal = some intPhiTarget :=
  (Option.some_get _).symm

private def intPhi_factsInductive :
    IntFactsInductive intPhiFn intPhiFacts 0#usize := by
  have hnoRange : ∀ (v : ssa.ValId) (vf : witness.ValFact) (lo hi : I64),
      opt.facts.Facts.val intPhiFacts 0#usize v = ok vf →
      opt.facts.int_range vf = ok (some (lo, hi)) → False := by
    intro v vf lo hi hvf hrg
    unfold opt.facts.Facts.val opt.facts.get intPhiFacts at hvf
    simp only [k_vec_idx0, bind_ok, lift, k_vec_deref, k_slice_len2] at hvf
    have hvfAny : vf = .Any := by
      have hcast : (UScalar.cast .Usize v).val = v.val := by scalar_tac
      split at hvf
      · rename_i hlt
        have hvlt : v.val < 2 := by
          have : (UScalar.cast .Usize v).val < 2 := hlt
          omega
        have : v.val = 0 ∨ v.val = 1 := by omega
        rcases this with h0 | h1
        · have heq : UScalar.cast .Usize v = 0#usize := UScalar.eq_of_val_eq (by rw [hcast, h0]; rfl)
          rw [heq] at hvf; simp [k_slice_idx0] at hvf
          exact hvf.symm
        · have heq : UScalar.cast .Usize v = 1#usize := UScalar.eq_of_val_eq (by rw [hcast, h1]; rfl)
          rw [heq] at hvf; simp [k_slice_idx1] at hvf
          exact hvf.symm
      · simp at hvf; exact hvf.symm
    subst hvfAny; simp [opt.facts.int_range] at hrg
  exact IntFactsInductive.ofNoRanges k_int_def_sites (by rfl)
    (by intro blk hblk c t1 a1 t2 a2 hbr
        simp [intPhiFn] at hblk
        rcases hblk with rfl | rfl <;> simp [intPhiBlk0, intPhiBlk1] at hbr)
    hnoRange

theorem intPhi_wf : UnboxIntsProgramWf intPhiProg 0#usize intPhiFacts noExternal := {
  idMatchesIndex := by
    intro i f hf
    cases i with
    | zero => simp [intPhiProg] at hf; subst hf; rfl
    | succ _ => simp [intPhiProg] at hf
  entryParamLenEq := by
    intro f eb hf heb
    have hfEq : intPhiFn = f := by simpa [intPhiProg] using hf
    subst hfEq
    have hebEq : intPhiBlk0 = eb := by simpa [intPhiFn] using heb
    subst hebEq; rfl
  exportArityFi := by
    intro m n a id hexp _ f hf
    have hfEq : intPhiFn = f := by simpa [intPhiProg] using hf
    subst hfEq
    rw [CoreToFullSsa.programLink_exportId] at hexp
    simp [intPhiProg] at hexp
    exact hexp.2.2.1
  externalNoMod := by
    intro f hf n a pc h; cases h
  blocksBound := by
    intro f hf
    have hfEq : intPhiFn = f := by simpa [intPhiProg] using hf
    subst hfEq; simp [intPhiFn]
  instrsBound := by
    intro f hf blk hblk
    have hfEq : intPhiFn = f := by simpa [intPhiProg] using hf
    subst hfEq
    simp [intPhiFn] at hblk
    rcases hblk with rfl | rfl <;> simp [intPhiBlk0, intPhiBlk1]
  valTypesBound := by
    intro f hf
    have hfEq : intPhiFn = f := by simpa [intPhiProg] using hf
    subst hfEq; simp [intPhiFn]
  defsUnique := by
    intro f hf
    have hfEq : intPhiFn = f := by simpa [intPhiProg] using hf
    subst hfEq
    simp [intPhiFn, intPhiBlk0, intPhiBlk1, verifierBlockDefinitions, verifierDestinations]
  defsInBounds := by
    intro f hf v hv
    have hfEq : intPhiFn = f := by simpa [intPhiProg] using hf
    subst hfEq
    simp [intPhiFn, intPhiBlk0, intPhiBlk1, verifierBlockDefinitions, verifierDestinations] at hv ⊢
    rcases hv with rfl | rfl <;> decide
  usesInBounds := by
    intro f hf blk hblk
    have hfEq : intPhiFn = f := by simpa [intPhiProg] using hf
    subst hfEq
    simp [intPhiFn] at hblk
    rcases hblk with rfl | rfl
    · constructor
      · intro ins hins u hu
        simp [intPhiBlk0] at hins; subst hins; simp [allInstrOperands] at hu
      · intro u hu
        simp [intPhiBlk0, allTermOperands] at hu; subst hu; decide
    · constructor
      · intro ins hins; simp [intPhiBlk1] at hins
      · intro u hu
        simp [intPhiBlk1, allTermOperands] at hu; subst hu; decide
  boxReuseDom := by
    intro f hf
    have hfEq : intPhiFn = f := by simpa [intPhiProg] using hf
    subst hfEq
    exact ⟨IntBoxReuseDom.ofNoBoxI64 (by
      intro blk hblk ins hins
      simp [intPhiFn] at hblk
      rcases hblk with rfl | rfl
      · simp [intPhiBlk0] at hins; subst hins; intro _ _ h; cases h
      · simp [intPhiBlk1] at hins)⟩
  noBitOrFix := by
    intro f hf
    have hfEq : intPhiFn = f := by simpa [intPhiProg] using hf
    subst hfEq
    refine ⟨?_, ?_⟩
    · intro eb p heb hp; simp [intPhiFn] at heb; subst heb; simp [intPhiBlk0] at hp
    · intro blk hblk ins hins dsts op args fail heq
      simp [intPhiFn] at hblk
      rcases hblk with rfl | rfl
      · simp [intPhiBlk0] at hins; subst hins; cases heq
      · simp [intPhiBlk1] at hins
  factsInductive := by
    intro f hf
    have hfEq : intPhiFn = f := by simpa [intPhiProg] using hf
    subst hfEq; exact ⟨intPhi_factsInductive⟩
}

/-- **End-to-end zero-callback `ProductionOptStage` instantiation for `opt.unbox.unbox_ints`**,
verified purely in the Lean kernel with 0 `sorry`, 0 `native_decide`, 0 `cbv`. -/
theorem intPhi_productionOptStage (contract : ProgramPassContract) :
    ProductionOptStage contract intPhiSource intPhiTarget :=
  ProductionOptStage.ofUnboxIntsConcrete intPhi_unbox_run intPhi_source_proj intPhi_target_proj intPhi_wf

end BeamcProofs.Opt.Extracted.UnboxScalar
