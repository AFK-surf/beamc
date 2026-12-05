import BeamcProofs.Sim.EndToEnd.OptLowerRtVertical
import BeamcProofs.Opt.Extracted.MergeBlocks

namespace BeamcProofs.Sim.EndToEnd.OptLowerRtVerticalWitness

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec
open BeamcProofs.Opt.Extracted
open SsaToMach.CheckedBlock
open SsaToMach.LowerRtPlacement (CheckedLowering)
open SsaToMach.CycleReductions (localPoints X86BackedgeEmitted A64BackedgeEmitted
  x86_hoisted_backedge a64_hoisted_backedge)
open beamc_core
open SsaToMach.CycleReductions (HoistedBackedge)

private def vec (rows : List α) (fits : rows.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α :=
  alloc.vec.Vec.from rows fits

private def selectBlock : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32],
    .Branch 0#u32 1#u32 (vec []) 2#u32 (vec [])⟩

private def returnBlock (block dst : U32) (value : I64) : ssa.SsaBlock :=
  ⟨block, vec [], vec [.ConstSmall dst value], .Return (vec [dst])⟩

private def loopHeader : ssa.SsaBlock :=
  ⟨3#u32, vec [], vec [.RedsCheck 1#u32], .Jump 4#u32 (vec [])⟩

private def loopLatch : ssa.SsaBlock :=
  ⟨4#u32, vec [], vec [], .Jump 3#u32 (vec [])⟩

private def fixture : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 0#u32, 1#u16, .Boxed, vec [.Bool], vec [.Term],
    vec [selectBlock, returnBlock 1#u32 1#u32 7#i64, returnBlock 2#u32 2#u32 13#i64,
      loopHeader, loopLatch], vec [.Bool, .Term, .Term]⟩

section FixtureExecution

open BeamcCore.LowerRt

-- The two pointer widths share these symbolic rules for the finite fixture.
set_option linter.unusedSimpArgs false

private theorem bindActionCongr {a a' : Result α} (next : α → Result β) (action : a = a') :
    Aeneas.Std.bind a next = Aeneas.Std.bind a' next := congrArg (fun x => Aeneas.Std.bind x next) action

private theorem loopStateCongr (body : α → Result (ControlFlow α β)) {x y : α} (state : x = y) :
    Aeneas.Std.loop body x = Aeneas.Std.loop body y := congrArg (Aeneas.Std.loop body) state

attribute [local congr] bindActionCongr loopStateCongr

private theorem mapOk (f : α → β) (x : α) : f <$> (ok x : Result α) = ok (f x) :=
  map_pure f x

private theorem vecRecordVal (s : Slice α) : (⟨s⟩ : alloc.vec.Vec α).val = s.val := rfl

private theorem scalarRecordVal (bits : BitVec ty.numBits) :
    (⟨bits⟩ : UScalar ty).val = bits.toNat := rfl

private theorem scalarEqIff (x y : UScalar ty) : x = y ↔ x.val = y.val :=
  ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

private theorem scalarAdd (x y : UScalar ty) :
    x + y = UScalar.tryMk ty (x.val + y.val) := rfl

private theorem scalarSub (x y : UScalar ty) :
    x - y = UScalar.sub x y := rfl

private theorem cloneNone (inst : core.clone.Clone α) :
    core.option.Option.Insts.CoreCloneClone.clone inst none = ok none := rfl

open Lean Meta in
simproc_decl closedLoopStep (Aeneas.Std.loop _ _) := fun e => do
  let arg := e.appArg!
  let body := e.appFn!.appArg!
  if arg.hasLooseBVars || body.hasLooseBVars then return .continue
  for id in (collectFVars (collectFVars {} arg) body).fvarIds do
    unless ← isProof (.fvar id) do return .continue
  let proof ← mkAppM ``Aeneas.Std.loop.eq_1 #[body, arg]
  let some (_, _, value) := (← inferType proof).eq? | return .continue
  return .visit { expr := value, proof? := some proof }

open Lean Meta in
simproc_decl concreteBind (Aeneas.Std.bind _ _) := fun e => do
  let next := e.appArg!
  let action := e.appFn!.appArg!
  if action.hasLooseBVars then return .continue
  for id in (collectFVars {} action).fvarIds do
    unless ← isProof (.fvar id) do return .continue
  let reduced ← withTransparency .all <| whnfHeadPred action fun step =>
    return !step.isAppOf ``Aeneas.Std.Result.ok && !step.isAppOf ``Aeneas.Std.bind &&
      !step.isAppOf ``Aeneas.Std.Result.fail && !step.isAppOf ``Aeneas.Std.loop
  unless reduced.isAppOf ``Aeneas.Std.Result.ok do return .continue
  let proof ← mkAppM ``Aeneas.Std.bind_ok #[reduced.appArg!, next]
  let some (_, _, value) := (← inferType proof).eq? | return .continue
  return .visit { expr := value, proof? := some proof }

open Lean Meta in
private def reduceField : Simp.Simproc := fun e => do
  if e.hasLooseBVars then return .continue
  for id in (collectFVars {} e).fvarIds do
    unless ← isProof (.fvar id) do return .continue
  let value ← withTransparency .all (whnf e)
  if value == e then return .continue
  return .visit { expr := value }

simproc_decl blockTerm (ssa.SsaBlock.term _) := reduceField
simproc_decl blockParams (ssa.SsaBlock.params _) := reduceField
simproc_decl blockInstrs (ssa.SsaBlock.instrs _) := reduceField
simproc_decl blockId (ssa.SsaBlock.id _) := reduceField
simproc_decl functionValues (ssa.SsaFunction.val_types _) := reduceField
simproc_decl functionParams (ssa.SsaFunction.param_types _) := reduceField
simproc_decl functionBlocks (ssa.SsaFunction.blocks _) := reduceField

private theorem initCounts :
    alloc.vec.Vec.resize core.clone.CloneU8 (alloc.vec.Vec.new U8) fixture.val_types.len 0#u8 =
      ok (vec [0#u8, 0#u8, 0#u8]) := by
  obtain ⟨out, resized, contents⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.resize_spec core.clone.CloneU8 (alloc.vec.Vec.new U8) fixture.val_types.len 0#u8 rfl)
  have same : out = vec [0#u8, 0#u8, 0#u8] := by
    apply alloc.vec.Vec.ext
    exact contents
  exact same ▸ resized

private theorem cursorSucc (left right : Usize) (value : right.val = left.val + 1)
    (bound : left.val < Usize.max) : left + 1#usize = ok right := by
  obtain ⟨next, advanced, computed⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Usize.add_spec (x := left) (y := 1#usize) (by simp; omega))
  have same : next = right := UScalar.eq_of_val_eq (by simpa [value] using computed)
  exact same ▸ advanced

private theorem next0 : (0#usize : Usize) + 1#usize = ok 1#usize :=
  cursorSucc _ _ rfl (by scalar_tac)

private theorem next1 : (1#usize : Usize) + 1#usize = ok 2#usize :=
  cursorSucc _ _ rfl (by scalar_tac)

private theorem next2 : (2#usize : Usize) + 1#usize = ok 3#usize :=
  cursorSucc _ _ rfl (by scalar_tac)

private theorem next3 : (3#usize : Usize) + 1#usize = ok 4#usize :=
  cursorSucc _ _ rfl (by scalar_tac)

private theorem next4 : (4#usize : Usize) + 1#usize = ok 5#usize :=
  cursorSucc _ _ rfl (by scalar_tac)

private theorem next5 : (5#usize : Usize) + 1#usize = ok 6#usize :=
  cursorSucc _ _ rfl (by scalar_tac)

set_option maxHeartbeats 1600000 in
private theorem fixture_shaped : lower_rt.verify_function_shape fixture = ok (.Ok ()) := by
  unfold lower_rt.verify_function_shape
  rw [show fixture.blocks.is_empty = ok false by rfl, bind_ok]
  simp only [Bool.false_eq_true, ite_false]
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
    fixture.blocks 0#usize = ok selectBlock by rfl, bind_ok]
  simp only [show (selectBlock.params.len != fixture.param_types.len) = false by rfl,
    Bool.false_eq_true, ite_false, initCounts, bind_ok]
  rcases System.Platform.numBits_eq with width | width <;>
    simp (config := {decide := true, maxSteps := 130000}) [concreteBind, closedLoopStep, blockTerm, blockParams, blockInstrs, blockId, functionValues, functionParams, functionBlocks, width, U32.max_eq, vec,
    lower_rt.push_all, lower_rt.push_all_loop, lower_rt.push_all_loop.body,
    lower_rt.val_type, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    ssa.ValType.Insts.CoreCmpPartialEqValType, ssa.ValType.Insts.CoreCmpPartialEqValType.eq,
    lower_rt.check_val,
    lower_rt.check_vals_loop.body,
    lower_rt.check_vals_loop,
    lower_rt.check_vals,
    lower_rt.check_edge,
    lower_rt.verify_block_shape_loop0.body,
    lower_rt.verify_block_shape_loop0,
    lower_rt.verify_block_shape_loop1_loop0.body,
    lower_rt.verify_block_shape_loop1_loop0,
    lower_rt.verify_block_shape_loop1.body,
    lower_rt.verify_block_shape_loop1,
    lower_rt.verify_block_shape_loop2.body,
    lower_rt.verify_block_shape_loop2,
    lower_rt.verify_block_shape,
    lower_rt.verify_function_shape_loop0_loop0.body,
    lower_rt.verify_function_shape_loop0_loop0,
    lower_rt.verify_function_shape_loop0_loop1.body,
    lower_rt.verify_function_shape_loop0_loop1,
    lower_rt.verify_function_shape_loop0.body,
    lower_rt.verify_function_shape_loop0,
    lower_rt.verify_function_shape, next0, next1, next2, next3, next4, next5,
    lower_rt.instr_defs, lower_rt.instr_uses, lower_rt.term_uses,
    core.result.Result.Insts.CoreOpsTry.branch, BeamcProofs.Ssa.cast_usize,
    alloc.vec.Vec.push, Slice.index_usize, Slice.update, Slice.from_val, Slice.len,
    bind_ok, lift,
    alloc.vec.Vec.is_empty, alloc.vec.Vec.index, alloc.vec.Vec.resize, alloc.vec.Vec.len,
    alloc.vec.Vec.from, alloc.vec.Vec.new, alloc.vec.Vec.deref, alloc.vec.Vec.deref_mut,
    ite_true, ite_false, List.length_cons, List.length_nil, List.isEmpty_cons, Bool.false_eq_true]

private theorem encodeFixtureSmall (value : I64) :
    BeamcCore.Opt.abi.encode_small value =
      if value < (-576460752303423488)#i64 then ok none
      else if value > 576460752303423487#i64 then ok none
      else ok (some ⟨(value.bv.signExtend 64 <<< 4) ||| 15#64⟩) := by
  have shift : (1#i64 <<< 59#i32 : Result I64) = ok 576460752303423488#i64 := rfl
  have neg : (-. (576460752303423488#i64) : Result I64) = ok (-576460752303423488)#i64 := rfl
  have sub : (576460752303423488#i64 - 1#i64 : Result I64) = ok 576460752303423487#i64 := rfl
  unfold BeamcCore.Opt.abi.encode_small
  simp (disch := decide) only [shift, neg, sub, bind_ok, BeamcCore.Opt.abi.SMALL_SHIFT,
    BeamcCore.Opt.abi.TAG_SMALL, BeamcProofs.ushl_u_ok, lift]
  rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem fixture_inserted : lower_rt.insert_cycle_reductions fixture = ok fixture := by
  rcases System.Platform.numBits_eq with width | width <;>
    simp (config := {decide := true, maxSteps := 200000}) [
    concreteBind, closedLoopStep, blockTerm, blockParams, blockInstrs, blockId, functionValues,
    functionParams, functionBlocks, width, vec, selectBlock, returnBlock, loopHeader, loopLatch, next0,
    next1, next2, next3, next4, next5, U32.max_eq, U8.max_eq, Usize.max, Usize.numBits, scalarAdd, scalarSub, cloneNone, UScalar.tryMk,
    UScalar.tryMkOpt, UScalar.sub, UScalar.check_bounds, UScalarTy.Usize_numBits_eq,
    UScalar.ofNatCore_val_eq, Result.ofOption,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneBool.clone, core.clone.impls.CloneU8.clone,
    alloc.vec.Vec.len, alloc.vec.Vec.resize, alloc.vec.Vec.with_capacity, alloc.vec.Vec.is_empty,
    alloc.vec.Vec.index, alloc.vec.Vec.index_mut, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.push,
    alloc.vec.Vec.new, alloc.vec.Vec.from, alloc.vec.Vec.deref, alloc.vec.Vec.deref_mut,
    Slice.index_usize, Slice.index_mut_usize, Slice.set, Slice.setAtNat, Slice.update, Slice.len,
    Slice.from_val, UScalar.ofNatCore_val_eq, bind_ok, lift, mapOk, BeamcProofs.Ssa.cast_usize, UScalar.cast_val_eq,
    vecRecordVal, scalarRecordVal, scalarEqIff, List.resize, BitVec.toNat_ofNat,
    core.num.U32.saturating_add, UScalar.saturating_add, core.result.Result.Insts.CoreOpsTry.branch,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    BeamcProofs.Opt.Extracted.MergeBlocks.clone_function,
    BeamcProofs.Opt.Extracted.MergeBlocks.clone_instr, BeamcProofs.Opt.Extracted.MergeBlocks.clone_block,
    BeamcCore.LowerRt.lower_rt.collect_block_edges_loop0.body,
    BeamcCore.LowerRt.lower_rt.collect_block_edges_loop0,
    BeamcCore.LowerRt.lower_rt.collect_block_edges_loop1.body,
    BeamcCore.LowerRt.lower_rt.collect_block_edges_loop1, BeamcCore.LowerRt.lower_rt.collect_block_edges,
    BeamcCore.LowerRt.lower_rt.collect_edges_loop.body, BeamcCore.LowerRt.lower_rt.collect_edges_loop,
    BeamcCore.LowerRt.lower_rt.collect_edges, BeamcCore.LowerRt.lower_rt.block_reds_cost_loop.body,
    BeamcCore.LowerRt.lower_rt.block_reds_cost_loop, BeamcCore.LowerRt.lower_rt.block_reds_cost,
    BeamcCore.LowerRt.lower_rt.hoist_reds_loop.body, BeamcCore.LowerRt.lower_rt.hoist_reds_loop,
    BeamcCore.LowerRt.lower_rt.hoist_reds, BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop0.body,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop0,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop1.body,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop1,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop2.body,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop2,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop3.body,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop3,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop4_loop0.body,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop4_loop0,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop4.body,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop4,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop5.body,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions_loop5,
    BeamcCore.LowerRt.lower_rt.insert_cycle_reductions, BeamcCore.Opt.lower_rt.instr_side_exit,
    BeamcCore.Opt.lower_rt.term_succs_loop.body, BeamcCore.Opt.lower_rt.term_succs_loop,
    BeamcCore.Opt.lower_rt.term_succs] <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem fixture_checked : lower_rt.verify_cycle_reductions fixture = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with width | width <;>
    simp (config := {decide := true, maxSteps := 200000}) [
    concreteBind, closedLoopStep, blockTerm, blockParams, blockInstrs, blockId, functionValues,
    functionParams, functionBlocks, width, vec, selectBlock, returnBlock, loopHeader, loopLatch, next0,
    next1, next2, next3, next4, next5, U32.max_eq, U8.max_eq, Usize.max, Usize.numBits, scalarAdd, scalarSub, cloneNone, UScalar.tryMk,
    UScalar.tryMkOpt, UScalar.sub, UScalar.check_bounds, UScalarTy.Usize_numBits_eq,
    UScalar.ofNatCore_val_eq, Result.ofOption,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneBool.clone, core.clone.impls.CloneU8.clone,
    alloc.vec.Vec.len, alloc.vec.Vec.resize, alloc.vec.Vec.with_capacity, alloc.vec.Vec.is_empty,
    alloc.vec.Vec.index, alloc.vec.Vec.index_mut, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.push,
    alloc.vec.Vec.new, alloc.vec.Vec.from, alloc.vec.Vec.deref, alloc.vec.Vec.deref_mut,
    Slice.index_usize, Slice.index_mut_usize, Slice.set, Slice.setAtNat, Slice.update, Slice.len,
    Slice.from_val, UScalar.ofNatCore_val_eq, bind_ok, lift, mapOk, BeamcProofs.Ssa.cast_usize, UScalar.cast_val_eq,
    vecRecordVal, List.resize,
    core.num.U32.saturating_add, UScalar.saturating_add, core.result.Result.Insts.CoreOpsTry.branch,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    BeamcProofs.Opt.Extracted.MergeBlocks.clone_function,
    BeamcProofs.Opt.Extracted.MergeBlocks.clone_instr, BeamcProofs.Opt.Extracted.MergeBlocks.clone_block,
    BeamcCore.LowerRt.lower_rt.collect_block_edges_loop0.body,
    BeamcCore.LowerRt.lower_rt.collect_block_edges_loop0,
    BeamcCore.LowerRt.lower_rt.collect_block_edges_loop1.body,
    BeamcCore.LowerRt.lower_rt.collect_block_edges_loop1, BeamcCore.LowerRt.lower_rt.collect_block_edges,
    BeamcCore.LowerRt.lower_rt.collect_edges_loop.body, BeamcCore.LowerRt.lower_rt.collect_edges_loop,
    BeamcCore.LowerRt.lower_rt.collect_edges, BeamcCore.LowerRt.lower_rt.first_reds_check_loop.body,
    BeamcCore.LowerRt.lower_rt.first_reds_check_loop, BeamcCore.LowerRt.lower_rt.first_reds_check,
    BeamcCore.LowerRt.lower_rt.checked_first_reds_loop.body,
    BeamcCore.LowerRt.lower_rt.checked_first_reds_loop, BeamcCore.LowerRt.lower_rt.checked_first_reds,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions_loop0.body,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions_loop0,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions_loop1.body,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions_loop1,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions_loop2.body,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions_loop2,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions_loop3.body,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions_loop3,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions_loop4_loop0.body,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions_loop4_loop0,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions_loop4.body,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions_loop4,
    BeamcCore.LowerRt.lower_rt.verify_cycle_reductions, BeamcCore.Opt.lower_rt.instr_side_exit,
    BeamcCore.Opt.lower_rt.term_succs_loop.body, BeamcCore.Opt.lower_rt.term_succs_loop,
    BeamcCore.Opt.lower_rt.term_succs]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem fixture_rebuilt : SsaToMach.LowerRtPlacement.rebuildHeapChecks fixture = ok (.Ok fixture) := by
  rcases System.Platform.numBits_eq with width | width <;>
    simp (config := {decide := true, maxSteps := 200000}) [
    concreteBind, closedLoopStep, blockTerm, blockParams, blockInstrs, blockId, functionValues,
    functionParams, functionBlocks, width, vec, selectBlock, returnBlock, loopHeader, loopLatch, next0,
    next1, next2, next3, next4, next5, U32.max_eq, U8.max_eq, Usize.max, Usize.numBits, scalarAdd, scalarSub, cloneNone, UScalar.tryMk,
    UScalar.tryMkOpt, UScalar.sub, UScalar.check_bounds, UScalarTy.Usize_numBits_eq,
    UScalar.ofNatCore_val_eq, Result.ofOption,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneBool.clone, core.clone.impls.CloneU8.clone,
    alloc.vec.Vec.len, alloc.vec.Vec.resize, alloc.vec.Vec.with_capacity, alloc.vec.Vec.is_empty,
    alloc.vec.Vec.index, alloc.vec.Vec.index_mut, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.push,
    alloc.vec.Vec.new, alloc.vec.Vec.from, alloc.vec.Vec.deref, alloc.vec.Vec.deref_mut,
    Slice.index_usize, Slice.index_mut_usize, Slice.set, Slice.setAtNat, Slice.update, Slice.len,
    Slice.from_val, UScalar.ofNatCore_val_eq, bind_ok, lift, mapOk, BeamcProofs.Ssa.cast_usize, UScalar.cast_val_eq,
    vecRecordVal, List.resize, BeamcCore.Opt.lower_rt.val_type,
    BeamcCore.Opt.lower_rt.mark_bs_start, encodeFixtureSmall,
    core.num.U32.saturating_add, UScalar.saturating_add, core.result.Result.Insts.CoreOpsTry.branch,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    BeamcProofs.Opt.Extracted.MergeBlocks.clone_function,
    BeamcProofs.Opt.Extracted.MergeBlocks.clone_instr, BeamcProofs.Opt.Extracted.MergeBlocks.clone_block,
    SsaToMach.LowerRtPlacement.rebuildHeapChecks, BeamcCore.LowerRt.lower_rt.MAX_HEAP_CHECK_WORDS,
    BeamcCore.LowerRt.lower_rt.term_immediate, BeamcCore.LowerRt.lower_rt.term_eq_is_pure,
    BeamcCore.LowerRt.lower_rt.prim_class, BeamcCore.LowerRt.lower_rt.instr_safepoint_count_w,
    BeamcCore.LowerRt.lower_rt.instr_is_safepoint_w, BeamcCore.LowerRt.lower_rt.alloc_words,
    BeamcCore.LowerRt.lower_rt.rebuild_heap_block_loop.body,
    BeamcCore.LowerRt.lower_rt.rebuild_heap_block_loop, BeamcCore.LowerRt.lower_rt.rebuild_heap_block,
    BeamcCore.LowerRt.lower_rt.rebuild_heap_checks_w_loop.body,
    BeamcCore.LowerRt.lower_rt.rebuild_heap_checks_w_loop,
    BeamcCore.LowerRt.lower_rt.rebuild_heap_checks_w,
    BeamcCore.Opt.lower_rt.const_table_loop0_loop0.body, BeamcCore.Opt.lower_rt.const_table_loop0_loop0,
    BeamcCore.Opt.lower_rt.const_table_loop0.body, BeamcCore.Opt.lower_rt.const_table_loop0,
    BeamcCore.Opt.lower_rt.const_table, BeamcCore.Opt.lower_rt.BsWebs.empty,
    BeamcCore.Opt.lower_rt.bs_webs_impl, BeamcCore.Opt.lower_rt.bs_webs_impl_loop0.body, BeamcCore.Opt.lower_rt.bs_webs_impl_loop0_loop0.body,
    BeamcCore.Opt.lower_rt.bs_webs_impl_loop0_loop0, BeamcCore.Opt.lower_rt.bs_webs_impl_loop0,
    BeamcCore.Opt.lower_rt.bs_webs] <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem fixture_floated : lower_rt.elide_float_checks fixture = ok fixture := by
  rcases System.Platform.numBits_eq with width | width <;>
    simp (config := {decide := true, maxSteps := 200000}) [
    concreteBind, closedLoopStep, blockTerm, blockParams, blockInstrs, blockId, functionValues,
    functionParams, functionBlocks, width, vec, selectBlock, returnBlock, loopHeader, loopLatch, next0,
    next1, next2, next3, next4, next5, U32.max_eq, U8.max_eq, Usize.max, Usize.numBits, scalarAdd, scalarSub, cloneNone, UScalar.tryMk,
    UScalar.tryMkOpt, UScalar.sub, UScalar.check_bounds, UScalarTy.Usize_numBits_eq,
    UScalar.ofNatCore_val_eq, Result.ofOption,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneBool.clone, core.clone.impls.CloneU8.clone,
    alloc.vec.Vec.len, alloc.vec.Vec.resize, alloc.vec.Vec.with_capacity, alloc.vec.Vec.is_empty,
    alloc.vec.Vec.index, alloc.vec.Vec.index_mut, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.push,
    alloc.vec.Vec.new, alloc.vec.Vec.from, alloc.vec.Vec.deref, alloc.vec.Vec.deref_mut,
    Slice.index_usize, Slice.index_mut_usize, Slice.set, Slice.setAtNat, Slice.update, Slice.len,
    Slice.from_val, UScalar.ofNatCore_val_eq, bind_ok, lift, mapOk, BeamcProofs.Ssa.cast_usize, UScalar.cast_val_eq,
    vecRecordVal, List.resize,
    core.num.U32.saturating_add, UScalar.saturating_add, core.result.Result.Insts.CoreOpsTry.branch,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    BeamcProofs.Opt.Extracted.MergeBlocks.clone_function,
    BeamcProofs.Opt.Extracted.MergeBlocks.clone_instr, BeamcProofs.Opt.Extracted.MergeBlocks.clone_block,
    BeamcCore.LowerRt.lower_rt.float_badarith_only, BeamcCore.LowerRt.lower_rt.float_check_transparent,
    BeamcCore.LowerRt.lower_rt.val_in_loop.body, BeamcCore.LowerRt.lower_rt.val_in_loop,
    BeamcCore.LowerRt.lower_rt.val_in, BeamcCore.LowerRt.lower_rt.elide_float_checks_block,
    BeamcCore.LowerRt.lower_rt.elide_float_checks_block_loop0,
    BeamcCore.LowerRt.lower_rt.elide_float_checks_block_loop0.body,
    BeamcCore.LowerRt.lower_rt.elide_float_checks_block_loop0_loop0,
    BeamcCore.LowerRt.lower_rt.elide_float_checks_block_loop0_loop0.body,
    BeamcCore.LowerRt.lower_rt.elide_float_checks_loop.body,
    BeamcCore.LowerRt.lower_rt.elide_float_checks_loop, BeamcCore.LowerRt.lower_rt.elide_float_checks] <;> rfl

end FixtureExecution

private theorem fixture_small_pool :
    BeamcCore.LowerRt.lower_rt.literal_placement.has_large_pool fixture = ok false := by
  simp only [BeamcCore.LowerRt.lower_rt.literal_placement.has_large_pool,
    show fixture.blocks.len < 32#usize by decide, ite_true]

/-- Project the production planner's small-pool branch. Large pools require
the full move analysis. -/
private def smallLiteralPlan (f : ssa.SsaFunction) :
    Result (Option (Slice (Usize × Usize × U32 × U32) × Slice Bool)) := do
  let large ← BeamcCore.LowerRt.lower_rt.literal_placement.has_large_pool f
  if large then ok none
  else ok (some ((alloc.vec.Vec.new _).deref, (alloc.vec.Vec.new _).deref))

private theorem fixture_literal_placement :
    ∃ moves moved, smallLiteralPlan fixture = ok (some (moves, moved)) ∧
      BeamcCore.LowerRt.lower_rt.literal_placement.apply_moves fixture moves moved = ok fixture := by
  have plan : smallLiteralPlan fixture = ok (some ((alloc.vec.Vec.new _).deref,
      (alloc.vec.Vec.new _).deref)) := by
    simp only [smallLiteralPlan, fixture_small_pool, bind_ok, Bool.false_eq_true, ite_false]
  refine ⟨_, _, plan, ?_⟩
  simp only [BeamcCore.LowerRt.lower_rt.literal_placement.apply_moves,
    show core.slice.Slice.is_empty (alloc.vec.Vec.new (Usize × Usize × U32 × U32)).deref =
      ok true by rfl, bind_ok, ite_true]

/-- Shape validation, reduction insertion, both cycle checks, heap rebuilding,
floating-point check elimination and the small literal pool all preserve this
function's checked form. -/
theorem fixture_checked_lowering : CheckedLowering fixture fixture fixture fixture fixture := by
  obtain ⟨moves, moved, _, written⟩ := fixture_literal_placement
  exact ⟨fixture_shaped, fixture_inserted, fixture_checked, fixture_rebuilt, fixture_floated,
    ⟨moves, moved, written⟩, fixture_checked⟩

private def coreProgram : ssa.SsaProgram :=
  ⟨vec [], vec [fixture], vec [], vec [], vec [], vec []⟩

private def external : FullMachine.Exports := fun _ _ _ => .undefined

private def fullProgram : FullSsa.Program :=
  let code : Array FullSsa.Block := #[
      .control (.checkReductions 1), .control (.condBr (.param 1) ⟨2, []⟩ ⟨4, []⟩),
      .prim ((SsaToMach.CheckedReturn.IntExpr.constSmall 7).block 2), .control (.retMany [.param 3]),
      .prim ((SsaToMach.CheckedReturn.IntExpr.constSmall 13).block 3), .control (.retMany [.param 4]),
      .control (.checkReductions 1), .control (.condBr (.constant (.bool true)) ⟨8, []⟩ ⟨8, []⟩),
      .control (.condBr (.constant (.bool true)) ⟨6, []⟩ ⟨6, []⟩)
    ]
  { blocks := fun m => ([(0, code)].lookup m).getD #[]
    atomTable := []
    funs := (CoreToFullSsa.programLink coreProgram).funs
    exports := external }

private theorem projected : CoreToFullSsa.program coreProgram external = some fullProgram := rfl

private def entry (process : Process World) : FullMachine.State World :=
  FullMachine.State.initial ⟨0, 0⟩ process [.bool true]

private theorem placed (runtime : Runtime World) (process : Process World) :
    PlacedEntry runtime coreProgram 0#usize fixture external fullProgram fullProgram
      (entry process) (entry process) 0 0 where
  optimizedProgram := projected
  loweredProgram := projected
  functionAt := List.mem_cons_self ..
  blockInFunction := by decide
  entryAt := rfl
  finite := by
    intro linked translated
    have same := Option.some.inj (projected.symm.trans translated)
    subst linked
    exact fun _ trace => trace

private def body (runtime : Runtime World) (process : Process World) : SiteBody fullProgram runtime (entry process) where
  cost := 1#u32
  positive := by decide
  condition := .param 1
  yes := 2
  no := 4
  yesForward := by change 1 < 2; decide
  noForward := by change 1 < 4; decide
  branch := rfl
  yesReturn :=
    { expr := .constSmall 7, slot := 2, fits := by decide, body := rfl, terminal := .inr rfl, outermost := rfl }
  noReturn :=
    { expr := .constSmall 13, slot := 3, fits := by decide, body := rfl, terminal := .inr rfl, outermost := rfl }

private theorem hoisted : Nonempty (HoistedBackedge fixture 1#u32) := by
  let input := { loopHeader with instrs := vec [] }
  obtain ⟨out, placed, contents⟩ := SsaToMach.LowerRtPlacement.hoist_reds_rows input 1#u32
    (by change 0 < Usize.max; scalar_tac)
  have same : out = loopHeader.instrs := by
    apply alloc.vec.Vec.ext
    rw [contents]
    rfl
  rw [same] at placed
  exact ⟨⟨3#u32, 4#u32, by decide, by decide, by decide, input, placed, rfl, rfl, rfl, rfl⟩⟩

/-- The linked function contains a concrete conditional return and a
two-block hoisted backedge. -/
theorem site_and_backedge (runtime : Runtime World) (process : Process World) :
    Nonempty (Site fullProgram runtime (entry process)) ∧ Nonempty (HoistedBackedge fixture 1#u32) :=
  ⟨⟨(placed runtime process).site (by decide) (body runtime process) rfl⟩, hoisted⟩

private def runtime : Runtime Unit where
  atoms := ⟨1, 2⟩
  tryClauseAtom := 3
  exceptionExitAtom := 4
  infinityAtom := 5
  timeoutValueAtom := 6
  allAtom := 7
  invokeBif := fun world _ => (.returned .nil, world)
  send := fun world _ _ value => (.returned value, world)
  wait := fun world _ _ => (.blocked, world)

private def process : Process Unit := ⟨⟨0, 0, 1, 0⟩, 0, #[], {}, ()⟩

private def placement : SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ loc := match loc with
    | .gpr n => some n
    | _ => none
  recover _ _ := rfl

private def machine : MState :=
  { pc := 0, regs := fun reg => if reg = 1 then boolWord true else 0, flags := none }

private def selectedSite : Site fullProgram runtime (entry process) :=
  (placed runtime process).site (by decide) (body runtime process) rfl

private def coldX86 : X86Flags := ⟨none, none, false, none, none⟩
private def coldA64 : NZCV := ⟨false, false, false, false⟩

/-- The same checked function supplies the linked return site and the
backedge rank used by both emitting backends. -/
theorem fixture_native :
    CheckedLowering fixture fixture fixture fixture fixture ∧
    PlacedEntry runtime coreProgram 0#usize fixture external fullProgram fullProgram
      (entry process) (entry process) 0 0 ∧
    Nonempty (Site fullProgram runtime (entry process)) ∧
    Nonempty (HoistedBackedge fixture 1#u32) ∧
    (∃ out e address,
      ∃ quiet : QuietLayout (x86RedsBackend e.buf.val) (selectedSite.byteCosts address) (address 0) 8,
        encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩
            (selectedSite.ops 14#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
        out.bad = false ∧ address 16 = e.buf.val.length ∧
        selectedSite.Refines placement true (x86LTS e.buf.val) (x86RedsBackend e.buf.val)
          (x86Reload (fun _ => 0) coldX86 StackWindow.empty) (fun cpu => cpu.r 0) address
          (x86Init address machine) ∧
        SiteQuietBounds (x86LTS e.buf.val) (x86RedsBackend e.buf.val)
          (selectedSite.byteCosts address) quiet.inside (address 3) 5 7) ∧
    (∃ out e address,
      ∃ quiet : QuietLayout (a64RedsBackend e.buf.val) (selectedSite.byteCosts address) (address 0) 11,
        encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩
            (selectedSite.ops 27#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
        out.bad = false ∧ address 16 = e.buf.val.length ∧
        selectedSite.Refines placement true (a64LTS e.buf.val) (a64RedsBackend e.buf.val)
          (a64Reload (fun _ => 0) coldA64 StackWindow.empty) (fun cpu => cpu.x 0) address
          (a64Init address machine) ∧
        SiteQuietBounds (a64LTS e.buf.val) (a64RedsBackend e.buf.val)
          (selectedSite.byteCosts address) quiet.inside (address 3) 8 10) ∧
    X86BackedgeEmitted fixture 1#u32 ∧ A64BackedgeEmitted fixture 1#u32 := by
  obtain ⟨rank⟩ := fixture_checked_lowering.certificate (localPoints fixture) (fun _ _ edge => edge) (fun _ charge => charge)
  obtain ⟨region⟩ := hoisted
  obtain ⟨xo, xe, xa, xquiet, xemit, xok, xend, xrefines, _, _, _, xbounds⟩ :=
    selectedSite.x86_with_preemption placement machine true (fun _ => 0) coldX86 StackWindow.empty
      rfl rfl rfl rfl rfl
  obtain ⟨ao, ae, aa, aquiet, aemit, aok, aend, arefines, _, _, _, abounds⟩ :=
    selectedSite.a64_with_preemption placement machine true (fun _ => 0) coldA64 StackWindow.empty
      rfl rfl rfl rfl rfl
  exact ⟨fixture_checked_lowering, placed runtime process, ⟨selectedSite⟩, ⟨region⟩,
    ⟨xo, xe, xa, xquiet, xemit, xok, xend, xrefines, xbounds⟩,
    ⟨ao, ae, aa, aquiet, aemit, aok, aend, arefines, abounds⟩,
    x86_hoisted_backedge region rank, a64_hoisted_backedge region rank⟩

end BeamcProofs.Sim.EndToEnd.OptLowerRtVerticalWitness
