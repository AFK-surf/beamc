import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.EndToEnd.LiftCanonicalExactSelectMach

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Mach.SelectRefinement (AlignedBlock SelectedBlock select_block_success)
open BeamcProofs.Sim (IsGpr LabelAt)
open BeamcProofs.Ssa (bind_eq_ok)
open private directIntegerArm_labels from BeamcProofs.Sim.EndToEnd.LiftExactSelectMach
open private materialize_moves_empty from BeamcProofs.Mach.SelectEdges

theorem select_error_residual (error : BeamcCore.Opt.CompileError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame BeamcCore.Opt.CompileError) (.Err error) = ok (.Err error) := by
  change Std.bind (ok error) _ = _
  rw [bind_ok]

/-- The actual prelude and instruction-loop results before a block's
terminator. The instruction index is then set by the production selector. -/
structure BlockTerminatorInput (start : mach.Sel) (index : Usize) (block : ssa.SsaBlock) where
  fused : Usize
  bound : Option (U32 × U64)
  prelude : mach.Sel
  inputs : mach.SelectionInputs
  entry : mach.SelectionState
  afterInstructions : mach.SelectionState
  term : mach.Sel
  fusedAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) start.plan.fused index =
    ok fused
  boundAt : mach.entry_bs_bound { start with cur_b := index } index = ok bound
  prepared : if start.compact_cold then
      prelude = { start with cur_b := index, bs_bound := bound, heap_context := none }
    else mach.byte_scan.select { start with cur_b := index, bs_bound := bound, heap_context := none } index =
      ok (.Ok (), prelude)
  parts : mach.Sel.into_parts prelude = ok (inputs, entry)
  instructions : mach.select_block_instructions inputs.prog inputs.f inputs.nothrow entry
    block.instrs.deref fused = ok (afterInstructions, .Ok ())
  assembled : mach.Sel.from_parts inputs afterInstructions = ok term

def BlockTerminatorInput.before {start : mach.Sel} {index : Usize} {block : ssa.SsaBlock}
    (input : BlockTerminatorInput start index block) : mach.Sel :=
  { input.term with cur_k := block.instrs.len }

/-- Recover the terminator states from the successful production block
selector recorded by ordered emission. -/
theorem selected_block_terminator {f : ssa.SsaFunction} {index : Usize}
    (row : SelectedBlock f index) :
    ∃ (input : BlockTerminatorInput row.entry index row.block) (output : mach.Sel),
      mach.sel_term input.before row.block.term = ok (.Ok (), output) ∧
      mach.Sel.into_state output = ok row.after := by
  obtain ⟨fused, bound, prelude, inputs, entry, mid, before, output,
    fusedAt, boundAt, prepared, parts, instructions, assembled, run, result⟩ :=
    select_block_success row.run
  exact ⟨⟨fused, bound, prelude, inputs, entry, mid, before, fusedAt, boundAt, prepared,
    parts, instructions, assembled⟩, output, run, result⟩

/-- A checked linear register-key path at the recovered selector input.
The immediate table is the ordered table used by the production emitter. -/
structure LinearExactOperands (before : mach.Sel) (f : ssa.SsaFunction) (index : Usize)
    (selector : ssa.ValId) (cases : alloc.vec.Vec ssa.SwitchCase)
    (fallback : U32) (args : alloc.vec.Vec ssa.ValId) where
  key : U8
  arms : List (I32 × U32)
  function : before.f = f
  blockAt : before.cur_b = index
  hot : before.in_cold = false
  tagged : mach.vtype before selector = ok .Term
  loaded : mach.get before selector before.ri.s1 = ok (.Ok key, before)
  linearPath : mach.switch_opt.select before key .Exact cases.deref fallback args.deref =
    ok (.Ok false, before)
  ordered : List.Forall₂ DirectIntegerArm cases.val arms
  gpr : IsGpr key

private theorem parallel_move_empty_result {ops out : alloc.vec.Vec mach.MachOp}
    {regs : mach.MoveRegs} {srcs dsts : Slice mach.MLoc} (empty : srcs.len = 0#usize)
    (run : mach.parallel_move_into ops regs srcs dsts = ok out) : out = ops := by
  have init : ∀ src done remaining,
      mach.parallel_move_into_loop0 srcs dsts 0#usize src done remaining 0#usize =
        ok (src, done, remaining) := by
    intro src done remaining
    unfold mach.parallel_move_into_loop0
    rw [loop.eq_1]
    simp only [mach.parallel_move_into_loop0.body, lt_irrefl, ite_false, bind_ok]
  have extra : ∀ src done remaining,
      mach.parallel_move_into_loop1 ops regs dsts 0#usize src done remaining 0#usize =
        ok (ops, done, remaining) := by
    intro src done remaining
    unfold mach.parallel_move_into_loop1
    rw [loop.eq_1]
    simp only [mach.parallel_move_into_loop1.body, lt_irrefl, ite_false, bind_ok]
  have queue : ∀ src done remaining deferred,
      mach.parallel_move_into_loop2 0#usize src done remaining 0#usize deferred =
        ok (done, remaining, deferred) := by
    intro src done remaining deferred
    unfold mach.parallel_move_into_loop2
    rw [loop.eq_1]
    simp only [mach.parallel_move_into_loop2.body, lt_irrefl, ite_false, bind_ok]
  have blockers : ∀ src done counts,
      mach.parallel_move_into_loop3 dsts 0#usize src done counts 0#usize = ok counts := by
    intro src done counts
    unfold mach.parallel_move_into_loop3
    rw [loop.eq_1]
    simp only [mach.parallel_move_into_loop3.body, lt_irrefl, ite_false, bind_ok]
  have copy : ∀ src done counts,
      mach.parallel_move_into_loop4 ops regs.sp regs.ctx regs.s0 regs.s1 dsts 0#usize
        src done 0#i32 regs.s1 counts = ok (ops, src) := by
    intro src done counts
    unfold mach.parallel_move_into_loop4
    rw [loop.eq_1]
    simp only [mach.parallel_move_into_loop4.body, gt_iff_lt, lt_irrefl, ite_false, bind_ok]
  have finish : ∀ src,
      mach.parallel_move_into_loop5 ops regs.sp regs.ctx regs.s0 regs.s1 dsts src
        (alloc.vec.Vec.new Usize) 0#usize = ok ops := by
    intro src
    unfold mach.parallel_move_into_loop5
    rw [loop.eq_1]
    have stop : ¬ (0#usize : Usize) < (alloc.vec.Vec.new Usize).len := lt_irrefl _
    simp only [mach.parallel_move_into_loop5.body, stop, ite_false, bind_ok]
  simp only [mach.parallel_move_into, empty, init, extra, queue, bind_ok] at run
  obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp run
  simp only [blockers, copy, bind_ok] at rest
  change mach.parallel_move_into_loop5 ops regs.sp regs.ctx regs.s0 regs.s1 dsts _
    (alloc.vec.Vec.new Usize) 0#usize = _ at rest
  rw [finish] at rest
  exact (ok_injective rest).symm

private theorem move_vals_empty_result {ops out : alloc.vec.Vec mach.MachOp}
    {regs : mach.MoveRegs} {locs consts skip args dests} (empty : args.len = 0#usize)
    (run : mach.move_vals_into ops regs locs consts skip args dests = ok (.Ok (), out)) :
    out = ops := by
  unfold mach.move_vals_into at run
  simp only [empty, mach.move_vals_into_loop] at run
  rw [loop.eq_1] at run
  simp only [mach.move_vals_into_loop.body, empty, lt_irrefl, ite_false, bind_ok] at run
  obtain ⟨copies, copyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [materialize_moves_empty, bind_ok] at run
  have same := (Prod.mk.inj (ok_injective run)).2
  exact same.symm.trans (parallel_move_empty_result rfl copyRun)

/-- The default edge moves no locations when the production switch has
no arguments. Recover the unchanged selector from its successful run. -/
theorem empty_edge_moves_result {before after : mach.Sel} {dest : ssa.BlockId}
    {args : Slice ssa.ValId} (empty : args.len = 0#usize)
    (run : mach.edge_moves before dest args = ok (.Ok (), after)) :
    after = before := by
  unfold mach.edge_moves at run
  obtain ⟨result, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err failure =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    change Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame BeamcCore.Opt.CompileError) (.Err failure)) _ = _ at run
    rw [select_error_residual, bind_ok] at run
    cases ok_injective run
  | Ok dests =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    change mach.move_vals before args dests.deref = _ at run
    unfold mach.move_vals at run
    obtain ⟨regs, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run <;>
      obtain ⟨⟨status, ops⟩, writes, run⟩ := (bind_eq_ok _ _ _).mp run <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective run) <;>
      rw [move_vals_empty_result empty writes]

private theorem linear_switch_comparisons {s output : mach.Sel} {selector : ssa.ValId}
    {cases : alloc.vec.Vec ssa.SwitchCase} {fallback : U32} {args : alloc.vec.Vec ssa.ValId}
    {key : U8} (term : mach.vtype s selector = ok .Term)
    (loaded : mach.get s selector s.ri.s1 = ok (.Ok key, s))
    (linear : mach.switch_opt.select s key .Exact cases.deref fallback args.deref =
      ok (.Ok false, s))
    (run : mach.sel_term s (.Switch selector .Exact cases fallback args) = ok (.Ok (), output)) :
    ∃ compared moved, mach.switch_opt.emit_linear_cases s .Exact key s.ri.s0 cases.deref =
      ok (.Ok (), compared) ∧ mach.edge_moves compared fallback args.deref = ok (.Ok (), moved) := by
  have typed : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .Term .Term = ok true := by
    unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq
    simp
  have required : mach.require true (toStr "switch on non-Term") = ok (.Ok ()) := rfl
  have notTuple : ssa.SwitchKind.Insts.CoreCmpPartialEqSwitchKind.eq .Exact .TupleArity =
      ok false := by
    simp [ssa.SwitchKind.Insts.CoreCmpPartialEqSwitchKind.eq, read_discriminant,
      BeamcCore.Opt.ssa.SwitchKind.read_discriminant]
  simp only [mach.sel_term, mach.sel_switch, term, typed, required,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, loaded] at run
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue key)) _ = _ at run
  rw [bind_ok] at run
  change Std.bind (ssa.SwitchKind.Insts.CoreCmpPartialEqSwitchKind.eq .Exact .TupleArity) _ = _ at run
  rw [notTuple, bind_ok] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  change Std.bind (ok (key, s)) _ = _ at run
  rw [bind_ok] at run
  change Std.bind (mach.switch_opt.select s key .Exact cases.deref fallback args.deref)
    _ = _ at run
  rw [linear, bind_ok] at run
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue false)) _ = _ at run
  rw [bind_ok] at run
  change Std.bind (mach.switch_opt.emit_linear_cases s .Exact key s.ri.s0 cases.deref) _ = _ at run
  obtain ⟨⟨status, compared⟩, comparedAt, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Ok result =>
    cases result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run
    rw [bind_ok] at run
    obtain ⟨⟨status, moved⟩, moves, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Ok result =>
      cases result
      exact ⟨compared, moved, comparedAt, moves⟩
    | Err error =>
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
        (core.result.Result.Err error))) _ = _ at run
      rw [bind_ok] at run
      change Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame BeamcCore.Opt.CompileError) (.Err error)) _ = _ at run
      rw [select_error_residual, bind_ok] at run
      cases ok_injective run
  | Err error =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
      (core.result.Result.Err error))) _ = _ at run
    rw [bind_ok] at run
    change Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame BeamcCore.Opt.CompileError) (.Err error)) _ = _ at run
    rw [select_error_residual, bind_ok] at run
    cases ok_injective run

/-- Build a linked switch selection from the aligned production row.
Consumers check the linear operand conditions at the recovered selector
input; the before, compared and output states come from the successful run. -/
theorem LinearExactSelection.of_aligned_block
    {start emitted : mach.Sel} {live : lower_rt.Liveness} {offsets : Slice U32} {points index : Usize}
    {f : ssa.SsaFunction} {row : Nat} {block : ssa.SsaBlock}
    {selector : ssa.ValId} {cases : alloc.vec.Vec ssa.SwitchCase} {fallback : U32}
    {args : alloc.vec.Vec ssa.ValId}
    {checked : mach.Sel → U8 → Prop}
    (run : mach.select_function_blocks start live offsets points = ok (.Ok emitted))
    (function : start.f = f) (aligned : AlignedBlock f emitted.ops.val index)
    (atIndex : index.val = row) (sameBlock : aligned.selected.block = block)
    (control : aligned.selected.block.term = .Switch selector .Exact cases fallback args)
    (emptyDefault : args.deref.len = 0#usize)
    (operands : ∀ input : BlockTerminatorInput aligned.selected.entry index aligned.selected.block,
      ∃ path : LinearExactOperands input.before f index selector cases fallback args,
        checked input.before path.key)
    (labels : ∀ label, label = fallback ∨ label ∈ cases.val.map ssa.SwitchCase.target →
      ∃ pc, LabelAt emitted.ops.val label pc) :
    ∃ (input : BlockTerminatorInput aligned.selected.entry index aligned.selected.block)
      (path : LinearExactOperands input.before f index selector cases fallback args)
      (selection : LinearExactSelection f row block selector cases fallback args),
      selection.emitted = emitted ∧ selection.functionInput = start ∧
        selection.before = input.before ∧ selection.key = path.key ∧
        checked selection.before selection.key := by
  obtain ⟨input, output, selected, outputAt⟩ := selected_block_terminator aligned.selected
  obtain ⟨path, checkedPath⟩ := operands input
  rw [control] at selected
  obtain ⟨compared, moved, emittedCases, moves⟩ :=
    linear_switch_comparisons path.tagged path.loaded path.linearPath selected
  have same := empty_edge_moves_result emptyDefault moves
  subst moved
  refine ⟨input, path, {
    functionInput := start
    emitted := emitted
    liveness := live
    safepointOffsets := offsets
    safepoints := points
    emittedBlocks := run
    function := function
    index := index
    aligned := aligned
    blockIndex := atIndex
    sourceBlock := sameBlock
    before := input.before
    compared := compared
    output := output
    key := path.key
    arms := path.arms
    selectorFunction := path.function
    position := ⟨path.blockAt, by rw [← sameBlock]; rfl⟩
    hot := path.hot
    tagged := path.tagged
    loaded := path.loaded
    linearPath := path.linearPath
    comparedCases := emittedCases
    defaultMoves := moves
    selected := selected
    blockOutput := outputAt
    ordered := path.ordered
    keyRegister := path.gpr
    targets := ?_ }, rfl, rfl, rfl, rfl, checkedPath⟩
  rw [directIntegerArm_labels path.ordered] at labels
  exact labels

end BeamcProofs.Sim.EndToEnd
