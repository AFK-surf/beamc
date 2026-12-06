import BeamcProofs.Mach.SelectBranch
import BeamcProofs.Sim.SsaToMach.MachLowerParallel

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState MachStep LabelAt machLTS)
open BeamcProofs.Sim.SsaToMach.MachLowerMoves
open BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects
open BeamcProofs.Sim.SsaToMach.MachLowerMoveValues (BatchLayout)
open BeamcProofs.Sim.SsaToMach.MachLowerParallel (SimultaneousMove parallel_move_into_sound)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Ssa (bind_eq_ok)

private theorem materialize_moves_empty (ops : alloc.vec.Vec mach.MachOp) (regs : mach.MoveRegs) :
    mach.materialize_moves ops regs (alloc.vec.Vec.new mach.MLoc).deref
      (alloc.vec.Vec.new U64).deref = ok ops := by
  unfold mach.materialize_moves mach.materialize_moves_loop
  rw [loop.eq_1]
  have stop : ¬ (0#usize : Usize) < (alloc.vec.Vec.new U64).deref.len := by
    change ¬ (0#usize : Usize) < 0#usize
    exact lt_irrefl _
  simp only [mach.materialize_moves_loop.body, stop, ite_false, bind_ok]

/-- The production scan of a materialized edge passes its collected rows to the checked mover. -/
structure MaterializedEdge (s : mach.Sel) (target : ssa.BlockId) (args : Slice ssa.ValId)
    (regs : mach.MoveRegs) (srcs dsts : alloc.vec.Vec mach.MLoc) : Prop where
  registers : mach.MoveRegs.new s.ri = ok regs
  rows : ∃ destinations, mach.edge_destinations s.f s.locs.deref target args = ok (.Ok destinations) ∧
    mach.move_vals_into_loop s.locs.deref s.plan.consts.deref s.plan.skip_def.deref args destinations.deref
      (alloc.vec.Vec.with_capacity mach.MLoc args.len)
      (alloc.vec.Vec.with_capacity mach.MLoc args.len)
      (alloc.vec.Vec.new U64) (alloc.vec.Vec.new mach.MLoc) 0#usize =
      ok (srcs, dsts, alloc.vec.Vec.new U64, alloc.vec.Vec.new mach.MLoc, none)

/-- A materialized hot parameter edge performs simultaneous assignment before its jump. -/
theorem edge_moves_hot_parallel
    {s moved : mach.Sel} {target : ssa.BlockId} {args : Slice ssa.ValId}
    {regs : mach.MoveRegs} {srcs dsts : alloc.vec.Vec mach.MLoc}
    {base : MoveBases} {m : MState}
    (edge : MaterializedEdge s target args regs srcs dsts)
    (hot : s.in_cold = false)
    (layout : BatchLayout regs base srcs.val dsts.val)
    (bases : MoveBaseAgreement regs base m)
    (run : mach.edge_moves s target args = ok (.Ok (), moved)) :
    SimultaneousMove regs base srcs.val dsts.val m s.ops moved.ops ∧
      moved.in_cold = false ∧ Extends (emission s) (emission moved) := by
  obtain ⟨regsEq, destinations, destRun, rowRun⟩ := edge
  simp only [mach.edge_moves, destRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
  simp only [mach.move_vals, regsEq, hot, Bool.false_eq_true, ite_false, bind_ok] at run
  obtain ⟨⟨result, ops⟩, lowered, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  simp only [mach.move_vals_into, rowRun, bind_ok] at lowered
  change Std.bind (mach.parallel_move_into s.ops regs srcs.deref dsts.deref) _ = _ at lowered
  obtain ⟨copyOps, copyRun, lowered⟩ := (bind_eq_ok _ _ _).mp lowered
  rw [materialize_moves_empty, bind_ok] at lowered
  cases Result.ok_injective lowered
  have movedRows : SimultaneousMove regs base srcs.val dsts.val m s.ops ops := by
    simpa only [BeamcProofs.Ssa.deref_val] using parallel_move_into_sound
      (srcs := srcs.deref) (dsts := dsts.deref)
      (by simpa only [BeamcProofs.Ssa.deref_val] using layout) bases copyRun
  obtain ⟨suffix, rows, _⟩ := movedRows.suffix
  exact ⟨movedRows, rfl, ⟨⟨suffix, rows⟩, ⟨[], by simp [emission]⟩, Nat.le_refl _⟩⟩

/-- The copies on a parameterized hot jump execute on the emitted stream before the target is entered. -/
theorem sel_term_jump_parallel_step
    {s moved out : mach.Sel} {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    {regs : mach.MoveRegs} {srcs dsts : alloc.vec.Vec mach.MLoc}
    {base : MoveBases} {m : MState} {k : Nat}
    (edge : MaterializedEdge s target args.deref regs srcs dsts)
    (hot : s.in_cold = false)
    (layout : BatchLayout regs base srcs.val dsts.val)
    (bases : MoveBaseAgreement regs base m)
    (moves : mach.edge_moves s target args.deref = ok (.Ok (), moved))
    (select : mach.sel_term s (.Jump target args) = ok (.Ok (), out))
    (atEdge : m.pc = s.ops.val.length)
    (targetAt : LabelAt out.ops.val target k)
    (executable : ∀ op ∈ moved.ops.val.drop s.ops.val.length, MoveExecutable op) :
    let final := (applyMoveOps m (moved.ops.val.drop s.ops.val.length)).goto k
    Star (machLTS out.ops.val) m [] final ∧
      ∀ (i : Nat) src dst, srcs.val[i]? = some src → dsts.val[i]? = some dst →
        readMoveLoc base final dst = readMoveLoc base m src := by
  obtain ⟨parallel, hotMoved, extended⟩ := edge_moves_hot_parallel edge hot layout bases moves
  obtain ⟨suffix, rows, _⟩ := parallel.suffix
  have drop : moved.ops.val.drop s.ops.val.length = suffix := by rw [rows, List.drop_left]
  obtain ⟨_, jump⟩ := sel_term_jump_hot_step moves extended hotMoved select
  rw [sel_term_jump moves, bind_eq_ok] at select
  obtain ⟨state, emit, same⟩ := select
  have eq := (Prod.mk.inj (Result.ok_injective same)).2
  subst state
  have code := (emit_hot_append hotMoved emit).1
  have moveRun := move_trace s.ops.val suffix [.Jmp target] m atEdge
    (by simpa only [drop] using executable)
  have moveRun' : Star (machLTS out.ops.val) m []
      ((applyMoveOps m suffix).goto moved.ops.val.length) := by
    rw [code, rows, List.length_append]
    exact moveRun
  have jumpRun := jump ((applyMoveOps m suffix).goto moved.ops.val.length) k rfl targetAt
  refine ⟨?_, ?_⟩
  · simp only [drop]
    exact moveRun'.trans (.single (e := none) ⟨rfl, jumpRun⟩)
  · intro i src dst hsrc hdst
    have got := parallel.assigned i src dst hsrc hdst
    cases dst <;> exact got

/-- Both an explicit jump and a branch edge use the same parameter move and jump. -/
theorem emit_edge_jump_eq_sel_term (s : mach.Sel) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId) :
    mach.emit_edge_jump s target args.deref = mach.sel_term s (.Jump target args) := by
  simp only [mach.emit_edge_jump, mach.sel_term]

/-- On a false conditional edge, execution passes the conditional jump and
    performs the production parameter moves before entering the target. -/
theorem sel_term_branch_false_parallel_step
    {s tested pending moved out : mach.Sel} {cond : ssa.ValId} {cc : mach.Cond}
    {yes no : ssa.BlockId} {ys ns : alloc.vec.Vec ssa.ValId}
    {regs : mach.MoveRegs} {srcs dsts : alloc.vec.Vec mach.MLoc}
    {base : MoveBases} {m : MState} {k : Nat}
    (ordinary : s.cur_b ≠ 0#usize ∨ s.leaf_skip = core.num.U32.MAX)
    (unfused : s.plan.fused.val[s.cur_b.val]? = some core.num.Usize.MAX)
    (test : mach.emit_branch_test s cond = ok (.Ok cc, tested))
    (yesEmpty : core.slice.Slice.is_empty ys.deref = ok true)
    (noArgs : core.slice.Slice.is_empty ns.deref = ok false)
    (yesAway : yes ≠ tested.next_block)
    (hot : tested.in_cold = false)
    (conditional : mach.emit tested (.Jcc cc yes) = ok pending)
    (edge : MaterializedEdge pending no ns.deref regs srcs dsts)
    (layout : BatchLayout regs base srcs.val dsts.val)
    (bases : MoveBaseAgreement regs base m.adv)
    (moves : mach.edge_moves pending no ns.deref = ok (.Ok (), moved))
    (select : mach.sel_term s (.Branch cond yes ys no ns) = ok (.Ok (), out))
    (atBranch : m.pc = tested.ops.val.length)
    (flags : m.condition cc = some false)
    (atTarget : LabelAt out.ops.val no k)
    (executable : ∀ op ∈ moved.ops.val.drop pending.ops.val.length, MoveExecutable op) :
    let final := (applyMoveOps m.adv (moved.ops.val.drop pending.ops.val.length)).goto k
    Star (machLTS out.ops.val) m [] final ∧
      ∀ (i : Nat) src dst, srcs.val[i]? = some src → dsts.val[i]? = some dst →
        readMoveLoc base final dst = readMoveLoc base m src := by
  rw [sel_term_branch_unfused ordinary unfused test,
    emit_branch_edges_false_args yesEmpty noArgs yesAway, conditional, bind_ok,
    emit_edge_jump_eq_sel_term] at select
  obtain ⟨pendingOps, pendingHot, _⟩ := emit_hot_append hot conditional
  have atMoves : m.adv.pc = pending.ops.val.length := by
    simp [MState.adv, atBranch, pendingOps]
  obtain ⟨_, movedHot, movedPrefix⟩ := edge_moves_hot_parallel edge pendingHot layout bases moves
  obtain ⟨extended, _⟩ := sel_term_jump_hot_step moves movedPrefix movedHot select
  obtain ⟨suffix, rows⟩ := extended.hot
  have atOp : out.ops.val[m.pc]? = some (.Jcc cc yes) := by
    change out.ops.val = pending.ops.val ++ suffix at rows
    have inside : m.pc < pending.ops.val.length := by
      rw [← atMoves]
      simp [MState.adv]
    rw [rows, List.getElem?_append_left inside, atBranch, pendingOps]
    simp
  obtain ⟨trace, result⟩ :=
    sel_term_jump_parallel_step edge pendingHot layout bases moves select atMoves atTarget executable
  refine ⟨Star.step (e := none) ⟨rfl, MachStep.jccNot atOp flags⟩ trace, ?_⟩
  intro i src dst a b
  have h := result i src dst a b
  cases src <;> exact h

end BeamcProofs.Mach.SelectRefinement
