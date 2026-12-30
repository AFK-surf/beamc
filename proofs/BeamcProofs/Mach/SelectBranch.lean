import BeamcProofs.Mach.SelectRefinement

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (LabelAt MState MachStep vec_index_at)
open BeamcProofs.Ssa (bind_eq_ok)

/-- An unfused branch without entry leaf elision uses the production condition test and edge emitter. -/
theorem sel_term_branch_unfused {s tested : mach.Sel} {cond : ssa.ValId}
    {yes no : ssa.BlockId} {ys ns : alloc.vec.Vec ssa.ValId} {cc : mach.Cond}
    (ordinary : s.cur_b ≠ 0#usize ∨ s.leaf_skip = core.num.U32.MAX)
    (unfused : s.plan.fused.val[s.cur_b.val]? = some core.num.Usize.MAX)
    (test : mach.emit_branch_test s cond = ok (.Ok cc, tested)) :
    mach.sel_term s (.Branch cond yes ys no ns) =
      mach.emit_branch_edges tested cc yes ys.deref no ns.deref := by
  have read := vec_index_at s.plan.fused s.cur_b core.num.Usize.MAX unfused
  by_cases entry : s.cur_b = 0#usize
  · have skip : (s.leaf_skip != core.num.U32.MAX) = false := by
      rw [ordinary.resolve_left (by simp [entry])]
      simp
    have readEntry := read
    rw [entry] at readEntry
    simp only [mach.sel_term, mach.sel_branch, entry, ite_true, skip, Bool.false_eq_true,
      ite_false, readEntry, bind_ok, test, core.result.Result.Insts.CoreOpsTry.branch]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue cc)) _ = _
    rw [bind_ok]
  · simp only [mach.sel_term, mach.sel_branch, entry, ite_false, read, bind_ok, ite_true, test,
      core.result.Result.Insts.CoreOpsTry.branch]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue cc)) _ = _
    rw [bind_ok]

/-- If the true successor is next, a branch without edge arguments jumps on the negated condition. -/
theorem emit_branch_edges_true_next {s : mach.Sel} {yes no : ssa.BlockId}
    {ys ns : Slice ssa.ValId} {cc neg : mach.Cond}
    (yesEmpty : core.slice.Slice.is_empty ys = ok true)
    (noEmpty : core.slice.Slice.is_empty ns = ok true)
    (next : yes = s.next_block)
    (negate : mach.negate_cond cc = ok neg) :
    mach.emit_branch_edges s cc yes ys no ns = (do
      let out ← mach.emit s (.Jcc neg no)
      ok (.Ok (), out)) := by
  simp only [mach.emit_branch_edges, yesEmpty, noEmpty, bind_ok, ite_true, next, negate]

/-- If the false successor is next, a branch without edge arguments jumps on the original condition. -/
theorem emit_branch_edges_false_next {s : mach.Sel} {yes no : ssa.BlockId}
    {ys ns : Slice ssa.ValId} {cc : mach.Cond}
    (yesEmpty : core.slice.Slice.is_empty ys = ok true)
    (noEmpty : core.slice.Slice.is_empty ns = ok true)
    (yesAway : yes ≠ s.next_block) (next : no = s.next_block) :
    mach.emit_branch_edges s cc yes ys no ns = (do
      let out ← mach.emit s (.Jcc cc yes)
      ok (.Ok (), out)) := by
  simp only [mach.emit_branch_edges, yesEmpty, noEmpty, bind_ok, ite_true, ite_false, yesAway, next]

/-- If neither successor is next, the false edge follows the conditional jump. -/
theorem emit_branch_edges_neither_next {s : mach.Sel} {yes no : ssa.BlockId}
    {ys ns : Slice ssa.ValId} {cc : mach.Cond}
    (yesEmpty : core.slice.Slice.is_empty ys = ok true)
    (noEmpty : core.slice.Slice.is_empty ns = ok true)
    (yesAway : yes ≠ s.next_block) (noAway : no ≠ s.next_block) :
    mach.emit_branch_edges s cc yes ys no ns = (do
      let next ← mach.emit s (.Jcc cc yes)
      mach.emit_edge_jump next no ns) := by
  simp only [mach.emit_branch_edges, yesEmpty, noEmpty, bind_ok, ite_true, ite_false, yesAway, noAway]

/-- The parameterized false edge of a branch runs the production edge mover before jumping. -/
theorem emit_branch_edges_false_args {s : mach.Sel} {yes no : ssa.BlockId}
    {ys ns : Slice ssa.ValId} {cc : mach.Cond}
    (yesEmpty : core.slice.Slice.is_empty ys = ok true)
    (noArgs : core.slice.Slice.is_empty ns = ok false)
    (yesAway : yes ≠ s.next_block) :
    mach.emit_branch_edges s cc yes ys no ns = (do
      let next ← mach.emit s (.Jcc cc yes)
      mach.emit_edge_jump next no ns) := by
  simp only [mach.emit_branch_edges, yesEmpty, noArgs, bind_ok, ite_true, Bool.false_eq_true, ite_false,
    yesAway]

/-- Two parameterized edges use a fresh label to isolate their copies. -/
theorem emit_branch_edges_both_args {s : mach.Sel} {yes no : ssa.BlockId}
    {ys ns : Slice ssa.ValId} {cc : mach.Cond}
    (yesArgs : core.slice.Slice.is_empty ys = ok false)
    (noArgs : core.slice.Slice.is_empty ns = ok false) :
    mach.emit_branch_edges s cc yes ys no ns = (do
      let (label, fresh) ← mach.new_label s
      let neg ← mach.negate_cond cc
      let start ← mach.emit fresh (.Jcc neg label)
      let (result, next) ← mach.emit_edge_jump start yes ys
      let flow ← core.result.Result.Insts.CoreOpsTry.branch result
      match flow with
      | .Continue _ =>
        let other ← mach.emit next (.Label label)
        mach.emit_edge_jump other no ns
      | .Break residual =>
        let failure ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame BeamcCore.Opt.CompileError) residual
        ok (failure, next)) := by
  simp only [mach.emit_branch_edges, yesArgs, noArgs, bind_ok, Bool.false_eq_true, ite_false]
  rfl

/-- The branch's emitted hot conditional jump follows the flags for either outcome. -/
theorem hot_jcc_steps {s out : mach.Sel} {cc : mach.Cond} {label : U32}
    (hot : s.in_cold = false) (run : mach.emit s (.Jcc cc label) = ok out)
    {m : MState} (atBranch : m.pc = s.ops.val.length) :
    (m.condition cc = some false → MachStep out.ops.val m m.adv) ∧
      (∀ k, m.condition cc = some true → LabelAt out.ops.val label k →
        MachStep out.ops.val m (m.goto k)) := by
  have row : out.ops.val[m.pc]? = some (.Jcc cc label) := by
    rw [atBranch, (emit_hot_append hot run).1]
    simp
  exact ⟨MachStep.jccNot row, fun _ flags target => MachStep.jccTaken row flags target⟩

end BeamcProofs.Mach.SelectRefinement
