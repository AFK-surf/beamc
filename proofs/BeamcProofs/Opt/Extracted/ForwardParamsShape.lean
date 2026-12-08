import BeamcProofs.Opt.Extracted.ForwardRewrite
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval

namespace BeamcProofs.Opt.FullPassSound.ForwardParams

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open scoped OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 600000

private def vector (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α := alloc.vec.Vec.from xs fits

/-- A single forward jump into a block that returns its sole parameter. -/
def originalFunction (exportName : U32) : ssa.SsaFunction where
  id := 0#u32
  mod_atom := 0#u32
  fun_atom := exportName
  arity := 1#u16
  conv := .Boxed
  param_types := vector [.Term]
  ret_types := vector [.Term]
  blocks := vector [
    ⟨0#u32, vector [0#u32], vector [], .Jump 1#u32 (vector [0#u32])⟩,
    ⟨1#u32, vector [1#u32], vector [], .Return (vector [1#u32])⟩]
  val_types := vector [.Term, .Term]

private def clearedRows : alloc.vec.Vec ssa.SsaBlock := vector [
  ⟨0#u32, vector [0#u32], vector [], .Jump 1#u32 (vector [])⟩,
  ⟨1#u32, vector [], vector [], .Return (vector [1#u32])⟩]

def forwardedFunction (exportName : U32) : ssa.SsaFunction :=
  { originalFunction exportName with blocks := vector [
    ⟨0#u32, vector [0#u32], vector [], .Jump 1#u32 (vector [])⟩,
    ⟨1#u32, vector [], vector [], .Return (vector [0#u32])⟩] }

/-- Closed input shape for the checked fragment. The atom table and the
export exportName can vary independently of the argument-forwarding control flow. -/
def singleFunctionProgram (atoms : alloc.vec.Vec String) (exportName : U32)
    (f : ssa.SsaFunction) : ssa.SsaProgram where
  atom_table := atoms
  functions := vector [f]
  exports := vector [(0#u32, exportName, 1#u32, 0#u32)]
  literals := vector []
  on_load := vector []
  records := vector []

private def incoming : alloc.vec.Vec (alloc.vec.Vec (U32 × U32)) :=
  vector [vector [], vector [(0#u32, 0#u32)]]

private def predecessors : alloc.vec.Vec U32 := vector [0#u32, 1#u32]

private def identity : alloc.vec.Vec ssa.ValId := vector [0#u32, 1#u32]

private def assigned : alloc.vec.Vec ssa.ValId := vector [0#u32, 0#u32]

private theorem incoming_edges (exportName : U32) :
    opt.rewrite.in_edges (originalFunction exportName) = ok incoming := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem predecessor_counts (exportName : U32) :
    opt.rewrite.pred_counts (originalFunction exportName) = ok predecessors := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem identity_table (exportName : U32) :
    opt.rewrite.identity_subst (originalFunction exportName).val_types.len = ok identity := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem forward_step (exportName : U32) :
    opt.rewrite.forward_single_pred_params_loop0.body incoming predecessors
      (originalFunction exportName).blocks identity 0#u32 1#usize =
    ok (.cont (clearedRows, assigned, 1#u32, 2#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem scan_end :
    opt.rewrite.forward_single_pred_params_loop0.body incoming predecessors
      clearedRows assigned 1#u32 2#usize = ok (.done (clearedRows, assigned, 1#u32)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem scan_result (exportName : U32) :
    opt.rewrite.forward_single_pred_params_loop0
      (originalFunction exportName).blocks incoming predecessors identity 0#u32 1#usize =
    ok (clearedRows, assigned, 1#u32) := by
  unfold opt.rewrite.forward_single_pred_params_loop0
  rw [loop.eq_1]
  simp only [forward_step, bind_ok]
  rw [loop.eq_1]
  simp only [scan_end, bind_ok]

private theorem assigned_resolution :
    opt.rewrite.resolve_subst assigned.slice = ok assigned.slice := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem substitute_jump :
    opt.ir.term_subst_uses (.Jump 1#u32 (vector [])) assigned.slice =
      ok (.Jump 1#u32 (vector [])) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem substitute_return :
    opt.ir.term_subst_uses (.Return (vector [1#u32])) assigned.slice =
      ok (.Return (vector [0#u32])) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem empty_row_result {before after : ssa.SsaBlock} {term : ssa.SsaTerm}
    (row : Extracted.RewriteSubst.Block assigned.slice before after) (empty : before.instrs.val = [])
    (substituted : opt.ir.term_subst_uses before.term assigned.slice = ok term) :
    after = { before with term } := by
  obtain ⟨id, params, ⟨length, _⟩, actual⟩ := row
  have code : after.instrs = before.instrs := by
    apply alloc.vec.Vec.ext
    rw [empty]
    exact List.length_eq_zero_iff.mp (length.symm.trans (congrArg List.length empty))
  have result := Result.ok_injective (actual.symm.trans substituted)
  cases before
  cases after
  simp_all

private theorem applied_result {exportName : U32} {result : ssa.SsaFunction} {resolved : Slice ssa.ValId}
    (run : opt.rewrite.apply_subst { originalFunction exportName with blocks := clearedRows } assigned.slice =
      ok (result, resolved)) : result = forwardedFunction exportName := by
  obtain ⟨resolvedTable, header, span, rows⟩ := Extracted.RewriteSubst.apply_subst_rows run
  have same := Result.ok_injective (assigned_resolution.symm.trans resolvedTable)
  subst resolved
  obtain ⟨jump, atJump, jumpRow⟩ := rows 0 _ rfl
  obtain ⟨ret, atReturn, returnRow⟩ := rows 1 _ rfl
  have jumpEq := empty_row_result jumpRow rfl substitute_jump
  have returnEq := empty_row_result returnRow rfl substitute_return
  have blocks : result.blocks = (forwardedFunction exportName).blocks := by
    apply alloc.vec.Vec.ext
    apply List.ext_getElem?
    intro i
    match i with
    | 0 => exact atJump.trans (congrArg some jumpEq)
    | 1 => exact atReturn.trans (congrArg some returnEq)
    | n + 2 =>
      change 2 = result.blocks.val.length at span
      rw [List.getElem?_eq_none (by omega)]
      rfl
  exact header.trans (by rw [blocks]; rfl)

/-- Recover the edited function from the actual counted scan and substitution. -/
theorem forwarding_result {exportName : U32} {result : ssa.SsaFunction} {count : U32}
    (forwarding : Extracted.ForwardRewrite.Forwarding (originalFunction exportName) result count) :
    result = forwardedFunction exportName := by
  have edges := Result.ok_injective ((incoming_edges exportName).symm.trans forwarding.incoming)
  have preds := Result.ok_injective ((predecessor_counts exportName).symm.trans forwarding.counts)
  have initial := Result.ok_injective ((identity_table exportName).symm.trans forwarding.identity)
  have actual := forwarding.scan
  rw [← edges, ← preds, ← initial, scan_result] at actual
  have same := Result.ok_injective actual
  have rows : forwarding.rows = clearedRows := (congrArg Prod.fst same).symm
  have table : forwarding.table = assigned := (congrArg (fun x => x.2.1) same).symm
  have counted : count = 1#u32 := (congrArg (fun x => x.2.2) same).symm
  rcases forwarding.finished with ⟨_, _, applied⟩ | ⟨none, _⟩
  · rw [rows, table] at applied
    exact applied_result applied
  · exact (none (counted.symm ▸ (by decide : 0#u32 < 1#u32))).elim

private theorem no_unroll (exportName : U32) :
    opt.spec.unroll_counted (forwardedFunction exportName) = ok (0#u32, forwardedFunction exportName) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem no_rematerialization (exportName : U32) :
    opt.rewrite.remat_consts (forwardedFunction exportName) = ok (0#u32, forwardedFunction exportName) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

/-- The extracted loop and rematerialization stages preserve the two-row
fragment, so the final result is exactly the forwarding writeback. -/
theorem production_result {exportName : U32} {result : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.forward_single_pred_params (originalFunction exportName) = ok (count, result)) :
    result = forwardedFunction exportName := by
  obtain ⟨forwarded, unrolled, _, _, _, _, ⟨forwarding⟩, unroll, remat, _, _⟩ :=
    Extracted.ForwardRewrite.production_stages run
  rw [forwarding_result forwarding, no_unroll] at unroll
  have same : unrolled = forwardedFunction exportName :=
    (congrArg Prod.snd (Result.ok_injective unroll)).symm
  rw [same, no_rematerialization] at remat
  exact (congrArg Prod.snd (Result.ok_injective remat)).symm

end BeamcProofs.Opt.FullPassSound.ForwardParams
