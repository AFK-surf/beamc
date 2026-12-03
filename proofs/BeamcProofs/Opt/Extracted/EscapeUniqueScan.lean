import BeamcProofs.Opt.Extracted.EscapeDefinitions

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Specret (Values)

private theorem send_result_same {a b : ssa.SsaInstr} (same : SameOperands a b)
    (msg : ssa.ValId) (prev : Option ssa.ValId) :
    opt.escape.send_result a msg prev = opt.escape.send_result b msg prev := by
  have invariant (i : ssa.SsaInstr) :
      opt.escape.send_result i msg prev = opt.escape.send_result (clear i) msg prev := by
    cases i <;> rfl
  exact (invariant a).trans
    ((congrArg (fun i => opt.escape.send_result i msg prev) same).trans (invariant b).symm)

private theorem send_block_same {a b : ssa.SsaBlock} (same : BlockRows SameOperands a b)
    (msg : ssa.ValId) (prev : Option ssa.ValId) :
    opt.escape.block_send_result a msg prev = opt.escape.block_send_result b msg prev := by
  unfold opt.escape.block_send_result opt.escape.block_send_result_loop
  apply congrArg (fun step => loop step (prev, 0#usize))
  funext state
  obtain ⟨last, pos⟩ := state
  unfold opt.escape.block_send_result_loop.body
  dsimp only
  rw [len_eq_of_rows same.2]
  split
  · apply bind_rows same.2
    intro old new related
    rw [send_result_same related]
  · rfl

private def withSendResult (f : ssa.SsaFunction) (send : Option ssa.ValId) :=
  (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types, f.blocks, f.val_types, send)

theorem unused_send_result_preserved {f g : ssa.SsaFunction} (same : FunctionRows SameOperands f g)
    {msg : ssa.ValId} (run : opt.escape.unused_send_result f msg = ok true) :
    opt.escape.unused_send_result g msg = ok true := by
  unfold opt.escape.unused_send_result at run ⊢
  obtain ⟨found, scan, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold opt.escape.unused_send_result_loop at scan ⊢
  let left (state : Option ssa.ValId × Usize) :=
    opt.escape.unused_send_result_loop.body f msg state.1 state.2
  let right (state : Option ssa.ValId × Usize) :=
    opt.escape.unused_send_result_loop.body g msg state.1 state.2
  have stepEqual : ∀ state target next, state = target → left state = ok (.cont next) →
      ∃ next', right target = ok (.cont next') ∧ next = next' := by
    rintro ⟨last, i⟩ _ next rfl source
    simp only [left, right, opt.escape.unused_send_result_loop.body] at source ⊢
    rw [← len_eq_of_rows same.2]
    split at source
    · rename_i inside
      rw [ite_eq_left inside]
      obtain ⟨row, read, source⟩ := (bind_eq_ok _ _ _).mp source
      obtain ⟨_, found, related⟩ := index_pair same.2 i read
      rw [found, bind_ok, ← send_block_same related]
      exact ⟨next, source, rfl⟩
    · cases Result.ok_injective source
  have doneEqual : ∀ state target value, state = target → left state = ok (.done value) →
      ∃ out, right target = ok (.done out) ∧
        ∃ last, value = withSendResult f last ∧ out = withSendResult g last := by
    rintro ⟨last, i⟩ _ found rfl stop
    simp only [left, right, opt.escape.unused_send_result_loop.body] at stop ⊢
    rw [← len_eq_of_rows same.2]
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      rw [ite_eq_right outside]
      cases Result.ok_injective stop
      exact ⟨_, rfl, last, rfl, rfl⟩
  obtain ⟨_, translated, result, rfl, rfl⟩ :=
    loop_transfer left right Eq (fun a b => ∃ last, a = withSendResult f last ∧ b = withSendResult g last)
      doneEqual stepEqual (none, 0#usize) (none, 0#usize) found rfl scan
  rw [translated, bind_ok]
  cases result
  · cases Result.ok_injective run
  · rename_i dst
    change (do let n ← opt.escape.use_count g dst; ok (n = 0#u32)) = ok true
    rw [← use_count_same same]
    exact run

end BeamcProofs.Opt.Extracted.EscapeFlags
