import BeamcProofs.Opt.Extracted.EscapeWitnessStep

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Specret (read_row)

private theorem last_send_in_block_row {row : ssa.SsaBlock} {msg : ssa.ValId} {i : Usize}
    (run : opt.escape.last_send_in_block row msg = ok (some i)) :
    ∃ instr, row.instrs.val[i.val]? = some instr ∧ opt.escape.sends_message instr msg = ok true := by
  unfold opt.escape.last_send_in_block opt.escape.last_send_in_block_loop at run
  refine loop_partial _ (fun _ => True) (fun result => ∀ pos : Usize, result = some pos →
    ∃ instr, row.instrs.val[pos.val]? = some instr ∧ opt.escape.sends_message instr msg = ok true)
    ?_ _ trivial _ run i rfl
  intro k _
  refine ⟨?_, fun _ _ => trivial⟩
  intro result stop pos same
  subst result
  simp only [opt.escape.last_send_in_block_loop.body] at stop
  split at stop
  · obtain ⟨j, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
    obtain ⟨instr, read, stop⟩ := (bind_eq_ok _ _ _).mp stop
    obtain ⟨send, checked, stop⟩ := (bind_eq_ok _ _ _).mp stop
    cases send
    · cases Result.ok_injective stop
    · have posEq := Option.some.inj (ControlFlow.done.inj (Result.ok_injective stop))
      exact ⟨instr, posEq ▸ read_row read, checked⟩
  · cases Result.ok_injective stop

/-- The exact row selected for the production move-on-send write sends
the witnessed value, and the receiver is a distinct operand. -/
theorem last_send_row {f : ssa.SsaFunction} {msg : ssa.ValId} {b i : Usize}
    (run : opt.escape.last_send f msg = ok (some (b, i))) :
    ∃ row dst pid moved, f.blocks.val[b.val]? = some row ∧
      row.instrs.val[i.val]? = some (.Send dst pid msg moved) ∧ pid ≠ msg := by
  unfold opt.escape.last_send opt.escape.last_send_loop at run
  refine loop_partial _ (fun _ => True) (fun result => ∀ block pos : Usize, result = some (block, pos) →
    ∃ row dst pid moved, f.blocks.val[block.val]? = some row ∧
      row.instrs.val[pos.val]? = some (.Send dst pid msg moved) ∧ pid ≠ msg)
    ?_ _ trivial _ run b i rfl
  intro k _
  refine ⟨?_, fun _ _ => trivial⟩
  intro result stop block pos same
  subst result
  simp only [opt.escape.last_send_loop.body] at stop
  split at stop
  · obtain ⟨j, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
    obtain ⟨row, read, stop⟩ := (bind_eq_ok _ _ _).mp stop
    obtain ⟨located, chosen, stop⟩ := (bind_eq_ok _ _ _).mp stop
    cases located
    · cases Result.ok_injective stop
    · have equal := Option.some.inj (ControlFlow.done.inj (Result.ok_injective stop))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
      obtain ⟨instr, atInstr, checked⟩ := last_send_in_block_row chosen
      obtain ⟨dst, pid, moved, rfl, distinct⟩ := EscapeApply.sends_message_accepted checked
      exact ⟨row, dst, pid, moved, read_row read, atInstr, distinct⟩
  · cases Result.ok_injective stop

/-- A selected send and the write at that index refer to the same row. -/
theorem move_write_same_message {before after : Specret.Functions} {fn : ssa.SsaFunction} {fi b i : Usize}
    {msg : ssa.ValId} {old : ssa.SsaInstr} (atFn : before.val[fi.val]? = some fn)
    (chosen : opt.escape.last_send fn msg = ok (some (b, i)))
    (write : FlagWrite before fi b i old (setSend old) after) :
    ∃ dst pid flag, old = .Send dst pid msg flag ∧
      setSend old = .Send dst pid msg true ∧ pid ≠ msg := by
  obtain ⟨row, dst, pid, flag, found, instr, distinct⟩ := last_send_row chosen
  have fEq := Option.some.inj (atFn.symm.trans write.atFn)
  have bEq := Option.some.inj (found.symm.trans (by rw [fEq]; exact write.atBlock))
  rw [bEq] at instr
  have iEq := Option.some.inj (instr.symm.trans write.atInstr)
  subst old
  exact ⟨dst, pid, flag, rfl, rfl, distinct⟩

end BeamcProofs.Opt.Extracted.EscapeFlags
