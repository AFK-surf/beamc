import BeamcProofs.Top.LiftHopF0ExportChecks

/-! **Every `func_info` is followed by a label (Front C, `EXPORT-ENTRY-F0`).** `check_instr` rejects
a `func_info` whose next instruction is not a label (`validate.rs`, "func_info is not followed by an
entry label"), so in a validated module the instruction after each `func_info` has a label number. -/

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

theorem check_instr_followed {m : BeamModule} {defined : Slice Bool} {i : Usize}
    {a : Slice Std.U32} {b : Bool} {a' : Slice Std.U32}
    (h : beam.validate.check_instr m defined i a = ok (.Ok b, a'))
    (fi : ∀ ins, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamInstr) m.code i = ok ins →
      ins.opcode = beam.opcodes.OP_FUNC_INFO) :
    ∃ (i1 : Usize) (l : Std.U32), i + 1#usize = ok i1 ∧ beam.validate.label_of m i1 = ok (some l) := by
  unfold beam.validate.check_instr at h
  repeat' (first
    | (rw [bind_ok_iff] at h; obtain ⟨_, _, h⟩ := h)
    | split at h
    | dsimp only at h)
  all_goals first
    | exact absurd h (from_residual_ne_ok _ _ _)
    | (have e := Result.ok_injective h; cases e; done)
    | exact ⟨_, _, by assumption, by assumption⟩
    | (exfalso; exact from_residual_ne_ok _ _ _ (by assumption))
    | (exfalso
       have hf := fi _ (by assumption)
       simp_all [beam.opcodes.OP_FUNC_INFO, beam.opcodes.OP_INT_CODE_END, from_residual_ne_ok]
       done)

/-- **In a validated module the instruction after a `func_info` is a label.** -/
theorem validated_func_info_label {m : BeamModule} (hv : beam.validate.validate_module m = ok (.Ok ()))
    {k : Nat} {ins : BeamInstr} (insAt : m.code.val[k]? = some ins)
    (op : ins.opcode = beam.opcodes.OP_FUNC_INFO) :
    ∃ (i1 : Usize) (l : Std.U32), i1.val = k + 1 ∧ beam.validate.label_of m i1 = ok (some l) := by
  obtain ⟨ea, hc⟩ := validate_module_code hv
  obtain ⟨dv, _, arity0, count, arity1, hi⟩ := check_code_instrs hc
  unfold beam.validate.check_instrs at hi
  obtain ⟨⟨a1, fc, err⟩, hloop, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hi
  cases err with
  | some ce => simp at hr1
  | none =>
    have kIn : k < m.code.val.length := (List.getElem?_eq_some_iff.mp insAt).1
    obtain ⟨kk, _, _, _, kv, hk⟩ := check_instrs_loop_ok _ _ _ _ 0#usize _ _ rfl hloop k (by simp) kIn
    obtain ⟨i1, l, next, lab⟩ := check_instr_followed hk (fun ins' h' => by
      obtain ⟨inside, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h'
      rw [kv] at inside
      have : m.code.val[kk.val]? = some ins' := by rw [e]; exact List.getElem?_eq_getElem _
      rw [kv, insAt] at this
      rw [← Option.some.inj this]; exact op)
    exact ⟨i1, l, by have := add_one_val next; omega, lab⟩

end BeamcProofs.Frontend
