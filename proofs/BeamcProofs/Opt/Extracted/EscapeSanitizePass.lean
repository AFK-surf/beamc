import BeamcProofs.Opt.Extracted.EscapeSanitizeRows
import BeamcProofs.Opt.EscapeNoEscape

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open Specret (Functions open_row)

theorem ProgramRows.weaken {r s : ssa.SsaInstr → ssa.SsaInstr → Prop} {before after : ssa.SsaProgram}
    (rows : ProgramRows r before after) (implies : ∀ a b, r a b → s a b) : ProgramRows s before after :=
  ⟨rows.1, rows.2.imp (fun _ _ same => same.weaken implies)⟩

/-- The final function row comes from one production call at this index.
The definition sites and the global verification inputs are those actually
read by that call. -/
def SanitizedRow (fx : opt.facts.Facts) (live : Slice Bool) (index : ClaimIndex)
    (before after : Functions) (fi : Usize) : Prop :=
  ∀ f, after.val[fi.val]? = some f →
    ∃ original count defs, before.val[fi.val]? = some original ∧
      opt.escape.sanitize_function_flags original fi fx index live = ok (count, f) ∧
      opt.cfg.def_sites original = ok defs ∧
      (CheckStable fi fx index live defs → CheckedFunction f fi fx index live defs)

private theorem sanitize_rows {fx : opt.facts.Facts} {live : alloc.vec.Vec Bool} {index : ClaimIndex}
    {before after : Functions} {count : U32}
    (run : opt.escape.sanitize_flags_loop before fx live index 0#u32 0#usize = ok (after, count)) :
    List.Forall₂ (FunctionRows Clears) before.val after.val ∧
      ∀ fi, SanitizedRow fx live.deref index before after fi := by
  unfold opt.escape.sanitize_flags_loop at run
  refine loop_partial _ (fun (current, _, next) =>
      List.Forall₂ (FunctionRows Clears) before.val current.val ∧
      (∀ fi : Usize, fi < next → SanitizedRow fx live.deref index before current fi) ∧
      (∀ fi : Usize, next ≤ fi → current.val[fi.val]? = before.val[fi.val]?))
    (fun (current, _) => List.Forall₂ (FunctionRows Clears) before.val current.val ∧
      ∀ fi, SanitizedRow fx live.deref index before current fi)
    ?_ _ ⟨all_self (FunctionRows.refl (fun _ => ⟨rfl, id⟩)) _, by simp, fun _ _ => rfl⟩ _ run
  rintro ⟨current, total, next⟩ ⟨related, earlier, later⟩
  constructor
  · rintro ⟨_, _⟩ stop
    simp only [opt.escape.sanitize_flags_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i finished
      cases Result.ok_injective stop
      refine ⟨related, fun fi f found => ?_⟩
      have out : current.val.length ≤ next.val := by simpa using finished
      have inside := (List.getElem?_eq_some_iff.mp found).1
      exact earlier fi (by change fi.val < next.val; omega) f found
  · rintro ⟨updated, sum, j⟩ step
    simp only [opt.escape.sanitize_flags_loop.body] at step
    split at step
    · obtain ⟨⟨original, write⟩, accessed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨amount, revised⟩, processed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, increment, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨atRow, rfl⟩ := open_row accessed
      obtain ⟨defs, defined, functionShape, checked⟩ := sanitize_function_rows processed
      have changed : List.Forall₂ (FunctionRows Clears) current.val (current.set next revised).val := by
        rw [alloc.vec.Vec.set_val_eq]
        exact edit_list (FunctionRows.refl (fun _ => ⟨rfl, id⟩)) atRow functionShape
      refine ⟨all_trans (r := FunctionRows Clears)
        (fun ⦃a b c⦄ ab bc => FunctionRows.trans (a := a) (b := b) (c := c)
          (fun ⦃_ _ _⦄ first second => first.trans second) ab bc) related changed, ?_, ?_⟩
      · intro fi before f found
        rw [alloc.vec.Vec.set_val_eq] at found
        by_cases same : fi = next
        · subst fi
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atRow).1] at found
          cases Option.some.inj found
          exact ⟨original, amount, defs, (later next (by exact le_refl _)).symm.trans atRow,
            processed, defined, checked⟩
        · have distinct : next.val ≠ fi.val :=
            fun equal => same (UScalar.eq_of_val_eq equal.symm)
          rw [List.getElem?_set_ne distinct] at found
          have below : fi < next := by
            have advance := add1_ok _ _ increment
            change fi.val < _ at before ⊢
            omega
          exact earlier fi below f found
      · intro fi after
        rw [alloc.vec.Vec.set_val_eq]
        have advance := add1_ok _ _ increment
        have above : next.val < fi.val := by
          change _ ≤ fi.val at after
          omega
        rw [List.getElem?_set_ne (Nat.ne_of_lt above)]
        exact later fi (by change next.val ≤ fi.val; omega)
    · cases Result.ok_injective step

theorem sanitize_flags_rows {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {claims : Slice witness.NoEscapeParam} {count : U32}
    (run : opt.escape.sanitize_flags p fx claims = ok (count, q)) :
    ProgramRows Clears p q ∧
    ∃ live index, opt.escape.verify_noescape p claims = ok live ∧
      (claims.val.length ≤ 2 ^ U32.numBits →
        BeamcProofs.Opt.Escape.NoEscapePostfixed p claims live.slice) ∧
      opt.escape.full_claim_index claims p.functions.len = ok index ∧
      ∀ fi, SanitizedRow fx live.deref index p.functions q.functions fi := by
  unfold opt.escape.sanitize_flags at run
  obtain ⟨live, verified, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨index, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨functions, _⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  obtain ⟨shape, checked⟩ := sanitize_rows loopRun
  exact ⟨⟨rfl, shape⟩, live, index, verified,
    fun fits => BeamcProofs.Opt.Escape.verify_noescape_sound p claims live fits verified, indexed, checked⟩

end BeamcProofs.Opt.Extracted.EscapeFlags
