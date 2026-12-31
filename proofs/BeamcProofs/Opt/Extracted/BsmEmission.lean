import BeamcProofs.Opt.Extracted.BsmRewrite
import BeamcProofs.Opt.Extracted.BsmContexts

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok)
open Specret (open_row read_row)

private def selectedValue (value : Option ssa.ValId) : ssa.ValId := value.getD 0#u32

private theorem select_result (value : Option ssa.ValId) :
    (match value with | none => ok 0#u32 | some x => ok x) = ok (selectedValue value) := by
  cases value <;> rfl

inductive EdgeRewrite (fi : Usize) (exit : U32) (position : Usize) (marks : Contexts)
    (before : ssa.SsaFunction) (facts : opt.facts.Facts) (pred arm : U32) :
    ssa.SsaFunction → opt.facts.Facts → Prop where
  | existing {arg} : opt.rewrite.edge_arg before pred arm position = ok arg →
      marks.val[(selectedValue arg).val]? = some true →
      EdgeRewrite fi exit position marks before facts pred arm before facts
  | insert {arg after next} : opt.rewrite.edge_arg before pred arm position = ok arg →
      marks.val[(selectedValue arg).val]? = some false →
      Nonempty (Emitted fi exit pred arm position before after facts next (selectedValue arg)) →
      EdgeRewrite fi exit position marks before facts pred arm after next

private def fields (f : ssa.SsaFunction) (facts : opt.facts.Facts) :=
  (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types, f.blocks, f.val_types, facts)

private theorem edge_step {fi i j : Usize} {exit : U32} {p : Usize} {marks : Contexts} {es : Incoming}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    (run : opt.bsm.hoist_one_loop2.body fi exit p marks es before.id before.mod_atom before.fun_atom
      before.arity before.conv before.param_types before.ret_types before.blocks before.val_types facts i =
        ok (.cont (after.id, after.mod_atom, after.fun_atom, after.arity, after.conv, after.param_types,
          after.ret_types, after.blocks, after.val_types, next, j))) :
    j.val = i.val + 1 ∧ ∃ pred arm, es.val[i.val]? = some (pred, arm) ∧
      EdgeRewrite fi exit p marks before facts pred arm after next := by
  cases after
  simp only [opt.bsm.hoist_one_loop2.body, lift, bind_ok] at run
  split at run
  · obtain ⟨⟨pred, arm⟩, edge, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨arg, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨input, selected, run⟩ := (bind_eq_ok _ _ _).mp run
    have same := Result.ok_injective (selected.symm.trans (select_result arg))
    subst input
    obtain ⟨marked, atMark, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    have mark := read_row atMark
    rw [cast_usize] at mark
    refine ⟨add1_ok _ _ inc, pred, arm, read_row edge, ?_⟩
    cases marked <;> simp only [Bool.false_eq_true, ↓reduceIte] at edit
    · obtain ⟨⟨fresh, grown, updatedFacts⟩, allocated, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨⟨row, put⟩, opened, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨dsts, dst, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨args, arg1, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨instrs, appended, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨⟨updated, done⟩, reopened, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨⟨parameters, set⟩, armEdit, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨blocks, written, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨rowAt, setRow⟩ := open_row opened
      obtain ⟨updatedAt, setTerm⟩ := open_row reopened
      have action : ∃ term, ArmEdit updated.term arm p fresh term ∧
          blocks = done { updated with term } := by
        cases parameters with
        | none =>
          exact ⟨_, .missing armEdit, (Result.ok_injective written).symm⟩
        | some values =>
          obtain ⟨⟨_, setValue⟩, atValue, written⟩ := (bind_eq_ok _ _ _).mp written
          exact ⟨_, .update armEdit atValue, (Result.ok_injective written).symm⟩
      obtain ⟨term, renamed, finish⟩ := action
      cases Result.ok_injective edit
      refine .insert read mark ⟨⟨fresh, grown, allocated, UScalar.cast .Usize pred,
        cast_usize _, row, rowAt, dsts, args, single_value dst, single_value arg1, instrs,
        push_ok _ _ _ appended, _, ?_, updated, updatedAt, term, renamed, ?_⟩⟩
      · rw [setRow]
      · rw [finish, setTerm]
    · cases Result.ok_injective edit
      exact .existing read mark
  · cases Result.ok_injective run

inductive EdgeRewrites (fi : Usize) (exit : U32) (p : Usize) (marks : Contexts) (es : Incoming)
    (original : ssa.SsaFunction) (initial : opt.facts.Facts) : Nat → ssa.SsaFunction → opt.facts.Facts → Prop
  | start : EdgeRewrites fi exit p marks es original initial 0 original initial
  | advance {n pred arm before after facts next} :
      EdgeRewrites fi exit p marks es original initial n before facts →
      es.val[n]? = some (pred, arm) →
      EdgeRewrite fi exit p marks before facts pred arm after next →
      EdgeRewrites fi exit p marks es original initial (n + 1) after next

/-- Production emission visits the snapshotted incoming edges in order.
Each edge reads the function and facts resulting from the preceding edit. -/
theorem emit_edges {fi p : Usize} {exit : U32} {marks : Contexts} {es : Incoming}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    (run : opt.bsm.hoist_one_loop2 before.id before.mod_atom before.fun_atom before.arity before.conv
      before.param_types before.ret_types before.blocks before.val_types facts fi exit p marks es 0#usize =
        ok (fields after next)) :
    EdgeRewrites fi exit p marks es before facts es.val.length after next := by
  unfold opt.bsm.hoist_one_loop2 at run
  refine loop_partial _ (fun (id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt, known, i) =>
      i.val ≤ es.val.length ∧ EdgeRewrites fi exit p marks es before facts i.val
        ⟨id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt⟩ known)
    (fun (id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt, known) =>
      EdgeRewrites fi exit p marks es before facts es.val.length
        ⟨id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt⟩ known)
    ?_ _ ⟨Nat.zero_le _, .start⟩ _ run
  rintro ⟨id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt, known, i⟩ ⟨bound, prior⟩
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _⟩ stop
    simp only [opt.bsm.hoist_one_loop2.body, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have length : es.val.length ≤ i.val := by simpa using outside
      exact le_antisymm bound length ▸ prior
  · rintro ⟨id', ma', fa', arity', conv', pt', rt', blocks', vt', known', j⟩ step
    obtain ⟨inc, pred, arm, atEdge, action⟩ :=
      edge_step (before := ⟨id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt⟩)
        (after := ⟨id', ma', fa', arity', conv', pt', rt', blocks', vt'⟩) step
    have beforeEnd := (List.getElem?_eq_some_iff.mp atEdge).1
    exact ⟨by omega, inc.symm ▸ .advance prior atEdge action⟩

end BeamcProofs.Opt.Extracted.Bsm
