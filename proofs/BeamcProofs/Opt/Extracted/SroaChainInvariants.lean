import BeamcProofs.Opt.Extracted.SroaApplicationLowering
/-
  Facts every call edit keeps, beyond lowering.

  A call edit changes neither the edited caller's header nor its entry
  parameters (`CallEdit.function_ready`), nor the module of any row
  (`CallEdit.same_modules`); it only adds calls of the worker, from the
  wrapper's module (`CallEdit.local_targets`). Any such fact carries along
  the whole call-edit chain (`CallChain.preserve`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- A function's entry parameters match its parameter types, which pass in
registers. -/
def FunctionReady (f : ssa.SsaFunction) : Prop :=
  (∀ entry, f.blocks.val[0]? = some entry →
    entry.params.val.length = f.param_types.val.length ∧ entry.params.val.length < 2 ^ 32) ∧
    RegisterParams f

/-- Every direct call of a selected row names an existing function of the
caller's module. -/
def LocalTargets (targets : Nat → Prop) (fs : Functions) : Prop :=
  ∀ g ∈ fs.val, ∀ row ∈ g.blocks.val, ∀ (dsts : Values) (callee : ssa.FuncId) (args : Values) fail,
    ssa.SsaInstr.CallDirect dsts callee args fail ∈ row.instrs.val → targets callee.val →
    ∃ h, fs.val[callee.val]? = some h ∧ h.mod_atom = g.mod_atom

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

section Edit

variable (edit : CallEdit before after gi fi wid arity tuple)
include edit

theorem CallEdit.function_ready (terms : TupleTerm before) (room : Room after)
    (ready : FunctionReady edit.caller) : FunctionReady edit.updated := by
  obtain ⟨length, _, rows⟩ := edit.rows edit.start_typed (edit.erased_typed terms (edit.caller_room room))
  have shape := edit.updated_shape
  obtain ⟨entries, ⟨reps, reps_⟩⟩ := ready
  refine ⟨fun entry at_ => ?_, reps, by rw [shape]; exact reps_⟩
  obtain ⟨original, originalAt, params, _⟩ := rows 0 entry at_
  rw [params, shape]
  exact entries original originalAt

theorem CallEdit.same_modules {c : Nat} {h : ssa.SsaFunction} (at_ : after.val[c]? = some h) :
    ∃ h0, before.val[c]? = some h0 ∧ h.mod_atom = h0.mod_atom := by
  by_cases atGi : c = gi.val
  · subst atGi
    rw [edit.updated_at] at at_
    cases Option.some.inj at_
    exact ⟨edit.caller, edit.callerAt, by rw [edit.updated_shape]⟩
  · rw [edit.other_at atGi] at at_
    exact ⟨h, at_, rfl⟩

theorem CallEdit.local_targets {targets : Nat → Prop} {m : U32} {params : alloc.vec.Vec ssa.ValType}
    (terms : TupleTerm before) (room : Room after) (local_ : CallersLocal before fi m)
    (worker : WorkerAt after wid m params arity) (selected : LocalTargets targets before) :
    LocalTargets targets after := by
  have transfer : ∀ {c : Nat} {g : ssa.SsaFunction} {h0 : ssa.SsaFunction}, before.val[c]? = some h0 →
      h0.mod_atom = g.mod_atom → ∃ h, after.val[c]? = some h ∧ h.mod_atom = g.mod_atom := by
    intro c g h0 at0 same
    by_cases atGi : c = gi.val
    · subst atGi
      rw [edit.callerAt] at at0
      cases Option.some.inj at0
      exact ⟨edit.updated, edit.updated_at, by rw [edit.updated_shape]; exact same⟩
    · exact ⟨h0, by rw [edit.other_at atGi]; exact at0, same⟩
  intro g member row rowMember dsts callee args fail inRow target
  rcases edit.after_member member with rfl | old
  · obtain ⟨_, _, rows⟩ := edit.rows edit.start_typed (edit.erased_typed terms (edit.caller_room room))
    obtain ⟨j, atJ⟩ := List.getElem?_of_mem rowMember
    obtain ⟨original, originalAt, _, _, instrs⟩ := rows j row atJ
    obtain ⟨x, subst, origin⟩ := instrs _ inRow
    obtain ⟨args', rfl⟩ := subst_call_direct subst dsts callee args fail rfl
    have updatedModule : edit.updated.mod_atom = edit.caller.mod_atom := by rw [edit.updated_shape]
    rcases origin with fromCaller | new
    · obtain ⟨h0, at0, same⟩ := selected edit.caller (List.mem_of_getElem? edit.callerAt) original
        (List.mem_of_getElem? originalAt) dsts callee args' fail fromCaller target
      rw [updatedModule]
      exact transfer at0 same
    · simp only [CallEdit.newCall, ssa.SsaInstr.CallDirect.injEq] at new
      obtain ⟨_, rfl, _, _⟩ := new
      obtain ⟨w, wAt, _, _, wModule, _⟩ := worker
      obtain ⟨ids, calleeFi, inOld, toFi⟩ := edit.caller_calls
      have callerModule := local_ edit.caller (List.mem_of_getElem? edit.callerAt) edit.old
        (List.mem_of_getElem? edit.oldAt) ids calleeFi edit.args edit.fail inOld toFi
      exact ⟨w, wAt, by rw [wModule, updatedModule, callerModule]⟩
  · obtain ⟨h0, at0, same⟩ := selected g old row rowMember dsts callee args fail inRow target
    exact transfer at0 same

end Edit

/-- **A fact the call edits keep holds along the chain.** -/
theorem CallChain.preserve {p0 : ssa.SsaProgram} {external : Exports} {m : U32}
    {params : alloc.vec.Vec ssa.ValType} (Q : Functions → Prop)
    (step : ∀ {b c : Functions} {gi tuple} (edit : CallEdit b c gi fi wid arity tuple),
      ChainReady p0 external fi wid m params arity b → Room c → Q b → Q c)
    {a c : Functions} (chain : CallChain fi wid arity a c)
    (widNe : (UScalar.cast .U32 wid : U32).val ≠ fi.val)
    (ready : ChainReady p0 external fi wid m params arity a) (holds : Q a) (room : Room c) : Q c := by
  revert room
  induction chain with
  | refl => exact fun _ => holds
  | tail earlier iteration other ih =>
    intro room
    have roomB := room.of_grows iteration.grows
    have readyB := earlier.ready widNe ready roomB
    cases iteration with
    | skip same => rw [same]; exact ih roomB
    | replace edit => exact step edit readyB room (ih roomB)

end BeamcProofs.Opt.Extracted.Sroa
