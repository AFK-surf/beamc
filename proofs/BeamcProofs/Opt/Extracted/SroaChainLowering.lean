import BeamcProofs.Opt.Extracted.SroaCallSite
/-
  Every program along the call edits of one SROA application lowers.

  The call edits keep a few facts about the functions they edit: every
  projection destination is a `Term` value (`TupleTerm`), every direct call
  of the wrapper's row comes from the wrapper's module (`CallersLocal`), the
  worker keeps its header at its row (`WorkerAt`), and no value table grows
  past the 32-bit value ids (`Room`). With these, each edit keeps the
  program lowering (`CallIteration.step`), and so does the whole chain
  (`CallChain.lowering`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (read_row open_row written_row Values Blocks Functions Instructions)
open BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- The identity table maps each index to itself. -/
theorem identity_subst_entries {count : Usize} {table : Values}
    (created : opt.rewrite.identity_subst count = ok table) :
    ∀ (i : Nat) entry, table.val[i]? = some entry → entry.val = i % 2 ^ 32 := by
  unfold opt.rewrite.identity_subst opt.rewrite.identity_subst_loop at created
  refine Extracted.loop_partial _
    (fun (values, index) => values.val.length = index.val ∧
      ∀ (i : Nat) entry, values.val[i]? = some entry → entry.val = i % 2 ^ 32)
    (fun values => ∀ (i : Nat) entry, values.val[i]? = some entry → entry.val = i % 2 ^ 32)
    ?_ _ ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ _ created
  rintro ⟨values, index⟩ ⟨length, entries⟩
  constructor
  · intro result finished
    simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · cases ControlFlow.done.inj (Result.ok_injective finished)
      exact entries
  · rintro ⟨next, later⟩ step
    simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at step
    split at step
    · obtain ⟨pushedValues, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨incremented, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      have eqs := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at eqs
      obtain ⟨rfl, rfl⟩ := eqs
      have incVal : incremented.val = index.val + 1 := by
        have spec := UScalar.add_equiv index 1#usize
        rw [inc] at spec
        simp at spec
        simpa using spec.2.1
      refine ⟨by rw [push_ok _ _ _ pushed]; simp [length, incVal], fun i entry found => ?_⟩
      rw [push_ok _ _ _ pushed, List.getElem?_append] at found
      split at found
      · exact entries i entry found
      · rename_i beyond
        rw [List.getElem?_singleton] at found
        split at found
        · cases Option.some.inj found
          rw [UScalar.cast_val_eq]
          congr 1
          omega
        · cases found
    · cases Result.ok_injective step

/-- Every projection destination is a `Term` value. -/
def TupleTerm (fs : Functions) : Prop :=
  ∀ g ∈ fs.val, ∀ row ∈ g.blocks.val, ∀ (dst src : ssa.ValId) (index : U32),
    ssa.SsaInstr.TupleGet dst src index ∈ row.instrs.val → g.val_types.val[dst.val]? = some .Term

/-- Every direct call of row `fi` comes from a function of module `m`. -/
def CallersLocal (fs : Functions) (fi : Usize) (m : U32) : Prop :=
  ∀ g ∈ fs.val, ∀ row ∈ g.blocks.val, ∀ (dsts : Values) (callee : ssa.FuncId) (args : Values) fail,
    ssa.SsaInstr.CallDirect dsts callee args fail ∈ row.instrs.val → callee.val = fi.val → g.mod_atom = m

/-- The worker of module `m` with parameters `params` sits at row `wid`. -/
def WorkerAt (fs : Functions) (wid : Usize) (m : U32) (params : alloc.vec.Vec ssa.ValType) (arity : U32) : Prop :=
  ∃ worker, fs.val[(UScalar.cast .U32 wid : U32).val]? = some worker ∧ worker.id = UScalar.cast .U32 wid ∧
    worker.conv = .UnboxedWorker ∧ worker.mod_atom = m ∧ worker.ret_types.val.length = arity.val ∧
    worker.param_types = params ∧ RegisterParams worker

/-- Every value table leaves room below the 32-bit value ids. -/
def Room (fs : Functions) : Prop := ∀ g ∈ fs.val, g.val_types.val.length ≤ 2 ^ 32

/-- Rows keep their place and value tables only grow. -/
def Grows (fs fs' : Functions) : Prop :=
  ∀ (i : Nat) g, fs.val[i]? = some g →
    ∃ g', fs'.val[i]? = some g' ∧ g.val_types.val.length ≤ g'.val_types.val.length

theorem Grows.refl (fs : Functions) : Grows fs fs := fun _ g at_ => ⟨g, at_, Nat.le_refl _⟩

theorem Grows.trans {a b c : Functions} (ab : Grows a b) (bc : Grows b c) : Grows a c := by
  intro i g at_
  obtain ⟨g', at', le'⟩ := ab i g at_
  obtain ⟨g'', at'', le''⟩ := bc i g' at'
  exact ⟨g'', at'', le'.trans le''⟩

theorem Room.of_grows {a b : Functions} (room : Room b) (grows : Grows a b) : Room a := by
  intro g member
  obtain ⟨i, at_⟩ := List.getElem?_of_mem member
  obtain ⟨g', at', le⟩ := grows i g at_
  exact le.trans (room g' (List.mem_of_getElem? at'))

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

theorem CallEdit.grows (edit : CallEdit before after gi fi wid arity tuple) : Grows before after := by
  intro i g at_
  rw [edit.after_set]
  by_cases atGi : i = gi.val
  · subst atGi
    rw [edit.callerAt] at at_
    cases Option.some.inj at_
    refine ⟨edit.updated, List.getElem?_set_self (List.getElem?_eq_some_iff.mp edit.callerAt).1, ?_⟩
    rw [edit.updated_types, edit.current_shape.2.1]
    simp
  · exact ⟨g, by rw [List.getElem?_set_ne (Ne.symm atGi)]; exact at_, Nat.le_refl _⟩

theorem CallIteration.grows {b c : Functions} {gi : Usize} (step : CallIteration b c gi fi wid arity) : Grows b c := by
  cases step with
  | skip same => rw [same]; exact Grows.refl _
  | replace edit => exact edit.grows

theorem CallChain.grows {a c : Functions} (chain : CallChain fi wid arity a c) : Grows a c := by
  induction chain with
  | refl => exact Grows.refl _
  | tail _ step _ ih => exact ih.trans step.grows

/-- The identity table respects value types. -/
theorem CallEdit.start_typed (edit : CallEdit before after gi fi wid arity tuple) :
    TableRespects edit.types edit.substBefore := by
  intro id entry found
  have value := identity_subst_entries edit.initialSubst id.val entry found
  have small : id.val < 2 ^ 32 := by have := id.hBounds; simpa [UScalarTy.numBits] using this
  rw [Nat.mod_eq_of_lt small] at value
  rw [UScalar.eq_of_val_eq value]

/-- Dropped projections and the fresh results they map to are all `Term`. -/
theorem CallEdit.erased_typed (edit : CallEdit before after gi fi wid arity tuple) (terms : TupleTerm before)
    (room : edit.caller.val_types.val.length + arity.val ≤ 2 ^ 32) :
    ∀ dst index value, (∃ row ∈ edit.replaced.val, ssa.SsaInstr.TupleGet dst tuple index ∈ row.instrs.val) →
      edit.results.val[index.val]? = some value → edit.types dst = edit.types value := by
  rintro dst index value ⟨row, rowMember, member⟩ found
  obtain ⟨j, atJ⟩ := List.getElem?_of_mem rowMember
  obtain ⟨original, originalAt, _, members⟩ := edit.replaced_rows atJ
  have fromCaller : ssa.SsaInstr.TupleGet dst tuple index ∈ original.instrs.val := by
    rcases members _ member with old | new
    · exact old
    · cases new
  have dstTerm := terms edit.caller (List.mem_of_getElem? edit.callerAt) original
    (List.mem_of_getElem? originalAt) dst tuple index fromCaller
  obtain ⟨_, types, ids⟩ := edit.current_shape
  have count := edit.allocations.count
  have indexBound := (List.getElem?_eq_some_iff.mp found).1
  have valueId := ids index.val value found
  rw [Nat.mod_eq_of_lt (by omega)] at valueId
  simp only [CallEdit.types, types]
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp dstTerm).1, dstTerm, valueId,
    List.getElem?_append_right (by omega)]
  simp [List.getElem?_replicate]
  omega

/-- Substituting uses keeps a projection's destination and index. -/
theorem subst_tuple_get {x y : ssa.SsaInstr} {table : Slice ssa.ValId}
    (rewrite : opt.ir.instr_subst_uses x table = ok y) :
    ∀ dst src index, y = .TupleGet dst src index → ∃ src', x = .TupleGet dst src' index := by
  cases x
  case MakeFun dst id free =>
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at rewrite
    change Std.bind (opt.ir.r_all _ table) _ = _ at rewrite
    rw [bind_eq_ok] at rewrite
    obtain ⟨_, _, rewrite⟩ := rewrite
    cases Result.ok_injective rewrite
    intro _ _ _ same; cases same
  case RecvWait v exit =>
    cases v with
    | none =>
      simp only [opt.ir.instr_subst_uses] at rewrite
      cases Result.ok_injective rewrite
      intro _ _ _ same; cases same
    | some t =>
      simp only [opt.ir.instr_subst_uses, bind_eq_ok] at rewrite
      obtain ⟨_, _, rewrite⟩ := rewrite
      cases Result.ok_injective rewrite
      intro _ _ _ same; cases same
  all_goals simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at rewrite
  all_goals
    repeat' first
      | obtain ⟨_, changed, rewrite⟩ := rewrite
      | change Std.bind (opt.ir.r_all _ table) _ = _ at rewrite
        rw [bind_eq_ok] at rewrite
    cases Result.ok_injective rewrite
  all_goals intro _ _ _ same
  all_goals first | (cases same; exact ⟨_, rfl⟩) | cases same

/-- Substituting uses keeps a direct call's callee and destinations. -/
theorem subst_call_direct {x y : ssa.SsaInstr} {table : Slice ssa.ValId}
    (rewrite : opt.ir.instr_subst_uses x table = ok y) :
    ∀ dsts callee args fail, y = .CallDirect dsts callee args fail →
      ∃ args', x = .CallDirect dsts callee args' fail := by
  cases x
  case MakeFun dst id free =>
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at rewrite
    change Std.bind (opt.ir.r_all _ table) _ = _ at rewrite
    rw [bind_eq_ok] at rewrite
    obtain ⟨_, _, rewrite⟩ := rewrite
    cases Result.ok_injective rewrite
    intro _ _ _ _ same; cases same
  case RecvWait v exit =>
    cases v with
    | none =>
      simp only [opt.ir.instr_subst_uses] at rewrite
      cases Result.ok_injective rewrite
      intro _ _ _ _ same; cases same
    | some t =>
      simp only [opt.ir.instr_subst_uses, bind_eq_ok] at rewrite
      obtain ⟨_, _, rewrite⟩ := rewrite
      cases Result.ok_injective rewrite
      intro _ _ _ _ same; cases same
  all_goals simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at rewrite
  all_goals
    repeat' first
      | obtain ⟨_, changed, rewrite⟩ := rewrite
      | change Std.bind (opt.ir.r_all _ table) _ = _ at rewrite
        rw [bind_eq_ok] at rewrite
    cases Result.ok_injective rewrite
  all_goals intro _ _ _ _ same
  all_goals first | (cases same; exact ⟨_, rfl⟩) | cases same

/-- The wrapper's row has parameters `params`. -/
def FiParams (fs : Functions) (fi : Usize) (params : alloc.vec.Vec ssa.ValType) : Prop :=
  ∀ f, fs.val[fi.val]? = some f → f.param_types = params

section Edit

variable (edit : CallEdit before after gi fi wid arity tuple)
include edit

theorem CallEdit.after_member {g : ssa.SsaFunction} (member : g ∈ after.val) :
    g = edit.updated ∨ g ∈ before.val := by
  rw [edit.after_set] at member
  rcases List.mem_or_eq_of_mem_set member with old | new
  · exact .inr old
  · exact .inl new

theorem CallEdit.updated_at : after.val[gi.val]? = some edit.updated := by
  rw [edit.after_set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp edit.callerAt).1]

theorem CallEdit.other_at {j : Nat} (other : j ≠ gi.val) : after.val[j]? = before.val[j]? := by
  rw [edit.after_set, List.getElem?_set_ne (Ne.symm other)]

/-- The caller's own room, read off the edited table. -/
theorem CallEdit.caller_room (room : Room after) : edit.caller.val_types.val.length + arity.val ≤ 2 ^ 32 := by
  have bound := room edit.updated (List.mem_of_getElem? edit.updated_at)
  rw [edit.updated_types, edit.current_shape.2.1] at bound
  simpa [edit.allocations.count] using bound

/-- The replaced call is a call of the wrapper's row from the caller. -/
theorem CallEdit.caller_calls :
    ∃ ids callee, ssa.SsaInstr.CallDirect ids callee edit.args edit.fail ∈ edit.old.instrs.val ∧
      callee.val = fi.val := by
  obtain ⟨ids, callee, _, shape⟩ := edit.onlyResult
  obtain ⟨_, _, rowAt, instrAt, direct⟩ := edit.location
  rw [edit.oldAt] at rowAt
  cases Option.some.inj rowAt
  rw [edit.originalAt] at instrAt
  cases Option.some.inj instrAt
  obtain ⟨_, callee', _, _, instrShape, toFi, _⟩ := direct_result_sound direct
  rw [shape] at instrShape
  cases instrShape
  refine ⟨ids, callee, ?_, by rw [← toFi]; simp⟩
  rw [← shape]
  exact List.mem_of_getElem? edit.originalAt

theorem CallEdit.tuple_term (terms : TupleTerm before) (room : Room after) : TupleTerm after := by
  intro g member row rowMember dst src index inRow
  rcases edit.after_member member with rfl | old
  · obtain ⟨_, _, rows⟩ := edit.rows edit.start_typed (edit.erased_typed terms (edit.caller_room room))
    obtain ⟨j, atJ⟩ := List.getElem?_of_mem rowMember
    obtain ⟨original, originalAt, _, _, instrs⟩ := rows j row atJ
    obtain ⟨x, subst, origin⟩ := instrs _ inRow
    obtain ⟨src', rfl⟩ := subst_tuple_get subst dst src index rfl
    rcases origin with fromCaller | new
    · have typed := terms edit.caller (List.mem_of_getElem? edit.callerAt) original
        (List.mem_of_getElem? originalAt) dst src' index fromCaller
      rw [edit.updated_types, edit.current_shape.2.1,
        List.getElem?_append_left (List.getElem?_eq_some_iff.mp typed).1, typed]
    · simp [CallEdit.newCall] at new
  · exact terms g old row rowMember dst src index inRow

theorem CallEdit.callers_local {m : U32} (terms : TupleTerm before) (room : Room after)
    (local_ : CallersLocal before fi m) (widNe : (UScalar.cast .U32 wid : U32).val ≠ fi.val) :
    CallersLocal after fi m := by
  intro g member row rowMember dsts callee args fail inRow toFi
  rcases edit.after_member member with rfl | old
  · obtain ⟨_, _, rows⟩ := edit.rows edit.start_typed (edit.erased_typed terms (edit.caller_room room))
    obtain ⟨j, atJ⟩ := List.getElem?_of_mem rowMember
    obtain ⟨original, originalAt, _, _, instrs⟩ := rows j row atJ
    obtain ⟨x, subst, origin⟩ := instrs _ inRow
    obtain ⟨args', rfl⟩ := subst_call_direct subst dsts callee args fail rfl
    rcases origin with fromCaller | new
    · rw [edit.updated_shape]
      exact local_ edit.caller (List.mem_of_getElem? edit.callerAt) original (List.mem_of_getElem? originalAt)
        dsts callee args' fail fromCaller toFi
    · simp only [CallEdit.newCall, ssa.SsaInstr.CallDirect.injEq] at new
      obtain ⟨_, rfl, _, _⟩ := new
      exact (widNe toFi).elim
  · exact local_ g old row rowMember dsts callee args fail inRow toFi

theorem CallEdit.worker_at {m : U32} {params : alloc.vec.Vec ssa.ValType} (worker : WorkerAt before wid m params arity) :
    WorkerAt after wid m params arity := by
  obtain ⟨w, at_, ident, conv, modAtom, results, sameParams, registers⟩ := worker
  by_cases same : (UScalar.cast .U32 wid : U32).val = gi.val
  · rw [same, edit.callerAt] at at_
    cases Option.some.inj at_
    have shape := edit.updated_shape
    refine ⟨edit.updated, by rw [same]; exact edit.updated_at, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [shape]; exact ident
    · rw [shape]; exact conv
    · rw [shape]; exact modAtom
    · rw [shape]; exact results
    · rw [shape]; exact sameParams
    · obtain ⟨reps, reps_⟩ := registers
      exact ⟨reps, by rw [shape]; exact reps_⟩
  · exact ⟨w, by rw [edit.other_at same]; exact at_, ident, conv, modAtom, results, sameParams, registers⟩

theorem CallEdit.fi_params {params : alloc.vec.Vec ssa.ValType} (other : gi.val ≠ fi.val)
    (fiParams : FiParams before fi params) : FiParams after fi params := by
  intro f at_
  rw [edit.other_at (Ne.symm other)] at at_
  exact fiParams f at_

/-- **One call edit keeps the program lowering.** -/
theorem CallEdit.lowering {m : U32} {params : alloc.vec.Vec ssa.ValType} {p0 : ssa.SsaProgram} {external : Exports}
    {source : Program} (lowered : program (funIndex := none) { p0 with functions := before } external = some source)
    (terms : TupleTerm before) (room : Room after) (local_ : CallersLocal before fi m)
    (worker : WorkerAt after wid m params arity) (fiParams : FiParams before fi params) :
    ∃ target, program (funIndex := none) { p0 with functions := after } external = some target := by
  obtain ⟨w, at_, ident, conv, modAtom, results, sameParams, registers⟩ := worker
  obtain ⟨ids, callee, inOld, toFi⟩ := edit.caller_calls
  have callerModule := local_ edit.caller (List.mem_of_getElem? edit.callerAt) edit.old
    (List.mem_of_getElem? edit.oldAt) ids callee edit.args edit.fail inOld toFi
  exact edit.program_lowering lowered edit.start_typed (edit.erased_typed terms (edit.caller_room room))
    (fun base entry => edit.new_call_lowering lowered at_ ident conv (by rw [modAtom, callerModule])
      (fun f fAt => by rw [sameParams, fiParams f fAt]) results registers base entry)

end Edit

/-- What a program along the call edits keeps. -/
structure ChainReady (p0 : ssa.SsaProgram) (external : Exports) (fi wid : Usize) (m : U32)
    (params : alloc.vec.Vec ssa.ValType) (arity : U32) (fs : Functions) : Prop where
  lowers : ∃ source, program (funIndex := none) { p0 with functions := fs } external = some source
  terms : TupleTerm fs
  local_ : CallersLocal fs fi m
  worker : WorkerAt fs wid m params arity
  fiParams : FiParams fs fi params

theorem CallIteration.ready {p0 : ssa.SsaProgram} {external : Exports} {m : U32}
    {params : alloc.vec.Vec ssa.ValType} {b c : Functions} {gi : Usize} (step : CallIteration b c gi fi wid arity)
    (other : gi.val ≠ fi.val) (widNe : (UScalar.cast .U32 wid : U32).val ≠ fi.val)
    (ready : ChainReady p0 external fi wid m params arity b) (room : Room c) :
    ChainReady p0 external fi wid m params arity c := by
  cases step with
  | skip same => rw [same]; exact ready
  | replace edit =>
    obtain ⟨⟨source, lowered⟩, terms, local_, worker, fiParams⟩ := ready
    have worker' := edit.worker_at worker
    exact ⟨edit.lowering lowered terms room local_ worker' fiParams, edit.tuple_term terms room,
      edit.callers_local terms room local_ widNe, worker', edit.fi_params other fiParams⟩

/-- **Every program along the call edits lowers.** -/
theorem CallChain.ready {p0 : ssa.SsaProgram} {external : Exports} {m : U32}
    {params : alloc.vec.Vec ssa.ValType} {a c : Functions} (chain : CallChain fi wid arity a c)
    (widNe : (UScalar.cast .U32 wid : U32).val ≠ fi.val)
    (ready : ChainReady p0 external fi wid m params arity a) (room : Room c) :
    ChainReady p0 external fi wid m params arity c := by
  revert room
  induction chain with
  | refl => exact fun _ => ready
  | tail _ step other ih =>
    intro room
    exact step.ready other widNe (ih (room.of_grows step.grows)) room

end BeamcProofs.Opt.Extracted.Sroa
