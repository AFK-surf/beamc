import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

/-!
# EXC-EDGE-LANDING: the row a production exception edge names (LV 12-14)

`exc_edge` (`lift.rs:2225`) appends one row for the innermost handler `(_, lab, is_catch)` of the
lifter's handler stack:
* a catch handler: `[CatchValue v]` then `Jump (ssa_of[block_of_label lab]) …`;
* a try handler: an empty trampoline `Jump (ssa_of[block_of_label lab]) …` (`trampoline`).

`exc_edge_row` reads that row off a successful run.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftExcEdge

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- The row `new_block` appends. -/
def newRow (t : U32) : ssa.SsaBlock :=
  { id := t, params := (alloc.vec.Vec.new ssa.ValId), instrs := (alloc.vec.Vec.new ssa.SsaInstr),
    term := ssa.SsaTerm.Unreachable }

/-- A fresh row sits after all earlier ones, and its number addresses it. -/
theorem new_block_row {before fresh : FnLift} {t : U32} (run : FnLift.new_block before = ok (t, fresh))
    (fits : before.blocks.val.length < 2 ^ 32) :
    fresh = { before with blocks := fresh.blocks } ∧ t.val = before.blocks.val.length ∧
      fresh.blocks.val = before.blocks.val ++ [newRow t] := by
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨blocks, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨rfl, by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt fits,
    BeamcProofs.Ssa.push_ok _ _ _ pushed⟩

/-- A fresh value is numbered by the count of the values before it. -/
theorem new_val_number {before after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (run : FnLift.new_val before ty = ok (id, after)) (fits : before.val_types.val.length < 2 ^ 32) :
    id.val = before.val_types.val.length := by
  unfold FnLift.new_val at run
  obtain ⟨types, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨last, minusOne, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have size := congrArg List.length (BeamcProofs.Ssa.push_ok _ _ _ pushed)
  rw [List.length_append, List.length_singleton] at size
  have offset := UScalar.sub_equiv (alloc.vec.Vec.len types) 1#usize
  rw [minusOne] at offset
  have total := offset.2.1
  change types.val.length = last.val + 1 at total
  have same : last.val = before.val_types.val.length := by omega
  rw [UScalar.cast_val_eq, same]
  exact Nat.mod_eq_of_lt fits

/-- **The row an exception edge names, with its edge arguments**: a catch row binds the caught value `v` and passes it
for X0; a try row passes the live registers. -/
theorem exc_edge_row_args {state after : FnLift} {input : LiftInput} {index : Usize} {e : ssa.BlockId}
    (run : FnLift.exc_edge state input index = ok (.Ok (some e), after))
    (fits : state.blocks.val.length < 2 ^ 32) :
    ∃ (y lab : U32) (isCatch : Bool) (b : Usize) (dst : U32) (args : alloc.vec.Vec ssa.ValId)
      (row : ssa.SsaBlock),
      state.hstack.val.getLast? = some (y, lab, isCatch) ∧
      FnLift.block_of_label state input lab index = ok (.Ok b) ∧
      state.ssa_of.val[b.val]? = some dst ∧ dst ≠ BeamcCore.Lift.ssa.program.NONE ∧
      e.val = state.blocks.val.length ∧ after.cur = state.cur ∧ after.ssa_of = state.ssa_of ∧
      after.hstack = state.hstack ∧
      after.blocks.val = state.blocks.val ++ [row] ∧ row.term = .Jump dst args ∧
      (isCatch = true → ∃ (d : alloc.vec.Vec ssa.ValId) (v : ssa.ValId) (host : FnLift),
        row.instrs.val = [.Prim d .CatchValue (alloc.vec.Vec.new ssa.ValId) none] ∧ d.val = [v] ∧
        host.regs = state.regs ∧ host.param_regs = state.param_regs ∧
        (state.val_types.val.length < 2 ^ 32 → v.val = state.val_types.val.length) ∧
        FnLift.edge_args host input b (some v) index = ok (.Ok args)) ∧
      (isCatch = false → row.instrs.val = [] ∧ FnLift.edge_args state input b none index = ok (.Ok args)) := by
  unfold FnLift.exc_edge at run
  simp only [alloc.vec.Vec.is_empty, bind_ok] at run
  split at run
  · cases (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective run)).1)
  obtain ⟨last, minusOne, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨y, lab, isCatch⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  have top : state.hstack.val.getLast? = some (y, lab, isCatch) := by
    have offset := UScalar.sub_equiv (alloc.vec.Vec.len state.hstack) 1#usize
    rw [minusOne] at offset
    have rawOffset := offset.2.1
    change state.hstack.val.length = last.val + 1 at rawOffset
    obtain ⟨inside, read⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
    rw [List.getLast?_eq_getElem?, show state.hstack.val.length - 1 = last.val by omega,
      List.getElem?_eq_getElem inside, read]
  simp only [uncurry_apply_pair] at run
  split at run
  · -- catch
    rename_i catchTrue
    obtain ⟨resolution, labelled, run⟩ := (bind_eq_ok _ _ _).mp run
    cases resolution with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok b =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨number, numberAt, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases (Prod.mk.inj (Result.ok_injective run)).1
      · rename_i present
        obtain ⟨⟨t, fresh⟩, added, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨v, named⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
        simp only [lift, bind_ok] at run
        obtain ⟨caught, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨edge, edgeRun, run⟩ := (bind_eq_ok _ _ _).mp run
        cases edge with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok args =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨number', numberAt', run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨row, put⟩, updated, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨some, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          obtain rfl := Option.some.inj (core.result.Result.Ok.inj some)
          obtain ⟨updInside, rowEq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ updated
          obtain ⟨freshShape, atEnd, rows⟩ := new_block_row added fits
          have namedShape := LiftRegisters.value_allocation_shape allocated
          unfold FnLift.emit_in at emitted
          simp only [lift, bind_ok] at emitted
          obtain ⟨⟨openRow, back⟩, opened, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
          obtain ⟨pushedInstrs, pushed, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
          obtain rfl := Result.ok_injective emitted
          obtain ⟨openInside, openEq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ opened
          have namedBlocks : named.blocks = fresh.blocks := by rw [namedShape]
          have namedOf : named.ssa_of = state.ssa_of := by rw [namedShape, freshShape]
          have numberSame : number' = number := by
            have a := (BeamcProofs.Ssa.vidx_ok _ _ _ numberAt').2
            have c := (BeamcProofs.Ssa.vidx_ok _ _ _ numberAt).2
            simp only [namedOf] at a
            exact a.trans c.symm
          subst numberSame
          obtain ⟨bIn, bRead⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ numberAt
          have tLen : (UScalar.cast .Usize t).val = state.blocks.val.length := by
            rw [BeamcProofs.Ssa.cast_usize, atEnd]
          have pushedEq := BeamcProofs.Ssa.push_ok _ _ _ pushed
          have openRowEq : openRow = newRow t := by
            rw [openEq]
            simp only [namedBlocks, rows, tLen, List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
          subst openRowEq
          refine ⟨y, lab, true, b, number', args,
            { id := t, params := (alloc.vec.Vec.new ssa.ValId), instrs := pushedInstrs,
              term := ssa.SsaTerm.Jump number' args },
            by rw [top, catchTrue], labelled, ?_, present, atEnd, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
          · rw [List.getElem?_eq_getElem bIn, bRead]
          · have h1 := congrArg FnLift.cur namedShape
            have h2 := congrArg FnLift.cur freshShape
            exact h1.trans h2
          · have h1 := congrArg FnLift.ssa_of namedShape
            have h2 := congrArg FnLift.ssa_of freshShape
            exact h1.trans h2
          · have h1 := congrArg FnLift.hstack namedShape
            have h2 := congrArg FnLift.hstack freshShape
            exact h1.trans h2
          · rw [rowEq]
            simp [alloc.vec.Vec.set_val_eq, namedBlocks, rows, tLen, newRow]
          · intro _
            refine ⟨_, v, _, pushedEq.trans (by simp [newRow] <;> rfl), rfl, ?_, ?_, ?_, edgeRun⟩
            · have h1 := congrArg FnLift.regs namedShape
              have h2 := congrArg FnLift.regs freshShape
              exact h1.trans h2
            · have h1 := congrArg FnLift.param_regs namedShape
              have h2 := congrArg FnLift.param_regs freshShape
              exact h1.trans h2
            · intro small
              have h1 := congrArg FnLift.val_types freshShape
              have sameTypes : fresh.val_types = state.val_types := h1
              rw [← sameTypes] at small ⊢
              exact new_val_number allocated small
          · intro h; cases h
  · rename_i catchFalse
    have isFalse : isCatch = false := by simpa using catchFalse
    obtain ⟨⟨made, made'⟩, jump, run⟩ := (bind_eq_ok _ _ _).mp run
    cases made with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok edge =>
      simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨some, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain rfl := Option.some.inj (core.result.Result.Ok.inj some)
      unfold FnLift.trampoline at jump
      obtain ⟨resolution, targeted, jump⟩ := (bind_eq_ok _ _ _).mp jump
      cases resolution with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at jump
      | Ok destination =>
        obtain ⟨dst, args⟩ := destination
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at jump
        obtain ⟨⟨t, fresh⟩, added, jump⟩ := (bind_eq_ok _ _ _).mp jump
        simp only [lift, bind_ok] at jump
        obtain ⟨⟨row, put⟩, updated, jump⟩ := (bind_eq_ok _ _ _).mp jump
        obtain ⟨tEq, rfl⟩ := Prod.mk.inj (Result.ok_injective jump)
        obtain rfl := core.result.Result.Ok.inj tEq
        obtain ⟨updInside, rowEq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ updated
        obtain ⟨freshShape, atEnd, rows⟩ := new_block_row added fits
        have tLen : (UScalar.cast .Usize t).val = state.blocks.val.length := by
          rw [BeamcProofs.Ssa.cast_usize, atEnd]
        unfold FnLift.target at targeted
        obtain ⟨r, labelled, targeted⟩ := (bind_eq_ok _ _ _).mp targeted
        cases r with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at targeted
        | Ok b =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at targeted
          obtain ⟨number, numberAt, targeted⟩ := (bind_eq_ok _ _ _).mp targeted
          split at targeted
          · obtain ⟨_, _, targeted⟩ := (bind_eq_ok _ _ _).mp targeted
            cases Result.ok_injective targeted
          · rename_i present
            obtain ⟨r1, edgeRun, targeted⟩ := (bind_eq_ok _ _ _).mp targeted
            cases r1 with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at targeted
            | Ok a =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at targeted
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective targeted))
              obtain ⟨bIn, bRead⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ numberAt
              refine ⟨y, lab, false, b, number, a, { newRow t with term := ssa.SsaTerm.Jump number a },
                by rw [top, isFalse], labelled, ?_, present, atEnd, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
              · rw [List.getElem?_eq_getElem bIn, bRead]
              · have h2 := congrArg FnLift.cur freshShape
                exact h2
              · have h2 := congrArg FnLift.ssa_of freshShape
                exact h2
              · have h2 := congrArg FnLift.hstack freshShape
                exact h2
              · rw [rowEq]
                simp [alloc.vec.Vec.set_val_eq, rows, tLen, newRow]
              · intro h; cases h
              · intro _; exact ⟨rfl, edgeRun⟩

/-- **The row an exception edge names.** -/
theorem exc_edge_row {state after : FnLift} {input : LiftInput} {index : Usize} {e : ssa.BlockId}
    (run : FnLift.exc_edge state input index = ok (.Ok (some e), after))
    (fits : state.blocks.val.length < 2 ^ 32) :
    ∃ (y lab : U32) (isCatch : Bool) (b : Usize) (dst : U32) (args : alloc.vec.Vec ssa.ValId)
      (row : ssa.SsaBlock),
      state.hstack.val.getLast? = some (y, lab, isCatch) ∧
      FnLift.block_of_label state input lab index = ok (.Ok b) ∧
      state.ssa_of.val[b.val]? = some dst ∧ dst ≠ BeamcCore.Lift.ssa.program.NONE ∧
      e.val = state.blocks.val.length ∧ after.cur = state.cur ∧ after.ssa_of = state.ssa_of ∧
      after.hstack = state.hstack ∧
      after.blocks.val = state.blocks.val ++ [row] ∧ row.term = .Jump dst args ∧
      (isCatch = true → ∃ d, row.instrs.val = [.Prim d .CatchValue (alloc.vec.Vec.new ssa.ValId) none]) ∧
      (isCatch = false → row.instrs.val = []) := by
  obtain ⟨y, lab, isCatch, b, dst, args, row, top, labelled, dstAt, present, number, cur, numbers, stack, rows, term,
    catchRow, tryRow⟩ := exc_edge_row_args run fits
  refine ⟨y, lab, isCatch, b, dst, args, row, top, labelled, dstAt, present, number, cur, numbers, stack, rows, term,
    fun isTrue => ?_, fun isFalse => (tryRow isFalse).1⟩
  obtain ⟨d, _, _, instrs, _⟩ := catchRow isTrue
  exact ⟨d, instrs⟩

/-! ## A `try_case` dispatch appends the exception read to the open row -/

theorem get_exception_shape {cls reason stacktrace : ssa.ValId} {instruction : ssa.SsaInstr}
    (run : ssa.lift.get_exception_instr cls reason stacktrace = ok instruction) :
    ∃ dsts : alloc.vec.Vec ssa.ValId, instruction = .Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none := by
  unfold ssa.lift.get_exception_instr at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dsts, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨dsts, (Result.ok_injective run).symm⟩

/-- **`try_case` appends `GetException` to the open row.** -/
theorem try_case_row {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 106#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after))
    {c : U32} (active : state.cur = some c) {row : ssa.SsaBlock} (atRow : state.blocks.val[c.val]? = some row) :
    ∃ next dsts, after.blocks.val[c.val]? = some next ∧ after.cur = some c ∧
      next.instrs.val = row.instrs.val ++ [.Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none] := by
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
  unfold FnLift.lift_instr at run
  rw [read, bind_ok, opcode] at run
  change (do
    let (result, next) ← FnLift.lift_exception state input (alloc.vec.Vec.deref ins.args) 106#u16 index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame CompileError) residual
      ok (err, next)) = _ at run
  obtain ⟨⟨outcome, next⟩, dispatch, run⟩ := (bind_eq_ok _ _ _).mp run
  cases outcome with
  | Err reason =>
    change Std.bind
      (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err reason))) _ = _ at run
    simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    cases value
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run
    rw [bind_ok] at run
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
    change FnLift.lift_exception state input (alloc.vec.Vec.deref ins.args) 106#u16 index = _ at dispatch
    simp only [FnLift.lift_exception] at dispatch
    obtain ⟨arg, _, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    obtain ⟨slot, _, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    obtain ⟨cleared, clearRun, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    have clearedShape : cleared.blocks = state.blocks ∧ cleared.cur = state.cur := by
      cases slot with
      | none => obtain rfl := (Result.ok_injective clearRun).symm; exact ⟨rfl, rfl⟩
      | some r =>
        simp only [bind_ok, lift] at clearRun
        obtain ⟨⟨_, put⟩, _, clearRun⟩ := (bind_eq_ok _ _ _).mp clearRun
        obtain rfl := (Result.ok_injective clearRun).symm
        exact ⟨rfl, rfl⟩
    obtain ⟨⟨outcome, popped⟩, stack, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
    cases outcome with
    | Err reason =>
      change Std.bind
        (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err reason))) _ = _ at dispatch
      simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at dispatch
    | Ok value =>
      cases value
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at dispatch
      rw [bind_ok] at dispatch
      obtain ⟨⟨cls, first⟩, classRun, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨⟨reason, second⟩, reasonRun, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨⟨stacktrace, allocated⟩, traceRun, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨readException, build, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨emitted, emit, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨clobbered, clear, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨⟨_, putX0⟩, wroteX0, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ wroteX0
      obtain ⟨⟨_, putX1⟩, wroteX1, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ wroteX1
      obtain ⟨⟨_, putX2⟩, wroteX2, dispatch⟩ := (bind_eq_ok _ _ _).mp dispatch
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ wroteX2
      have shape := (Prod.mk.inj (Result.ok_injective dispatch)).2.symm
      have poppedFields := (LiftFrame.apply_hstack_fields stack).1
      have allocation : allocated = { popped with val_types := allocated.val_types } := by
        conv => lhs; rw [LiftRegisters.value_allocation_shape traceRun]
        rw [LiftRegisters.value_allocation_shape reasonRun, LiftRegisters.value_allocation_shape classRun]
      have allocBlocks : allocated.blocks = state.blocks := by
        have a := congrArg FnLift.blocks allocation
        have b := congrArg FnLift.blocks poppedFields
        exact a.trans (b.trans clearedShape.1)
      have allocCur : allocated.cur = some c := by
        have a := congrArg FnLift.cur allocation
        have b := congrArg FnLift.cur poppedFields
        exact a.trans (b.trans (clearedShape.2.trans active))
      obtain ⟨emitShape, blocks⟩ := LiftLiteral.emit_fields emit
      rw [allocCur] at blocks
      obtain ⟨original, instrs, found, updated, appended⟩ := blocks
      rw [allocBlocks, atRow] at found
      obtain rfl := Option.some.inj found
      obtain ⟨clobShape, _⟩ := LiftFrame.clobber_x_fields clear
      obtain ⟨dsts, rfl⟩ := get_exception_shape build
      have inside := (List.getElem?_eq_some_iff.mp atRow).1
      refine ⟨{ row with instrs }, dsts, ?_, ?_, appended⟩
      · have cb := congrArg FnLift.blocks clobShape
        rw [shape]
        change clobbered.blocks.val[c.val]? = _
        rw [cb]
        change emitted.blocks.val[c.val]? = _
        rw [updated, allocBlocks, List.getElem?_set_self inside]
      · have cc := congrArg FnLift.cur clobShape
        have ec := congrArg FnLift.cur emitShape
        rw [shape]
        change clobbered.cur = _
        rw [cc]
        change emitted.cur = _
        rw [ec]
        exact allocCur

end BeamcProofs.Sim.BeamToSsa.LiftExcEdge
