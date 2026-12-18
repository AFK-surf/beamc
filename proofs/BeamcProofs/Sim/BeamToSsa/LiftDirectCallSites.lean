import BeamcProofs.Sim.BeamToSsa.LiftContinuationTransfer
import BeamcProofs.Sim.BeamToSsa.LiftStartParams
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Opt.Extracted.LiftCalls

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- An active cursor inside its block is followed by a successful run of the
production dispatcher. The schedule cannot have ended there. -/
theorem LinkedLift.emitsIn_dispatch {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index : Usize} {state : FnLift} {current : U32} {stop : Usize}
    (emission : lifted.emitsIn block index state) (active : state.cur = some current)
    (stopAt : state.bend.val[block.val]? = some stop) (within : index < stop) :
    ∃ skip after, FnLift.lift_instr state lifted.input index block = ok (.Ok skip, after) := by
  obtain ⟨_, _, _, _, finish, _, _, _, _, _, _, remaining, last⟩ := emission
  rcases remaining.first with equal | ⟨⟨after, _⟩, skip, _, dispatch, _, _⟩
  · subst finish
    have stopIndexed := LiftRegisters.indexed_of_getElem? state.bend block stop stopAt
    simp only [FnLift.lift_block_loop2.body, stopIndexed, bind_ok,
      ite_eq_left within, active, Aeneas.Std.core.option.Option.is_some] at last
    obtain ⟨⟨result, after⟩, dispatch, last⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp last
    cases result with
    | Ok skip => exact ⟨skip, after, dispatch⟩
    | Err _ =>
      simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
        Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at last
  · exact ⟨skip, after, dispatch⟩

open LiftEmissionGrowth (count RowsGrow)
open LiftLiteral (ParamsBelow)

/-- Everything emitted before a cursor survives to the end of the function. -/
theorem LinkedLift.emitsIn_retained {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index : Usize} {state : FnLift} (emission : lifted.emitsIn block index state) :
    RowsGrow state.blocks.val lifted.emitted.blocks.val := by
  obtain ⟨_, _, _, _, _, _, _, _, suffix, _, _, remaining, last⟩ := emission
  exact (LiftEmissionGrowth.emission_steps_grow remaining).rows.trans
    ((LiftEmissionGrowth.block_finish_grows last).rows.trans (LiftEmissionGrowth.function_steps_grow suffix).2.2)

/-- Block parameters are numbered before emission starts. Every other live
name was allocated since the block began, so all of them are below the count. -/
theorem LinkedLift.emitsIn_names {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index : Usize} {state : FnLift} (emission : lifted.emitsIn block index state) :
    ∀ (i : Nat) id, state.regs.val[i]? = some (some id) → id.val < count state := by
  obtain ⟨_, blockIn, _, start, _, prefixSteps, _, _, _, initialized, before, _, _⟩ := emission
  obtain ⟨_, prefixValues, prefixRows⟩ := LiftEmissionGrowth.function_steps_grow prefixSteps
  have atBlock := lifted.startNamed.grow prefixRows prefixValues
  obtain ⟨_, values, blocks, row, member, params⟩ := LiftEmissionGrowth.block_start_fields initialized
  have grown := LiftEmissionGrowth.emission_steps_grow before
  have startCount : count start.1 = count blockIn := by simp only [count, values]
  intro i id bound
  have named := grown.names (count state) (fun j other live => by
    have below := atBlock row member other (params j other live)
    have more := grown.values
    change other.val < max (count state) (count start.1)
    simp only [count] at more below startCount ⊢
    omega) i id bound
  simpa using named

end BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcCore.Lift.ssa.program (lift_program)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted
open LiftLiteral (ParamsBelow)

variable {World : Type}

/-- What one successful production non-tail call to a direct callee (a local CALL, or a CALL_EXT
whose import the lifter links to a function) emitted: the SSA argument names, the exception edge,
the result name, and the call row. -/
structure CallEmission (state after : FnLift) (input : LiftInput) (arity : U64) where
  callee : ssa.FuncId
  args : alloc.vec.Vec ssa.ValId
  dsts : alloc.vec.Vec ssa.ValId
  handler : Option ssa.BlockId
  dst : ssa.ValId
  exceptional : FnLift
  allocated : FnLift
  emitted : FnLift
  clobbered : FnLift
  collected : ssa.lift.collect_call_args (alloc.vec.Vec.deref state.regs) (UScalar.cast .U32 arity) = ok (.Ok args)
  edge : ∃ index, FnLift.exc_edge state input index = ok (.Ok handler, exceptional)
  fresh : FnLift.new_val exceptional .Term = ok (dst, allocated)
  result : dsts.val = [dst]
  emit : FnLift.emit allocated (.CallDirect dsts callee args handler) = ok emitted
  clobber : FnLift.clobber_x emitted = ok clobbered
  width : 0 < clobbered.regs.val.length
  finish : after = { clobbered with regs := clobbered.regs.set 0#usize (some dst) }

/-- What one successful production CALL dispatch selected: the call emission and the linked
function of its label. -/
structure LocalCallRun (state after : FnLift) (input : LiftInput) (arity : U64) (label : U32)
    extends CallEmission state after input arity where
  labelAt : input.mc.label_func.val[label.val]? = some callee
  named : callee ≠ BeamcCore.Lift.ssa.program.NONE

private theorem local_callee_row {state : FnLift} {input : LiftInput} {label : U32} {index : Usize}
    {callee : ssa.FuncId} (run : FnLift.local_callee state input label index = ok (.Ok callee)) :
    input.mc.label_func.val[label.val]? = some callee ∧ callee ≠ BeamcCore.Lift.ssa.program.NONE := by
  simp only [FnLift.local_callee, lift, bind_ok] at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  · obtain ⟨id, read, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    · rename_i named
      rw [read, bind_ok] at run
      obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
      obtain ⟨inside, value⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
      refine ⟨?_, named⟩
      rw [← BeamcProofs.Ssa.cast_usize label, List.getElem?_eq_getElem inside, value]

/-- `x_args` returns what `collect_call_args` collected. -/
theorem collected_args {state : FnLift} {input : LiftInput} {count : U32} {index : Usize}
    {args : alloc.vec.Vec ssa.ValId} (run : FnLift.x_args state input count index = ok (.Ok args)) :
    ssa.lift.collect_call_args (alloc.vec.Vec.deref state.regs) count = ok (.Ok args) := by
  unfold FnLift.x_args at run
  obtain ⟨result, collected, run⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err _ =>
    simp only [core.result.Result.map_err] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  | Ok values =>
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    exact collected

/-- Invert the dispatcher for OP_CALL. Every later fact about the call site
comes from this run. -/
theorem local_call_run {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {arity : U64} {label : U32}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 4#u16)
    (shape : ins.args.val = [.Unsigned arity, .Label label])
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ Nonempty (LocalCallRun state after input arity label) := by
  have count : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned arity) := by
    simp [Slice.index_usize, shape]
  have target : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.Label label) := by
    simp [Slice.index_usize, shape]
  have dispatched : FnLift.lift_instr state input index block = (do
      let (r, next) ← FnLift.lift_named_call state input (alloc.vec.Vec.deref ins.args) 4#u16 index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, next)) := by
    rw [FnLift.lift_instr, LiftRegisters.indexed_of_getElem? input.m.code index ins found, bind_ok, opcode]
    rfl
  rw [dispatched] at run
  obtain ⟨⟨outcome, next⟩, call, run⟩ := (bind_eq_ok _ _ _).mp run
  cases outcome with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨rfl, rfl⟩ := run
    refine ⟨rfl, ?_⟩
    unfold FnLift.lift_named_call at call
    change Std.bind (Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize) _ = _ at call
    rw [count, bind_ok] at call
    simp only [BeamcCore.Lift.ssa.lift.uval, BeamcCore.Lift.ssa.lift.label_of, lift, bind_ok, target] at call
    obtain ⟨resolution, resolved, call⟩ := (bind_eq_ok _ _ _).mp call
    cases resolution with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
    | Ok callee =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at call
      obtain ⟨reads, arguments, call⟩ := (bind_eq_ok _ _ _).mp call
      cases reads with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
      | Ok args =>
        simp only [bind_ok] at call
        obtain ⟨⟨protection, exceptional⟩, edge, call⟩ := (bind_eq_ok _ _ _).mp call
        cases protection with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
        | Ok handler =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue handler)) _ = _ at call
          rw [bind_ok] at call
          obtain ⟨⟨dst, allocated⟩, fresh, call⟩ := (bind_eq_ok _ _ _).mp call
          obtain ⟨instruction, built, call⟩ := (bind_eq_ok _ _ _).mp call
          obtain ⟨emitted, emit, call⟩ := (bind_eq_ok _ _ _).mp call
          obtain ⟨clobbered, clobber, call⟩ := (bind_eq_ok _ _ _).mp call
          obtain ⟨⟨_, put⟩, stored, call⟩ := (bind_eq_ok _ _ _).mp call
          obtain ⟨dsts, rfl, result⟩ := LiftCalls.direct_call_emission built
          obtain ⟨width, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ stored
          exact ⟨{ callee := callee, args := args, dsts := dsts, handler := handler, dst := dst,
                   exceptional := exceptional, allocated := allocated, emitted := emitted, clobbered := clobbered,
                   labelAt := (local_callee_row resolved).1, named := (local_callee_row resolved).2,
                   collected := collected_args arguments, edge := ⟨index, edge⟩, fresh := fresh,
                   result := result, emit := emit, clobber := clobber, width := width,
                   finish := ((Prod.mk.inj (Result.ok_injective call)).2).symm }⟩

private theorem read_register_binding {regs : Slice (Option ssa.ValId)} {reg : U32} {value : ssa.ValId}
    (run : ssa.lift.read_register regs reg = ok (.Ok value)) : regs.val[reg.val]? = some (some value) := by
  simp only [ssa.lift.read_register, lift, bind_ok] at run
  split at run
  · cases Result.ok_injective run
  · obtain ⟨binding, read, run⟩ := (bind_eq_ok _ _ _).mp run
    cases binding with
    | none => cases Result.ok_injective run
    | some found =>
      obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
      obtain ⟨inside, atReg⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
      rw [← BeamcProofs.Ssa.cast_usize reg, List.getElem?_eq_getElem inside, ← atReg]

/-- A successful argument scan is the list of current X bindings. -/
theorem collected_bindings {regs : Slice (Option ssa.ValId)} {count : U32} {args : alloc.vec.Vec ssa.ValId}
    (run : ssa.lift.collect_call_args regs count = ok (.Ok args)) :
    args.val.length = count.val ∧ ∀ (i : Nat) id, args.val[i]? = some id → regs.val[i]? = some (some id) := by
  simp only [ssa.lift.collect_call_args, lift, bind_ok] at run
  obtain ⟨⟨collected, error⟩, scanned, result⟩ := (bind_eq_ok _ _ _).mp run
  cases error with
  | some _ => cases Result.ok_injective result
  | none =>
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective result)
    unfold ssa.lift.collect_call_args_loop at scanned
    let Aligned (values : alloc.vec.Vec ssa.ValId) (n : Nat) :=
      values.val.length = n ∧ ∀ (i : Nat) id, values.val[i]? = some id → regs.val[i]? = some (some id)
    have complete := BeamcProofs.Opt.Escape.loop_success
      (fun (cursor : alloc.vec.Vec ssa.ValId × U32 × Option ssa.lift.RegisterReadError) =>
        ssa.lift.collect_call_args_loop.body regs count cursor.1 cursor.2.1 cursor.2.2)
      (fun cursor => cursor.2.2 = none → cursor.2.1.val ≤ count.val ∧ Aligned cursor.1 cursor.2.1.val)
      (fun out => out.2 = none → Aligned out.1 count.val) ?_ ?_ _ _
      (by simp [Aligned, alloc.vec.Vec.with_capacity]) scanned
    · exact complete rfl
    · rintro ⟨values, i, error⟩ ⟨values', i', error'⟩ before step valid
      simp only [ssa.lift.collect_call_args_loop.body] at step
      split at step
      · rename_i inside
        split at step
        · obtain ⟨read, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨pushed, failure⟩, append, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨next, advance, step⟩ := (bind_eq_ok _ _ _).mp step
          have same : (pushed, next, failure) = (values', i', error') := by simpa using step
          obtain ⟨rfl, rest⟩ := Prod.mk.inj same
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
          change failure = none at valid
          subst failure
          cases read with
          | Err _ => cases (Prod.mk.inj (Result.ok_injective append)).2
          | Ok value =>
            obtain ⟨stored, push, append⟩ := (bind_eq_ok _ _ _).mp append
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective append)
            obtain ⟨_, width, aligned⟩ := before rfl
            have step := BeamcProofs.Ssa.push_ok _ _ _ push
            have bound : i.val < count.val := inside
            have sum : next.val = i.val + 1 := by
              have eq := UScalar.add_equiv i 1#u32
              rw [advance] at eq
              simpa using eq.2.1
            have binding := read_register_binding readRun
            change values.val.length = i.val at width
            refine ⟨by change next.val ≤ count.val; omega, by simp [step, width, sum], ?_⟩
            intro k id atK
            rw [step] at atK
            by_cases prior : k < values.val.length
            · rw [List.getElem?_append_left prior] at atK
              exact aligned k id atK
            · have last : k = values.val.length := by
                have := (List.getElem?_eq_some_iff.mp atK).1
                simp only [List.length_append, List.length_singleton] at this
                omega
              subst k
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
                Option.some.injEq] at atK
              rw [width, binding, atK]
        · simp at step
      · simp at step
    · rintro ⟨values, i, error⟩ ⟨values', error'⟩ before step valid
      simp only [ssa.lift.collect_call_args_loop.body] at step
      split at step
      · split at step
        · simp [bind_eq_ok] at step
        · rename_i defined
          have same : (values, error) = (values', error') := by simpa using step
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
          change error = none at valid
          subst error
          exact (defined rfl).elim
      · rename_i ended
        have same : (values, error) = (values', error') := by simpa using step
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        obtain ⟨bounded, width, aligned⟩ := before valid
        have limit : count.val ≤ i.val := Nat.le_of_not_gt ended
        exact ⟨width.trans (Nat.le_antisymm bounded limit), aligned⟩

/-- A new value takes the next number, which the count then includes. -/
private theorem new_value_id {before after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (fresh : FnLift.new_val before ty = ok (id, after)) :
    after.val_types.val.length = before.val_types.val.length + 1 ∧
    (before.val_types.val.length < 2 ^ 32 → id.val = before.val_types.val.length) := by
  unfold FnLift.new_val at fresh
  obtain ⟨types, pushed, fresh⟩ := (bind_eq_ok _ _ _).mp fresh
  obtain ⟨last, minusOne, fresh⟩ := (bind_eq_ok _ _ _).mp fresh
  simp only [lift, bind_ok] at fresh
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fresh)
  have size := congrArg List.length (BeamcProofs.Ssa.push_ok _ _ _ pushed)
  rw [List.length_append, List.length_singleton] at size
  have offset := UScalar.sub_equiv (alloc.vec.Vec.len types) 1#usize
  rw [minusOne] at offset
  have total := offset.2.1
  change types.val.length = last.val + 1 at total
  refine ⟨size, fun fits => ?_⟩
  have value : last.val = before.val_types.val.length := by omega
  rw [UScalar.cast_val_eq, value]
  exact Nat.mod_eq_of_lt fits

variable {state after : FnLift} {input : LiftInput} {arity : U64} {label : U32}

/-- A fresh row sits after all earlier ones, and its number addresses it. -/
private theorem new_block_row {before fresh : FnLift} {t : U32} (run : FnLift.new_block before = ok (t, fresh))
    (fits : before.blocks.val.length < 2 ^ 32) :
    fresh = { before with blocks := fresh.blocks } ∧ t.val = before.blocks.val.length ∧
      ∃ row, fresh.blocks.val = before.blocks.val ++ [row] := by
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨blocks, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨rfl, by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt fits, _, BeamcProofs.Ssa.push_ok _ _ _ pushed⟩

private theorem earlier_row {rows : List ssa.SsaBlock} {last next : ssa.SsaBlock} {t i : Nat} {row : ssa.SsaBlock}
    (atEnd : t = rows.length) (found : rows[i]? = some row) : ((rows ++ [last]).set t next)[i]? = some row := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rw [List.getElem?_set_ne (by omega), List.getElem?_append_left inside, found]

/-- The production exception edge appends at most one row and one value. Every
earlier row and the rest of the emitter state are untouched. -/
theorem exception_edge_fields {index : Usize} {handler : Option ssa.BlockId}
    (run : FnLift.exc_edge state input index = ok (.Ok handler, after))
    (fits : state.blocks.val.length < 2 ^ 32) :
    after = { state with blocks := after.blocks, val_types := after.val_types } ∧
    state.val_types.val.length ≤ after.val_types.val.length ∧
    after.val_types.val.length ≤ state.val_types.val.length + 1 ∧
    (∀ (i : Nat) row, state.blocks.val[i]? = some row → after.blocks.val[i]? = some row) ∧
    (handler = none ↔ state.hstack.val = []) ∧ state.val_types.val <+: after.val_types.val := by
  unfold FnLift.exc_edge at run
  simp only [alloc.vec.Vec.is_empty, bind_ok] at run
  split at run
  · rename_i empty
    obtain ⟨none, same⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain rfl := core.result.Result.Ok.inj none
    subst after
    exact ⟨rfl, le_refl _, by omega, fun _ _ found => found, by simpa using empty, List.prefix_refl _⟩
  · rename_i occupied
    have guardedRow : state.hstack.val ≠ [] := by simpa using occupied
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, target, isCatch⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨resolution, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases resolution with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok destination =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨number, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases (Prod.mk.inj (Result.ok_injective run)).1
        · obtain ⟨⟨t, fresh⟩, added, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨id, named⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
          simp only [lift, bind_ok] at run
          obtain ⟨caught, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨edge, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases edge with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
          | Ok args =>
            simp only [bind_ok] at run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨row, put⟩, updated, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨some, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            obtain rfl := core.result.Result.Ok.inj some
            obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ updated
            obtain ⟨freshShape, atEnd, last, rows⟩ := new_block_row added fits
            have namedShape := LiftRegisters.value_allocation_shape allocated
            have values := (new_value_id allocated).1
            rw [show fresh.val_types = state.val_types by rw [freshShape]] at values
            unfold FnLift.emit_in at emitted
            simp only [lift, bind_ok] at emitted
            obtain ⟨⟨_, back⟩, opened, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
            obtain ⟨_, _, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
            obtain rfl := Result.ok_injective emitted
            obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ opened
            have typesGrow : state.val_types.val <+: named.val_types.val := by
              have before : fresh.val_types = state.val_types := by rw [freshShape]
              unfold FnLift.new_val at allocated
              obtain ⟨types, pushed, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
              obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
              simp only [lift, bind_ok] at allocated
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective allocated)
              rw [← before]
              exact ⟨_, (BeamcProofs.Ssa.push_ok _ _ _ pushed).symm⟩
            refine ⟨?_, by change _ ≤ named.val_types.val.length; omega,
              by change named.val_types.val.length ≤ _; omega, fun i row found => ?_, by simp [guardedRow],
              typesGrow⟩
            · rw [namedShape, freshShape]
            · have blocks : named.blocks = fresh.blocks := by rw [namedShape]
              simp only [alloc.vec.Vec.set_val_eq, BeamcProofs.Ssa.cast_usize, blocks, rows, List.set_set]
              exact earlier_row atEnd found
    · obtain ⟨⟨made, made'⟩, jump, run⟩ := (bind_eq_ok _ _ _).mp run
      cases made with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok edge =>
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨some, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        obtain rfl := core.result.Result.Ok.inj some
        unfold FnLift.trampoline at jump
        obtain ⟨resolution, _, jump⟩ := (bind_eq_ok _ _ _).mp jump
        cases resolution with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at jump
        | Ok destination =>
          obtain ⟨destination, args⟩ := destination
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at jump
          obtain ⟨⟨t, fresh⟩, added, jump⟩ := (bind_eq_ok _ _ _).mp jump
          simp only [lift, bind_ok] at jump
          obtain ⟨⟨row, put⟩, updated, jump⟩ := (bind_eq_ok _ _ _).mp jump
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective jump)
          obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ updated
          obtain ⟨freshShape, atEnd, last, rows⟩ := new_block_row added fits
          have values : fresh.val_types = state.val_types := by rw [freshShape]
          refine ⟨by rw [freshShape], by rw [values], by rw [values]; omega, fun i row found => ?_, by simp [guardedRow],
            by first | exact values ▸ List.prefix_refl _ | simp [values] | (simp only [values]; exact List.prefix_refl _)⟩
          simp only [alloc.vec.Vec.set_val_eq, BeamcProofs.Ssa.cast_usize, rows]
          exact earlier_row atEnd found

/-- A direct call allocates its result: the value count grows by at least one. -/
theorem LocalCallRun.values_grow (run : LocalCallRun state after input arity label)
    (fits : state.blocks.val.length < 2 ^ 32) :
    state.val_types.val.length + 1 ≤ after.val_types.val.length := by
  obtain ⟨_, edge⟩ := run.edge
  obtain ⟨_, lower, _⟩ := exception_edge_fields edge fits
  have count := (new_value_id run.fresh).1
  obtain ⟨fields, _⟩ := LiftLiteral.emit_fields run.emit
  obtain ⟨shape, _⟩ := LiftFrame.clobber_x_fields run.clobber
  have types : after.val_types.val.length = run.allocated.val_types.val.length := by
    have e := congrArg (fun x : FnLift => x.val_types.val.length) run.finish
    simp only at e
    rw [e, shape, fields]
  omega

/-- What one successful production non-tail call emitted, for any call row `row` (a direct
`CallDirect`, a closure `CallFun`, an `apply`'s `CallApply`): the exception edge, the fresh result,
the row appended, the X bank clobbered and X0 bound to the result. -/
structure CallRowEmission (state after : FnLift) (input : LiftInput) (row : ssa.SsaInstr) where
  handler : Option ssa.BlockId
  dst : ssa.ValId
  exceptional : FnLift
  allocated : FnLift
  emitted : FnLift
  clobbered : FnLift
  edge : ∃ index, FnLift.exc_edge state input index = ok (.Ok handler, exceptional)
  fresh : FnLift.new_val exceptional .Term = ok (dst, allocated)
  emit : FnLift.emit allocated row = ok emitted
  clobber : FnLift.clobber_x emitted = ok clobbered
  width : 0 < clobbered.regs.val.length
  finish : after = { clobbered with regs := clobbered.regs.set 0#usize (some dst) }

/-- A non-tail call appends exactly its own row to the current row. It keeps the Y bindings,
clears the X bank, and names X0 with the fresh result. -/
theorem CallRowEmission.effects {row : ssa.SsaInstr} (run : CallRowEmission state after input row)
    (fits : state.blocks.val.length < 2 ^ 32) (valuesFit : state.val_types.val.length + 1 < 2 ^ 32)
    {current : U32} {block : ssa.SsaBlock} (active : state.cur = some current)
    (atRow : state.blocks.val[current.val]? = some block) :
    after.cur = some current ∧ after.hstack = state.hstack ∧ after.lay = state.lay ∧
    after.regs.val.length = state.regs.val.length ∧
    (∃ next, after.blocks.val[current.val]? = some next ∧
      next.instrs.val = block.instrs.val ++ [row]) ∧
    (∀ i < state.lay.nx.val, ∀ id, after.regs.val[i]? = some (some id) → i = 0 ∧ id = run.dst) ∧
    (∀ i, 0 < i → state.lay.nx.val ≤ i → after.regs.val[i]? = state.regs.val[i]?) ∧
    state.val_types.val.length ≤ run.dst.val ∧ (run.handler = none ↔ state.hstack.val = []) := by
  obtain ⟨_, edge⟩ := run.edge
  obtain ⟨same, lower, upper, rowsKept, protection, -⟩ := exception_edge_fields edge fits
  have allocated := LiftRegisters.value_allocation_shape run.fresh
  have number := (new_value_id run.fresh).2 (by omega)
  obtain ⟨fields, blocks⟩ := LiftLiteral.emit_fields run.emit
  have atCurrent : run.allocated.cur = some current := by rw [allocated, same]; exact active
  rw [atCurrent] at blocks
  obtain ⟨original, body, found, updated, appended⟩ := blocks
  have rows : run.allocated.blocks = run.exceptional.blocks := by rw [allocated]
  rw [rows] at found updated
  obtain rfl := Option.some.inj (found.symm.trans (rowsKept _ _ atRow))
  obtain ⟨shape, width, high, low⟩ := LiftFrame.clobber_x_fields run.clobber
  have emittedRegs : run.emitted.regs = state.regs := by rw [fields, allocated, same]
  have emittedLay : run.emitted.lay = state.lay := by rw [fields, allocated, same]
  rw [emittedRegs] at width high
  rw [emittedLay] at high low
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have regs : after.regs.val = run.clobbered.regs.val.set 0 (some run.dst) :=
    (congrArg (fun next : FnLift => next.regs.val) run.finish).trans (alloc.vec.Vec.set_val_eq ..)
  refine ⟨?_, ?_, ?_, ?_, ⟨{ original with instrs := body }, ?_, appended⟩, ?_, ?_, by omega, protection⟩
  · rw [run.finish, shape, fields]; exact atCurrent
  · rw [run.finish, shape, fields, allocated, same]
  · rw [run.finish, shape]; exact emittedLay
  · rw [regs, List.length_set, width]
  · rw [run.finish, shape, updated, List.getElem?_set_self inside]
  · intro i within id bound
    rw [regs] at bound
    by_cases first : i = 0
    · subst i
      rw [List.getElem?_set_self run.width] at bound
      exact ⟨rfl, (Option.some.inj (Option.some.inj bound)).symm⟩
    · rw [List.getElem?_set_ne (Ne.symm first), low i within] at bound
      cases Option.some.inj bound
  · intro i positive above
    rw [regs, List.getElem?_set_ne (by omega), high i above]

/-- Outside a `try` (no active handler) a non-tail call row adds exactly its result's type and
pushes no literal. -/
theorem CallRowEmission.unprotected_types {row : ssa.SsaInstr} (run : CallRowEmission state after input row)
    (empty : state.hstack.val = []) :
    after.val_types.val = state.val_types.val ++ [.Term] ∧ after.new_lits = state.new_lits := by
  obtain ⟨index, edge⟩ := run.edge
  have exc : run.exceptional = state := by
    unfold FnLift.exc_edge at edge
    simp only [alloc.vec.Vec.is_empty, bind_ok] at edge
    split at edge
    · exact (Prod.mk.inj (Result.ok_injective edge)).2.symm
    · rename_i nonEmpty
      simp [empty] at nonEmpty
  have allocated := LiftRegisters.value_allocation_shape run.fresh
  have types : run.allocated.val_types.val = run.exceptional.val_types.val ++ [.Term] := by
    have fresh := run.fresh
    unfold FnLift.new_val at fresh
    obtain ⟨types, pushed, fresh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp fresh
    obtain ⟨_, _, fresh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp fresh
    simp only [lift, bind_ok] at fresh
    obtain ⟨_, made⟩ := Prod.mk.inj (Result.ok_injective fresh)
    rw [← made]
    exact BeamcProofs.Ssa.push_ok _ _ _ pushed
  obtain ⟨fields, _⟩ := LiftLiteral.emit_fields run.emit
  obtain ⟨shape, _⟩ := LiftFrame.clobber_x_fields run.clobber
  have afterTypes : after.val_types.val = run.allocated.val_types.val := by
    have e := congrArg (fun x : FnLift => x.val_types.val) run.finish
    simp only at e
    rw [e, shape, fields]
  have afterLits : after.new_lits = run.allocated.new_lits := by
    have e := congrArg (fun x : FnLift => x.new_lits) run.finish
    simp only at e
    rw [e, shape, fields]
  refine ⟨by rw [afterTypes, types, exc], by rw [afterLits, allocated, exc]⟩

/-- A non-tail call row allocates its result: the value count grows by at least one. -/
theorem CallRowEmission.values_grow {row : ssa.SsaInstr} (run : CallRowEmission state after input row)
    (fits : state.blocks.val.length < 2 ^ 32) :
    state.val_types.val.length + 1 ≤ after.val_types.val.length := by
  obtain ⟨_, edge⟩ := run.edge
  obtain ⟨_, lower, _⟩ := exception_edge_fields edge fits
  have count := (new_value_id run.fresh).1
  obtain ⟨fields, _⟩ := LiftLiteral.emit_fields run.emit
  obtain ⟨shape, _⟩ := LiftFrame.clobber_x_fields run.clobber
  have types : after.val_types.val.length = run.allocated.val_types.val.length := by
    have e := congrArg (fun x : FnLift => x.val_types.val.length) run.finish
    simp only at e
    rw [e, shape, fields]
  omega

/-- The row emission of a direct call. -/
def CallEmission.toRow (run : CallEmission state after input arity) :
    CallRowEmission state after input (.CallDirect run.dsts run.callee run.args run.handler) :=
  ⟨run.handler, run.dst, run.exceptional, run.allocated, run.emitted, run.clobbered, run.edge, run.fresh,
    run.emit, run.clobber, run.width, run.finish⟩

/-- A direct call appends exactly its own instruction to the current row. It
keeps the Y bindings, clears the X bank, and names X0 with the fresh result. -/
theorem CallEmission.effects (run : CallEmission state after input arity)
    (fits : state.blocks.val.length < 2 ^ 32) (valuesFit : state.val_types.val.length + 1 < 2 ^ 32)
    {current : U32} {row : ssa.SsaBlock} (active : state.cur = some current)
    (atRow : state.blocks.val[current.val]? = some row) :
    after.cur = some current ∧ after.hstack = state.hstack ∧ after.lay = state.lay ∧
    after.regs.val.length = state.regs.val.length ∧
    (∃ next, after.blocks.val[current.val]? = some next ∧
      next.instrs.val = row.instrs.val ++ [.CallDirect run.dsts run.callee run.args run.handler]) ∧
    (∀ i < state.lay.nx.val, ∀ id, after.regs.val[i]? = some (some id) → i = 0 ∧ id = run.dst) ∧
    (∀ i, 0 < i → state.lay.nx.val ≤ i → after.regs.val[i]? = state.regs.val[i]?) ∧
    state.val_types.val.length ≤ run.dst.val ∧ (run.handler = none ↔ state.hstack.val = []) :=
  run.toRow.effects fits valuesFit active atRow

theorem arity_cast (byte : arity.val ≤ 255) : (UScalar.cast .U32 arity).val = arity.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by change _ < 2 ^ 32; omega)

/-- Collected call arguments read the same argument list as the BEAM X prefix. -/
theorem collected_reads {state : FnLift} {arity : U64} {args : alloc.vec.Vec ssa.ValId}
    (collected : ssa.lift.collect_call_args (alloc.vec.Vec.deref state.regs) (UScalar.cast .U32 arity) =
      ok (.Ok args)) {entry : List ssa.ValId}
    {source target : RegFile} (agree : LiftFrame.RegistersAgree state entry source target)
    (byte : arity.val ≤ 255) (within : arity.val ≤ state.lay.nx.val) :
    (args.val.map (CoreToFullSsa.operand entry)).mapM (FullSsa.Operand.read target) =
      ((List.range arity.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read source) := by
  obtain ⟨width, bound⟩ := collected_bindings collected
  rw [arity_cast byte] at width
  rw [BeamcProofs.Ssa.deref_val] at bound
  have rows : args.val.map (fun id => target (CoreToFullSsa.slot entry id)) =
      (List.range arity.val).map source := by
    apply List.ext_getElem (by simp [width])
    intro i left _
    simp only [List.length_map] at left
    simp only [List.getElem_map, List.getElem_range]
    exact (agree.1 i (by omega) _ (bound i _ (List.getElem?_eq_getElem left))).symm
  have scan {α : Type} (read : α → Option FullVal) (items : List α) :
      items.mapM read = (items.map read).mapM id := by
    induction items with
    | nil => rfl
    | cons head tail ih => rw [List.map_cons, List.mapM_cons, List.mapM_cons, ih]; rfl
  rw [scan, scan (FullBeam.Src.read source), List.map_map, List.map_map]
  exact congrArg (List.mapM id) rows

/-- The scanned SSA names read the same argument list as the BEAM X prefix. -/
theorem LocalCallRun.reads (run : LocalCallRun state after input arity label) {entry : List ssa.ValId}
    {source target : RegFile} (agree : LiftFrame.RegistersAgree state entry source target)
    (byte : arity.val ≤ 255) (within : arity.val ≤ state.lay.nx.val) :
    (run.args.val.map (CoreToFullSsa.operand entry)).mapM (FullSsa.Operand.read target) =
      ((List.range arity.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read source) :=
  collected_reads run.collected agree byte within

/-- The source decoder turns the bytecode seen by CALL into a local call of
the X argument prefix with X0 as its result. -/
private theorem decoded_local_call {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {arity : U64} {label : U32} {operation : FullBeam.Instr}
    (opcode : ins.opcode = 4#u16) (shape : ins.args.val = [.Unsigned arity, .Label label])
    (decoded : Frontend.lowerInstruction ctx pc ins = some [operation]) :
    arity.val ≤ 255 ∧ ∃ entry, operation = .callLocal entry ((List.range arity.val).map .reg) (.keep 0) := by
  let arguments := fun (declared : Nat) => if declared ≤ 255 then
    some ((List.range declared).map FullBeam.Src.reg) else none
  let body : Option FullBeam.Instr :=
    if label.val = 0 then none else do
      let index ← Frontend.target ctx.module label.val
      if index = 0 then none else
        let info ← ctx.module.code.val[index - 1]?
        let [.Atom _, .Atom _, .Unsigned declared] := info.args.val | none
        if info.opcode.val ≠ 2 ∨ declared.val ≠ arity.val then none else
          return .callLocal (← ctx.offsets[index]?) (← arguments arity.val) (.keep 0)
  have op : ins.opcode.val = 4 := by rw [opcode]; rfl
  simp only [Frontend.lowerInstruction, op, shape] at decoded
  have decoded : body.map (· :: []) = some [operation] := decoded
  obtain ⟨actual, run, same⟩ := Option.map_eq_some_iff.mp decoded
  obtain ⟨rfl, _⟩ := List.cons.inj same
  simp only [body, arguments] at run
  split at run
  · cases run
  obtain ⟨index, _, run⟩ := Option.bind_eq_some_iff.mp run
  split at run
  · cases run
  obtain ⟨info, _, run⟩ := Option.bind_eq_some_iff.mp run
  split at run
  · split at run
    · cases run
    obtain ⟨entry, _, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨args, bounded, run⟩ := Option.bind_eq_some_iff.mp run
    split at bounded
    · obtain rfl := Option.some.inj bounded
      exact ⟨by assumption, entry, (Option.some.inj run).symm⟩
    · cases bounded
  · cases run

/-- Function labels of the compiled module select functions of that module. -/
def LocalLabels (core : ssa.SsaProgram) (labels : List U32) (modAtom : Nat) : Prop :=
  ∀ (label : Nat) (id : ssa.FuncId) (f : ssa.SsaFunction), labels[label]? = some id →
    id ≠ BeamcCore.Lift.ssa.program.NONE → core.functions.val[id.val]? = some f → f.mod_atom.val = modAtom

private theorem linked_row {core : ssa.SsaProgram} {id : ssa.FuncId} {f : ssa.SsaFunction} {pc : Nat}
    (linked : (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (f, pc)) : core.functions.val[id.val]? = some f := by
  change (do
    let g ← core.functions.val[id.val]?
    if g.id.val ≠ id.val then none else
      let pc ← _
      return (g, pc)) = _ at linked
  obtain ⟨g, row, linked⟩ := Option.bind_eq_some_iff.mp linked
  split at linked
  · cases linked
  · obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
    rw [row, (Prod.mk.inj (Option.some.inj linked)).1]

/-- Every installed function uses the boxed convention and one term result. -/
def BoxedFunctions (core : ssa.SsaProgram) : Prop :=
  ∀ (id : ssa.FuncId) (f : ssa.SsaFunction), core.functions.val[id.val]? = some f →
    f.conv = .Boxed ∧ f.ret_types.val = [.Term]

/-- The production program lifter only installs boxed functions. -/
theorem BoxedFunctions.of_program {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (compiled : lift_program prog = ok (.Ok core)) : BoxedFunctions core := by
  intro id f row
  obtain ⟨_, _, _, lifted, _⟩ := LiftProgram.lift_program_tables compiled
  let index := UScalar.cast .Usize id
  have number : index.val = id.val := BeamcProofs.Ssa.cast_usize id
  obtain ⟨_, _, run, _⟩ := (LiftProgram.lift_program_functions_rows lifted).2 index f (by rwa [number])
  obtain ⟨_, _, _, _, _, _, _, _, _, _, boxed, _, results, _⟩ := LiftFunction.lift_function_emission run
  exact ⟨boxed, results⟩

/-- Projection keeps the ordinary call and annotates it with the installed
exception target. A protected call needs the extended target program. -/
private theorem lowered_call {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {id : ssa.FuncId}
    {args dsts : alloc.vec.Vec ssa.ValId} {handler : Option ssa.BlockId} {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr names f base entry (.CallDirect dsts id args handler) link = some body) :
    ∃ ordinary, CoreToFullSsa.instr f base entry (.CallDirect dsts id args none) link = some ordinary ∧
      match handler with
      | none => body = .reference ordinary
      | some edge => ∃ call target, ordinary = .control call ∧
          LiftSsaExt.exceptionTarget f base edge = some target ∧ body = .caughtCall call target := by
  cases handler with
  | none =>
    cases translated : CoreToFullSsa.instr f base entry (.CallDirect dsts id args none) link with
    | none =>
      cases program with
      | reference => simp [LiftSsaExt.Program.lowerInstr, translated] at lowered
      | extended =>
        have absent : LiftSsaExt.instr names f base entry (.CallDirect dsts id args none) link = none := by
          unfold LiftSsaExt.instr
          split
          · rename_i shape
            cases shape
          · rw [translated]
        exact (Option.some_ne_none _ (lowered.symm.trans absent)).elim
    | some ordinary =>
      rw [LiftSsaExt.Program.lower_reference translated rfl] at lowered
      exact ⟨ordinary, rfl, (Option.some.inj lowered).symm⟩
  | some edge =>
    cases program with
    | reference => cases lowered
    | extended =>
      change (match LiftSsaExt.exceptionTarget f base edge with
        | some handler => do
          let .control call ← CoreToFullSsa.instr f base entry (.CallDirect dsts id args none) link
            | none
          return LiftSsaExt.Block.caughtCall call handler
        | none => (CoreToFullSsa.bifFailure f base entry (.CallDirect dsts id args none) edge).map
            LiftSsaExt.Block.reference) = _ at lowered
      cases found : LiftSsaExt.exceptionTarget f base edge with
      | none =>
        rw [found] at lowered
        first
          | cases lowered
          | (simp [CoreToFullSsa.bifFailure] at lowered; done)
      | some target =>
        rw [found] at lowered
        try dsimp only at lowered
        obtain ⟨ordinary, translated, lowered⟩ := Option.bind_eq_some_iff.mp lowered
        cases ordinary with
        | ext _ => exact absurd translated CoreToFullSsa.instr_not_ext
        | prim => cases lowered
        | control call =>
          exact ⟨_, translated, call, target, rfl, found, (Option.some.inj lowered).symm⟩

/-- An ordinary call projects only when the linker resolves its callee with
the arity of the argument list. -/
private theorem linked_call {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {id : ssa.FuncId} {args dsts : alloc.vec.Vec ssa.ValId} {ordinary : FullSsa.Block}
    (translated : CoreToFullSsa.instr f base entry (.CallDirect dsts id args none) link = some ordinary) :
    ∃ callee pc, link.callee id = some (callee, pc) ∧ callee.param_types.val.length = args.val.length := by
  cases resolved : link.callee id with
  | none =>
    change Option.map _ (Option.bind (link.callee id) _) = _ at translated
    rw [resolved] at translated
    cases translated
  | some target =>
    obtain ⟨callee, pc⟩ := target
    refine ⟨callee, pc, rfl, ?_⟩
    by_contra differs
    change Option.map _ (Option.bind (link.callee id) fun (callee, pc) =>
      if callee.param_types.val.length ≠ args.val.length then none else _) = _ at translated
    rw [resolved] at translated
    simp [differs] at translated

/-- Compaction keeps a call's operands and renumbers its exception edge. The
result is fetched at the cursor's linked PC. -/
private theorem installed_call {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {id : ssa.FuncId} {args dsts : alloc.vec.Vec ssa.ValId} {handler : Option ssa.BlockId}
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length]? = some (.CallDirect dsts id args handler)) :
    ∃ installed body, (installed = none ↔ handler = none) ∧
      site.row.instrs.val[site.offset]? = some (.CallDirect dsts id args installed) ∧
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.CallDirect dsts id args installed) (CoreToFullSsa.programLink core funIndex) = some body ∧
      program.fetch t.point = some body := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    exact LiftMixed.reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
      fun i => (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  obtain ⟨movedWidth, rewritten⟩ := LiftLiteral.edge_remap_rows remapped.2.2.1
  obtain ⟨updated, movedAt, operation⟩ := rewritten _ _ emitted
  obtain ⟨installed, protection, rfl⟩ : ∃ installed, (installed = none ↔ handler = none) ∧
      updated = .CallDirect dsts id args installed := by
    cases handler with
    | none => exact ⟨none, Iff.rfl, (Result.ok_injective operation).symm⟩
    | some edge =>
      simp only [ssa.verify.set_instr_edge, lift, bind_ok] at operation
      obtain ⟨next, _, finished⟩ := (bind_eq_ok _ _ _).mp operation
      exact ⟨some next, by simp, (Result.ok_injective finished).symm⟩
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions, finalEq] at kept finalWidth
  have position : site.prefixRow.instrs.val.length + shift = site.offset := by
    rw [site.offsetEq, finalWidth, movedWidth]
    omega
  rw [position] at kept
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  exact ⟨installed, body, protection, kept, translated, by rw [site.targetPc]; exact fetched⟩

/-- **The frames resumed after a non-tail call** (a local CALL, a CALL_EXT linked to a function, or
one through `apply`). The dispatch appended `pre` (silent rows run before the call, such as the
callee atoms of an `apply`) and the call row to the placement's row prefix; X is cleared but for X0
bound to the fresh `result`, and the Y bindings, handler stack and layout are kept. `regs` is the
target register file at the call, equal to the placement's on every slot of an earlier value. For
every returned value, x0 := value on the source and `result`'s slot := value on the target, one row
past the call, are a `FrameSite` at the next row position. -/
theorem call_resume {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {s t : State World} (site : FramePlacement core s.frame t.frame)
    {after : FnLift} {next : Usize} {nextRow : ssa.SsaBlock} {pre : List ssa.SsaInstr} {call : ssa.SsaInstr}
    {result : ssa.ValId} {regs : RegFile}
    (step : next.val = site.bytecode.val + 1)
    (emission : site.lifted.emitsIn site.block next after)
    (active : after.cur = some site.current)
    (hstack : after.hstack = site.state.hstack) (layout : after.lay = site.state.lay)
    (width : after.regs.val.length = site.state.regs.val.length)
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (nextBody : nextRow.instrs.val = site.prefixRow.instrs.val ++ pre ++ [call])
    (kept : nextRow.instrs.val <+: site.original.instrs.val)
    (xRegs : ∀ i < site.state.lay.nx.val, ∀ id, after.regs.val[i]? = some (some id) → i = 0 ∧ id = result)
    (yRegs : ∀ i, 0 < i → site.state.lay.nx.val ≤ i → after.regs.val[i]? = site.state.regs.val[i]?)
    (newer : site.state.val_types.val.length ≤ result.val)
    (resumePc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (xBank : 0 < site.state.lay.nx.val)
    (regsKept : ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
      regs (CoreToFullSsa.slot site.entry.params.val id) = t.frame.regs (CoreToFullSsa.slot site.entry.params.val id))
    (value : FullVal) :
    FrameSite core
      { s.advance.frame with regs := s.advance.frame.regs.write 0 value }
      { t.advance.frame with
          point := { t.frame.point with pc := t.frame.point.pc + pre.length + 1 }
          regs := regs.write (CoreToFullSsa.slot site.entry.params.val result) value } := by
  have fresh : ∀ (i : Nat) id, site.state.regs.val[i]? = some (some id) →
      CoreToFullSsa.slot site.entry.params.val id ≠ CoreToFullSsa.slot site.entry.params.val result := by
    intro i id bound same
    have equal := CoreToFullSsa.slot_injective _ same
    have below := site.lifted.emitsIn_names site.emission i id bound
    rw [equal] at below
    exact Nat.lt_irrefl _ (below.trans_le newer)
  refine ⟨{ site with
    bytecode := next
    state := after
    offset := site.offset + pre.length + 1
    prefixRow := nextRow
    sourcePc := ?_
    sourceMod := site.sourceMod
    emission := emission
    active := active
    prefixAt := nextAt
    instructionPrefix := kept
    offsetEq := ?_
    targetPc := ?_
    registers := ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    registerWidth := ?_
    handlers := ?_ }⟩
  · rw [step]
    exact resumePc
  · rw [site.offsetEq, nextBody]
    simp only [List.length_append, List.length_singleton]
    omega
  · simp [State.advance, site.targetPc, Nat.add_assoc]
  · intro i inside id bound
    rw [layout] at inside
    obtain ⟨rfl, rfl⟩ := xRegs i inside id bound
    simp [RegFile.write]
  · intro i inside id bound
    rw [layout] at inside bound
    rw [yRegs _ (by have := xBank; omega) (by omega)] at bound
    simp only [RegFile.write, ite_eq_right (show 0 ≠ 1024 + i by omega), ite_eq_right (Ne.symm (fresh _ id bound))]
    rw [regsKept id (site.lifted.emitsIn_names site.emission _ id bound)]
    exact site.registers.2 i inside id bound
  · intro i inside id bound
    rw [layout] at inside
    obtain ⟨rfl, rfl⟩ := xRegs i inside id bound
    simp [RegFile.write]
  · intro i inside id bound
    rw [layout] at inside bound
    rw [yRegs _ (by have := xBank; omega) (by omega)] at bound
    simp only [RegFile.write, ite_eq_right (show 0 ≠ 1024 + i by omega)]
    exact site.registers.y_defined i inside id bound
  · intro i inside id bound
    rw [layout] at inside bound
    rw [yRegs _ (by have := xBank; omega) (by omega)] at bound
    simp only [RegFile.write, ite_eq_right (show 0 ≠ 2049 + i by omega), ite_eq_right (Ne.symm (fresh _ id bound))]
    rw [regsKept id (site.lifted.emitsIn_names site.emission _ id bound)]
    exact site.registers.f_agree i inside id bound
  · intro i inside id bound
    rw [layout] at inside bound
    rw [yRegs _ (by have := xBank; omega) (by omega)] at bound
    simp only [RegFile.write, ite_eq_right (show 0 ≠ 2049 + i by omega)]
    exact site.registers.f_defined i inside id bound
  · unfold LiftFrame.RegistersSized
    rw [layout, width]
    exact site.registerWidth
  · unfold FrameHandlersAgree
    rw [hstack]
    exact site.handlers

/-- A live paired frame at a local CALL of a lifted program, with or without an
active handler. The caller checks the installed program and this bytecode. No
fetched target row, operand, saved frame, or later emission is supplied. -/
structure DirectCallCursor (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame) where
  external : Exports
  funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable
  projected : LiftSsaExt.program core external funIndex = some program
  boxed : BoxedFunctions core
  uniqueFunctionIds : (core.functions.val.map (fun f => f.id.val)).Nodup
  labels : LocalLabels core site.lifted.input.mc.label_func.val site.fn.mod_atom.val
  fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val
  valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32
  ins : beam.BeamInstr
  arity : U64
  label : U32
  operation : FullBeam.Instr
  bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins
  opcode : ins.opcode = 4#u16
  shape : ins.args.val = [.Unsigned arity, .Label label]
  decoded : Frontend.lowerInstruction site.context s.frame.point.pc ins = some [operation]
  sourceAt : source.fetch s.frame.point = some (.reference operation)
  resumePc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)
  stop : Usize
  stopAt : site.state.bend.val[site.block.val]? = some stop
  within : site.bytecode < stop
  xBank : 0 < site.state.lay.nx.val ∧ arity.val ≤ site.state.lay.nx.val
  uncaught : s.frame.caught = none
  landing : ∀ handler outer dsts id args edge target, s.frame.handlers = handler :: outer →
    site.row.instrs.val[site.offset]? = some (.CallDirect dsts id args (some edge)) →
    LiftSsaExt.exceptionTarget site.fn site.base edge = some target → handler.kind = target.kind
  /-- Where an exception caught by the caller's handler lands (`LandingOrigin`). -/
  origin : ∀ handler outer dsts id args edge target, s.frame.handlers = handler :: outer →
    site.row.instrs.val[site.offset]? = some (.CallDirect dsts id args (some edge)) →
    LiftSsaExt.exceptionTarget site.fn site.base edge = some target →
    EdgeLands core program s.frame t.frame handler outer target

/-- Paired direct-call rows with equal arguments, and the suspended callers
related for every value the callee may return. -/
structure PlacedDirectCall (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program) (s t : State World) (call : DirectContinuationCall) : Prop where
  clear : t.frame.handlers = []
  result : ∃ dst, call.destinations = [dst]
  rows : ∃ args operands,
    source.fetch s.frame.point = some (.reference (.callLocal call.sourcePc args (.keep 0))) ∧
    program.fetch t.frame.point = some (call.targetBlock operands) ∧
    args.mapM (FullBeam.Src.read s.frame.regs) = some call.arguments ∧
    operands.mapM (FullSsa.Operand.read t.frame.regs) = some call.arguments
  saved : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩ (call.saved t)

/-- Build the call pair from the production dispatch at this cursor. The
callee PC comes from the module's label table through the program linker. The
saved frames come from the emission successor of the call. -/
theorem DirectCallCursor.placed {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {s t s' : State World} {trace : Trace} {site : FramePlacement core s.frame t.frame}
    (cursor : DirectCallCursor source program site)
    (ran : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ call id callee, site.lifted.input.mc.label_func.val[cursor.label.val]? = some id ∧
      (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (callee, call.targetPc) ∧
      PlacedDirectCall core source program s t call := by
  obtain ⟨byte, sourcePc, operation⟩ := decoded_local_call cursor.opcode cursor.shape cursor.decoded
  have sourceAt := cursor.sourceAt
  rw [operation] at sourceAt
  have retained := site.lifted.emitsIn_retained site.emission
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    have fits := cursor.fits
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  obtain ⟨skip, after, dispatch⟩ :=
    site.lifted.emitsIn_dispatch site.emission site.active cursor.stopAt cursor.within
  obtain ⟨rfl, ⟨run⟩⟩ := local_call_run cursor.bytecode cursor.opcode cursor.shape dispatch
  obtain ⟨active, hstack, layout, width, ⟨nextRow, nextAt, nextBody⟩, xRegs, yRegs, newer, protection⟩ :=
    run.effects rowsFit cursor.valuesFit site.active site.prefixAt
  obtain ⟨next, step, emission⟩ := site.lifted.emitsIn_successor site.emission site.active cursor.stopAt
    cursor.within dispatch
  have kept : nextRow.instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have emitted : site.original.instrs.val[site.prefixRow.instrs.val.length]? =
      some (.CallDirect run.dsts run.callee run.args run.handler) := by
    obtain ⟨rest, complete⟩ := kept
    rw [← complete, nextBody]
    simp
  obtain ⟨installed, body, installation, installedAt, lowered, fetched⟩ := installed_call site cursor.projected
    (LiftSsaExt.module_function_at_of_callee cursor.uniqueFunctionIds site.linked) cursor.fits emitted
  obtain ⟨ordinary, translated, annotated⟩ := lowered_call lowered
  obtain ⟨callee, targetPc, linked, params⟩ := linked_call translated
  have row := linked_row linked
  obtain ⟨boxed, results⟩ := cursor.boxed _ _ row
  rw [CoreToFullSsa.instr_boxed_local_call (f := site.fn) (base := site.base)
    (entry := site.entry.params.val) linked (cursor.labels _ _ _ run.labelAt run.named row) boxed params
    (dsts := run.dsts) (by rw [results, run.result]; rfl)] at translated
  obtain rfl := Option.some.inj translated
  have reads := run.reads site.registers byte cursor.xBank.2
  rw [LiftGuard.source_fetch_reference runtime source s sourceAt] at ran
  obtain ⟨values, sourceRead⟩ : ∃ values, ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM
      (FullBeam.Src.read s.frame.regs) = some values := by
    cases read : ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) with
    | some values => exact ⟨values, rfl⟩
    | none => simp only [FullBeam.exec, read] at ran; cases ran
  let dst := CoreToFullSsa.slot site.entry.params.val run.dst
  have resume (value : FullVal) :=
    call_resume site (pre := []) (regs := t.frame.regs) (by simpa using step) emission active hstack layout width
      nextAt (by simpa using nextBody) kept xRegs yRegs newer cursor.resumePc cursor.xBank.1 (fun _ _ => rfl) value
  have clear := site.handlers.2.1
  have active := site.handlers.1
  rw [cursor.uncaught] at active
  cases installed with
  | none =>
    let call : DirectContinuationCall := ⟨sourcePc, targetPc, [dst], none, values⟩
    have empty := protection.mp (installation.mp rfl)
    rw [empty] at active
    have noHandler : s.frame.handlers = [] := List.forall₂_nil_right_iff.mp active
    change body = _ at annotated
    rw [annotated] at fetched
    refine ⟨call, run.callee, callee, run.labelAt, linked, clear, ⟨dst, rfl⟩,
      ⟨_, _, sourceAt, ?_, sourceRead, reads.trans sourceRead⟩, dst, rfl, rfl, rfl, ?_, .unprotected noHandler clear rfl rfl,
      fun _ _ _ _ held _ => by
        have held : s.frame.handlers = _ := held
        rw [noHandler] at held
        cases held⟩
    · simpa [call, DirectContinuationCall.targetBlock, run.result, dst] using fetched
    · intro value
      rw [LiftSsaExt.Program.returnCaller_clear program (call.saved t) clear]
      exact resume value
  | some edge =>
    obtain ⟨_, target, shape, found, rfl⟩ := annotated
    obtain rfl := FullSsa.Block.control.inj shape
    have fetched : program.fetch t.frame.point = some (.caughtCall (.callDirect targetPc
        (run.args.val.map (CoreToFullSsa.operand site.entry.params.val)) (.keepMany [dst])) target) := by
      simpa [run.result, dst] using fetched
    let call : DirectContinuationCall := ⟨sourcePc, targetPc, [dst], some target, values⟩
    obtain ⟨handler, outer, handlers⟩ : ∃ handler outer, s.frame.handlers = handler :: outer := by
      cases handlers : s.frame.handlers with
      | cons handler outer => exact ⟨handler, outer, rfl⟩
      | nil =>
        rw [handlers] at active
        have empty := List.reverse_eq_nil_iff.mp (List.forall₂_nil_left_iff.mp active)
        cases installation.mpr (protection.mpr empty)
    refine ⟨call, run.callee, callee, run.labelAt, linked, clear, ⟨dst, rfl⟩,
      ⟨_, _, sourceAt, fetched, sourceRead, reads.trans sourceRead⟩, dst, rfl, rfl, rfl, ?_,
      .guarded handler target.handler outer handlers rfl
        (cursor.landing _ _ _ _ _ _ _ handlers installedAt found) rfl rfl,
      fun beam ssa outer' exc sourceHandlers targetHandlers => by
        have sourceHandlers : s.frame.handlers = beam :: outer' := sourceHandlers
        rw [handlers] at sourceHandlers
        obtain ⟨rfl, rfl⟩ := List.cons.inj sourceHandlers
        obtain rfl : target.handler = ssa := (List.cons.inj (show [target.handler] = [ssa] from targetHandlers)).1
        exact cursor.origin _ _ _ _ _ _ _ handlers installedAt found exc⟩
    intro value
    change FrameSite core _ { (program.returnCaller (LiftSsaExt.protectedContinuation t target 0 (some [dst]))).frame with
      regs := (program.returnCaller (LiftSsaExt.protectedContinuation t target 0 (some [dst]))).frame.regs.write dst value }
    rw [LiftSsaExt.returnCaller_protected program t 0 (some [dst]) fetched clear]
    exact resume value

/-- A caller without a handler makes an ordinary linked call. -/
theorem PlacedDirectCall.ordinary {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} {call : DirectContinuationCall}
    (placed : PlacedDirectCall core source program s t call) (noHandler : s.frame.handlers = []) :
    call.handler = none := by
  obtain ⟨_, _, _, _, _, protection, _⟩ := placed.saved
  cases installed : call.handler with
  | none => rfl
  | some edge =>
    simp only [DirectContinuationCall.saved, installed] at protection
    cases protection with
    | unprotected _ impossible => cases impossible
    | guarded _ _ _ handlers => cases noHandler.symm.trans handlers

/-- The call is a covered step of the general trace once its linked callee
entry is paired with the source entry. An exact target width is available for
ordinary calls. -/
theorem PlacedDirectCall.continuing {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} {call : DirectContinuationCall}
    {width : Option Nat} (placed : PlacedDirectCall core source program s t call)
    (site : FramePlacement core s.frame t.frame)
    (entry : CalleeEntry core program (call.sourceState runtime s).frame (call.targetState runtime t).frame width)
    (measured : call.handler = none ∨ width = none) : ContinuingSite runtime source program core s t width := by
  obtain ⟨sourcePc, targetPc, dsts, handler, values⟩ := call
  obtain ⟨clear, ⟨dst, rfl⟩, ⟨args, operands, sourceAt, targetAt, sourceRead, targetRead⟩, saved⟩ := placed
  cases handler with
  | none => exact .placed site (.call .direct sourceAt targetAt sourceRead targetRead trivial (.resume dst saved) entry)
  | some edge =>
    obtain rfl := measured.resolve_left nofun
    exact .protectedCall (.direct sourcePc targetPc [dst] sourceAt targetAt sourceRead targetRead) clear saved entry

/-- The same call is a guarded transfer at the lifted stage. Its saved frames
carry the full emission relation, which later stages relocate. -/
theorem PlacedDirectCall.guarded {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' t' : State World} {call : DirectContinuationCall}
    (placed : PlacedDirectCall core source program s t call)
    (sourceRun : LiftGuard.sourceStep runtime source s = .next [] s')
    (targetRun : LiftSsaExt.step runtime program t = .next [] t') :
    GuardedContinuationStep core (SavedFramesAgree core program) program program [] runtime source
      (s, t) (s', t') (.calling call) := by
  obtain ⟨args, operands, sourceAt, targetAt, sourceRead, targetRead⟩ := placed.rows
  exact .of_direct_call sourceAt targetAt sourceRead targetRead (fun _ => placed.clear)
    (fun ⟨_, _, _, _, _, protection, _⟩ => protection) (.emitted placed.saved) sourceRun targetRun

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
