import BeamcProofs.Sim.BeamToSsa.LiftRelocBitLoops
import BeamcProofs.Sim.BeamToSsa.LiftRelocBitstring
import BeamcProofs.Sim.BeamToSsa.LiftRelocFloat
import BeamcProofs.Sim.BeamToSsa.LiftRelocMisc
import BeamcProofs.Sim.BeamToSsa.LiftRelocMsg

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.RebaseLiterals (RebasedInstr)
open BeamcProofs.Opt.Escape (loop_success)

private theorem jump_lift_parts {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 61#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ arg label target args,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 0#usize = ok arg ∧
      BeamcCore.Lift.ssa.lift.label_of arg = ok label ∧ FnLift.target state input label index = ok (.Ok (target, args)) ∧
      FnLift.terminate state (.Jump target args) = ok after ∧ skip = 0#usize := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rw [FnLift.lift_instr, indexed, bind_ok, opcode] at run
  obtain ⟨arg, argAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨label, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨status, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok edge =>
    obtain ⟨target, args⟩ := edge
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, alloc.vec.Vec.deref_mut,
      ssa.lift.finish_jump, uncurry_apply_pair] at run
    obtain ⟨⟨out, cur⟩, closed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨arg, label, target, args, argAt, decoded, resolved, ?_, (core.result.Result.Ok.inj width).symm⟩
    simp only [FnLift.terminate, lift, bind_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    rw [closed, bind_ok]
    rfl

/-- A real JUMP reads a common label, retains the same target arguments,
and closes the current block with the same terminator. -/
theorem jump_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize} {ins : beam.BeamInstr}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 61#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨arg, label, target, args, argAt, decoded, resolved, closed, rfl⟩ :=
    jump_lift_parts found opcode run
  obtain ⟨movedArg, movedLabel, movedTarget, movedArgs, movedArgAt, movedDecoded, movedResolved,
    movedClosed, rfl⟩ := jump_lift_parts (sameCode ▸ found) opcode movedRun
  obtain rfl := Result.ok_injective (argAt.symm.trans movedArgAt)
  obtain rfl := Result.ok_injective (decoded.symm.trans movedDecoded)
  rw [label_target_relocated paired sameCode, resolved] at movedResolved
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective movedResolved))
  exact ⟨rfl, terminate_same_relocated paired closed movedClosed⟩

private abbrev SwitchCursor := alloc.vec.Vec ssa.SwitchCase × Bool × Usize

private def switchCasesBody (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (index : Usize) (cursor : SwitchCursor) :=
  FnLift.switch_cases_loop.body state input.atoms input.extra input.m input.mc input.lits
    entries index cursor.1 cursor.2.1 cursor.2.2

/-- The real compact switch table makes identical key classifications and
resolves identical targets and edge arguments during relocation. -/
theorem switch_cases_relocated {base delta : U32} {source shifted : FnLift}
    {input shiftedInput : LiftInput} (paired : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (entries : Slice beam.BeamArg) (index : Usize) :
    FnLift.switch_cases shifted shiftedInput entries index = FnLift.switch_cases source input entries index := by
  have step : switchCasesBody shifted shiftedInput entries index = switchCasesBody source input entries index := by
    funext ⟨cases, keys, k⟩
    have target (label : U32) :
        FnLift.target shifted ⟨shiftedInput.atoms, shiftedInput.extra, shiftedInput.m,
          shiftedInput.mc, shiftedInput.lits⟩ label index =
        FnLift.target source ⟨input.atoms, input.extra, input.m, input.mc, input.lits⟩ label index :=
      label_target_relocated paired sameCode label index
    simp only [switchCasesBody, FnLift.switch_cases_loop.body, target]
    simp only [← sameContext]
  unfold FnLift.switch_cases
  apply congrArg (Std.bind _)
  funext count
  change loop (switchCasesBody shifted shiftedInput entries index) _ =
    loop (switchCasesBody source input entries index) _
  rw [step]

private theorem select_comparison_parts {state after : FnLift} {input : LiftInput}
    {value : ssa.ValId} {key targetArg : beam.BeamArg} {index : Usize}
    (run : FnLift.lift_select_comparison state input value key targetArg index = ok (.Ok (), after)) :
    ∃ keyVal readState cond compared label target args next allocated closed,
      FnLift.read state input key index = ok (.Ok keyVal, readState) ∧
      FnLift.prim1 readState (.Cmp .EqExact)
        (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [value, keyVal])))
        .Bool none = ok (cond, compared) ∧
      BeamcCore.Lift.ssa.lift.label_of targetArg = ok label ∧
      FnLift.target compared input label index = ok (.Ok (target, args)) ∧
      FnLift.new_block compared = ok (next, allocated) ∧
      FnLift.terminate allocated (.Branch cond target args next (alloc.vec.Vec.new ssa.ValId)) = ok closed ∧
      after = { closed with cur := some next } := by
  unfold FnLift.lift_select_comparison at run
  obtain ⟨⟨status, readState⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, lift, bind_ok] at run
    obtain ⟨⟨cond, compared⟩, primitive, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨label, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨status, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok edge =>
      obtain ⟨target, args⟩ := edge
      simp only [bind_ok] at run
      obtain ⟨⟨next, allocated⟩, created, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨closed, terminated, run⟩ := (bind_eq_ok _ _ _).mp run
      exact ⟨value, readState, cond, compared, label, target, args, next, allocated, closed,
        read, primitive, decoded, resolved, created, terminated, (Prod.mk.inj (Result.ok_injective run)).2.symm⟩

private theorem select_comparison_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {value : ssa.ValId} {key targetArg : beam.BeamArg} {index : Usize}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (run : FnLift.lift_select_comparison source input value key targetArg index = ok (.Ok (), after))
    (movedRun : FnLift.lift_select_comparison shifted shiftedInput value key targetArg index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  obtain ⟨_, _, _, _, _, _, _, next, _, _, read, primitive, decoded, resolved, created, terminated, rfl⟩ :=
    select_comparison_parts run
  obtain ⟨_, _, _, _, _, _, _, movedNext, _, _, movedRead, movedPrimitive, movedDecoded, movedResolved,
    movedCreated, movedTerminated, rfl⟩ := select_comparison_parts movedRun
  obtain ⟨rfl, reads⟩ := read_relocated paired sameContext (prepared _) read movedRead
  obtain ⟨rfl, compared⟩ := prim1_relocated reads primitive movedPrimitive
  obtain rfl := Result.ok_injective (decoded.symm.trans movedDecoded)
  rw [label_target_relocated compared sameCode, resolved] at movedResolved
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective movedResolved))
  obtain ⟨sameNext, allocated⟩ := new_block_relocated compared created movedCreated
  subst movedNext
  have branch := terminate_same_relocated allocated terminated movedTerminated
  exact ⟨branch.originalBase, branch.shiftedBase,
    congrArg (fun s : FnLift => { s with cur := some next }) branch.fields, branch.blockCount, branch.blocks⟩

private abbrev SelectResult := core.result.Result Unit CompileError × FnLift
private abbrev SelectCursor := FnLift × Usize

private def selectFallbackBody (input : LiftInput) (value : ssa.ValId)
    (entries : Slice beam.BeamArg) (index : Usize) (cursor : SelectCursor) :=
  FnLift.lift_select_fallback_loop.body input.atoms input.extra input.m input.mc input.lits
    value entries index cursor.1 cursor.2

private inductive SelectFallbackStep (input : LiftInput) (value : ssa.ValId)
    (entries : Slice beam.BeamArg) (index : Usize) (state : FnLift) (k : Usize) :
    ControlFlow SelectCursor SelectResult → Prop
  | next {key target : beam.BeamArg} {j next : Usize} {after : FnLift} :
      k + 1#usize = ok j → j < Slice.len entries →
      Slice.index_usize entries k = ok key → Slice.index_usize entries j = ok target →
      FnLift.lift_select_comparison state input value key target index = ok (.Ok (), after) →
      k + 2#usize = ok next →
      SelectFallbackStep input value entries index state k (.cont (after, next))
  | finish {j : Usize} : k + 1#usize = ok j → ¬ j < Slice.len entries →
      SelectFallbackStep input value entries index state k (.done (.Ok (), state))
  | failed {error : CompileError} {after : FnLift} :
      SelectFallbackStep input value entries index state k (.done (.Err error, after))

private theorem select_fallback_step {input : LiftInput} {value : ssa.ValId}
    {entries : Slice beam.BeamArg} {index k : Usize} {state : FnLift} {flow : ControlFlow SelectCursor SelectResult}
    (run : selectFallbackBody input value entries index (state, k) = ok flow) :
    SelectFallbackStep input value entries index state k flow := by
  simp only [selectFallbackBody, FnLift.lift_select_fallback_loop.body] at run
  obtain ⟨j, advance, run⟩ := (bind_eq_ok _ _ _).mp run
  by_cases within : j < Slice.len entries
  · simp only [ite_eq_left within] at run
    obtain ⟨key, keyAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨target, targetAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨status, after⟩, compared, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Ok value =>
      cases value
      simp only [core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, bind_ok] at run
      obtain ⟨next, nextAt, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := (Result.ok_injective run).symm
      exact .next advance within keyAt targetAt compared nextAt
    | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      rw [bind_ok] at run
      change Std.bind (Std.bind (ok (core.convert.FromSame.from err))
        (fun v => ok (core.result.Result.Err v))) (fun r => ok (.done (r, after))) = ok flow at run
      rw [bind_ok, bind_ok] at run
      obtain rfl := (Result.ok_injective run).symm
      exact .failed
  · simp only [ite_eq_right within] at run
    obtain rfl := (Result.ok_injective run).symm
    exact .finish advance within

/-- The production fallback walks the same pairs, comparing keys after
the actual operand read and allocating the same fallthrough blocks. -/
theorem select_fallback_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {value : ssa.ValId} {entries : Slice beam.BeamArg} {index : Usize}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (run : FnLift.lift_select_fallback source input value entries index = ok (.Ok (), after))
    (movedRun : FnLift.lift_select_fallback shifted shiftedInput value entries index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  let left := selectFallbackBody input value entries index
  let right := selectFallbackBody shiftedInput value entries index
  let inv (cursor : SelectCursor) :=
    ∃ moved, RelatedStates base delta cursor.1 moved ∧
      loop right (moved, cursor.2) = ok (.Ok (), movedAfter)
  let post (out : SelectResult) := out.1 = .Ok () → RelatedStates base delta out.2 movedAfter
  change loop left (source, 0#usize) = _ at run
  change loop right (shifted, 0#usize) = _ at movedRun
  refine loop_success left inv post ?_ ?_ _ _ ⟨shifted, paired, movedRun⟩ run rfl
  · rintro ⟨state, k⟩ next ⟨moved, paired, walked⟩ one
    change left (state, k) = _ at one
    cases select_fallback_step one with
    | next advance within key target compared nextAt =>
      change loop right (moved, k) = _ at walked
      rw [loop.eq_1] at walked
      obtain ⟨flow, movedStep, walked⟩ := (bind_eq_ok _ _ _).mp walked
      change selectFallbackBody shiftedInput value entries index (moved, k) = ok flow at movedStep
      cases select_fallback_step movedStep with
      | next movedAdvance _ movedKey movedTarget movedCompared movedNext =>
        obtain rfl := Result.ok_injective (advance.symm.trans movedAdvance)
        obtain rfl := Result.ok_injective (key.symm.trans movedKey)
        obtain rfl := Result.ok_injective (target.symm.trans movedTarget)
        obtain rfl := Result.ok_injective (nextAt.symm.trans movedNext)
        exact ⟨_, select_comparison_relocated paired sameCode sameContext prepared compared movedCompared, walked⟩
      | finish movedAdvance outside =>
        obtain rfl := Result.ok_injective (advance.symm.trans movedAdvance)
        exact (outside within).elim
      | failed => cases Result.ok_injective walked
  · rintro ⟨state, k⟩ result ⟨moved, paired, walked⟩ one success
    change left (state, k) = _ at one
    cases select_fallback_step one with
    | finish advance outside =>
      have finished : right (moved, k) = ok (.done (.Ok (), moved)) := by
        simp only [right, selectFallbackBody, FnLift.lift_select_fallback_loop.body,
          advance, bind_ok, ite_eq_right outside]
      change loop right (moved, k) = _ at walked
      rw [loop.eq_1, finished, bind_ok] at walked
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective walked)
      exact paired
    | failed => cases success

def selectKind (ins : beam.BeamInstr) : ssa.SwitchKind :=
  if ins.opcode = beam.opcodes.OP_SELECT_TUPLE_ARITY then .TupleArity else .Exact

inductive SelectFinish (state : FnLift) (input : LiftInput) (ins : beam.BeamInstr)
    (value : ssa.ValId) (entries : Slice beam.BeamArg) (defaultTarget : ssa.BlockId)
    (defaultArgs : alloc.vec.Vec ssa.ValId) (cases : alloc.vec.Vec ssa.SwitchCase) (index : Usize) :
    Bool → FnLift → Prop
  | table {after : FnLift} :
      FnLift.terminate state (.Switch value (selectKind ins) cases defaultTarget defaultArgs) = ok after →
      SelectFinish state input ins value entries defaultTarget defaultArgs cases index true after
  | fallback {compared after : FnLift} :
      FnLift.lift_select_fallback state input value entries index = ok (.Ok (), compared) →
      FnLift.terminate compared (.Jump defaultTarget defaultArgs) = ok after →
      SelectFinish state input ins value entries defaultTarget defaultArgs cases index false after

theorem lift_select_parts {state after : FnLift} {input : LiftInput} {index : Usize}
    (run : FnLift.lift_select state input index = ok (.Ok (), after)) :
    ∃ ins operand value readState entriesArg entries failArg label defaultTarget defaultArgs cases allKeys,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr) input.m.code index = ok ins ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 0#usize = ok operand ∧
      FnLift.read state input operand index = ok (.Ok value, readState) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 2#usize = ok entriesArg ∧
      BeamcCore.Lift.ssa.lift.list_of entriesArg = ok entries ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 1#usize = ok failArg ∧
      BeamcCore.Lift.ssa.lift.label_of failArg = ok label ∧
      FnLift.target readState input label index = ok (.Ok (defaultTarget, defaultArgs)) ∧
      FnLift.switch_cases readState input entries index = ok (.Ok (cases, allKeys)) ∧
      SelectFinish readState input ins value entries defaultTarget defaultArgs cases index allKeys after := by
  unfold FnLift.lift_select at run
  obtain ⟨ins, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨operand, argAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨status, readState⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, bind_ok] at run
    obtain ⟨entriesArg, entriesAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨entries, decodedEntries, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨failArg, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨label, decodedLabel, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨status, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok edge =>
      obtain ⟨defaultTarget, defaultArgs⟩ := edge
      simp only [uncurry_apply_pair, bind_ok] at run
      obtain ⟨status, switched, run⟩ := (bind_eq_ok _ _ _).mp run
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok result =>
        obtain ⟨cases, allKeys⟩ := result
        simp only [uncurry_apply_pair, bind_ok] at run
        refine ⟨ins, operand, value, readState, entriesArg, entries, failArg, label,
          defaultTarget, defaultArgs, cases, allKeys, indexed, argAt, read, entriesAt, decodedEntries,
          failAt, decodedLabel, resolved, switched, ?_⟩
        cases allKeys
        · simp only [Bool.false_eq_true, ite_false] at run
          obtain ⟨⟨status, compared⟩, walked, run⟩ := (bind_eq_ok _ _ _).mp run
          cases status with
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
          | Ok value =>
            cases value
            simp only [uncurry_apply_pair, bind_ok] at run
            obtain ⟨closed, terminated, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            exact .fallback walked terminated
        · simp only [ite_true, lift, alloc.vec.Vec.deref_mut, bind_ok, ssa.lift.finish_switch] at run
          have kind : (if ins.opcode = beam.opcodes.OP_SELECT_TUPLE_ARITY
              then ok ssa.SwitchKind.TupleArity else ok ssa.SwitchKind.Exact) =
              ok (selectKind ins) := by
            unfold selectKind
            split <;> simp_all
          rw [kind, bind_ok] at run
          obtain ⟨⟨blocks, cur⟩, closed, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          refine .table ?_
          simp only [FnLift.terminate, lift, alloc.vec.Vec.deref_mut, bind_ok]
          change Std.bind (ssa.lift.terminate_block readState.blocks.slice readState.cur
            (.Switch value (selectKind ins) cases defaultTarget defaultArgs)) _ = _
          rw [closed, bind_ok]
          rfl

/-- Both actual select lowering paths relocate: the compact switch table
retains its keys and destinations, and the comparison chain relocates each read. -/
theorem lift_select_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {index : Usize}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (run : FnLift.lift_select source input index = ok (.Ok (), after))
    (movedRun : FnLift.lift_select shifted shiftedInput index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, indexed, argAt, read, entriesAt, decodedEntries,
    failAt, decodedLabel, resolved, switched, finished⟩ := lift_select_parts run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, movedIndexed, movedArgAt, movedRead, movedEntriesAt,
    movedDecodedEntries, movedFailAt, movedDecodedLabel, movedResolved, movedSwitched,
    movedFinished⟩ := lift_select_parts movedRun
  rw [← sameCode] at movedIndexed
  obtain rfl := Result.ok_injective (indexed.symm.trans movedIndexed)
  obtain rfl := Result.ok_injective (argAt.symm.trans movedArgAt)
  obtain ⟨rfl, reads⟩ := read_relocated paired sameContext (prepared _) read movedRead
  obtain rfl := Result.ok_injective (entriesAt.symm.trans movedEntriesAt)
  obtain rfl := Result.ok_injective (decodedEntries.symm.trans movedDecodedEntries)
  obtain rfl := Result.ok_injective (failAt.symm.trans movedFailAt)
  obtain rfl := Result.ok_injective (decodedLabel.symm.trans movedDecodedLabel)
  rw [label_target_relocated reads sameCode, resolved] at movedResolved
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective movedResolved))
  rw [switch_cases_relocated reads sameCode sameContext, switched] at movedSwitched
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective movedSwitched))
  cases finished with
  | table closed =>
    cases movedFinished with
    | table movedClosed => exact terminate_same_relocated reads closed movedClosed
  | fallback walked closed =>
    cases movedFinished with
    | fallback movedWalked movedClosed =>
      exact terminate_same_relocated
        (select_fallback_relocated reads sameCode sameContext prepared walked movedWalked) closed movedClosed

theorem select_dispatch_parts {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    FnLift.lift_select state input index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rw [FnLift.lift_instr, indexed, bind_ok] at run
  rcases opcode with code | code <;> rw [code] at run
  all_goals
    obtain ⟨⟨status, guarded⟩, guard, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok value =>
      cases value
      simp only [core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, bind_ok] at run
      obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      simp only [FnLift.lift_guard] at guard
      obtain ⟨⟨status, selected⟩, selectedRun, guard⟩ := (bind_eq_ok _ _ _).mp guard
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at guard
      | Ok value =>
        cases value
        simp only [core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, bind_ok] at guard
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective guard)
        exact ⟨selectedRun, (core.result.Result.Ok.inj width).symm⟩

/-- SELECT_VAL and SELECT_TUPLE_ARITY route through the same proved select
emitter, including its non-switch-key fallback. -/
theorem select_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize} {ins : beam.BeamInstr}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨selected, rfl⟩ := select_dispatch_parts found opcode run
  obtain ⟨movedSelected, rfl⟩ := select_dispatch_parts (sameCode ▸ found) opcode movedRun
  exact ⟨rfl, lift_select_relocated paired sameCode sameContext prepared selected movedSelected⟩

theorem raise_error_parts {state after : FnLift} {input : LiftInput}
    {reason : ssa.ValId} {index : Usize}
    (run : FnLift.raise_error state input reason index = ok (.Ok (), after)) :
    ∃ edge ready, FnLift.exc_edge state input index = ok (.Ok edge, ready) ∧
      match edge with
      | none =>
        FnLift.terminate ready (.Raise beamc_core.abi.EXC_ERROR reason) = ok after
      | some target =>
        ∃ raised, FnLift.prim0 ready (.Raise beamc_core.abi.EXC_ERROR)
          (LiftGuard.singletonArgument reason) (some target) = ok raised ∧
          FnLift.terminate raised .Unreachable = ok after := by
  unfold FnLift.raise_error at run
  obtain ⟨⟨status, ready⟩, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok edge =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair] at run
    refine ⟨edge, ready, resolved, ?_⟩
    cases edge with
    | none =>
      simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, ssa.lift.finish_raise] at run
      obtain ⟨⟨blocks, cur⟩, closed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      simp only [FnLift.terminate, lift, alloc.vec.Vec.deref_mut, bind_ok]
      change Std.bind (ssa.lift.terminate_block ready.blocks.slice ready.cur
        (.Raise beamc_core.abi.EXC_ERROR reason)) _ = _
      rw [closed, bind_ok]
      rfl
    | some target =>
      simp only [lift, bind_ok] at run
      obtain ⟨raised, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨closed, terminated, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨raised, emitted, terminated⟩

/-- A raising terminator or a protected raise primitive uses the same resolved
exception edge in the relocated block table. -/
theorem raise_error_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {reason : ssa.ValId} {index : Usize}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (run : FnLift.raise_error source input reason index = ok (.Ok (), after))
    (movedRun : FnLift.raise_error shifted shiftedInput reason index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  obtain ⟨edge, ready, resolved, finish⟩ := raise_error_parts run
  obtain ⟨movedEdge, _, movedResolved, movedFinish⟩ := raise_error_parts movedRun
  obtain ⟨sameEdge, reached⟩ := exception_edge_relocated paired sameCode resolved movedResolved
  subst movedEdge
  cases edge with
  | none => exact terminate_same_relocated reached finish movedFinish
  | some _ =>
    obtain ⟨_, emitted, closed⟩ := finish
    obtain ⟨_, movedEmitted, movedClosed⟩ := movedFinish
    exact terminate_same_relocated (prim0_relocated reached emitted movedEmitted) closed movedClosed

theorem raise_tagged_parts {state after : FnLift} {input : LiftInput}
    {tag : U32} {arg : beam.BeamArg} {index : Usize}
    (run : FnLift.raise_tagged state input tag arg index = ok (.Ok (), after)) :
    ∃ value readState atom atomState reason allocated bundled,
      FnLift.read state input arg index = ok (.Ok value, readState) ∧
      FnLift.const_atom_g readState tag = ok (atom, atomState) ∧
      FnLift.new_val atomState .Term = ok (reason, allocated) ∧
      FnLift.emit allocated (.MakeTuple reason
        (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [atom, value]))) false) = ok bundled ∧
      FnLift.raise_error bundled input reason index = ok (.Ok (), after) := by
  unfold FnLift.raise_tagged at run
  obtain ⟨⟨status, readState⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair] at run
    obtain ⟨⟨atom, atomState⟩, constant, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨reason, allocated⟩, created, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [uncurry_apply_pair, lift, bind_ok] at run
    obtain ⟨bundled, constructed, run⟩ := (bind_eq_ok _ _ _).mp run
    exact ⟨value, readState, atom, atomState, reason, allocated, bundled, read, constant, created,
      constructed, run⟩

private theorem raise_tagged_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {tag : U32} {arg : beam.BeamArg} {index : Usize}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ k root, FnLift.lit_root source input k = ok root → root.val < base.val)
    (run : FnLift.raise_tagged source input tag arg index = ok (.Ok (), after))
    (movedRun : FnLift.raise_tagged shifted shiftedInput tag arg index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  obtain ⟨_, _, _, _, _, _, _, read, constant, created, constructed, raised⟩ := raise_tagged_parts run
  obtain ⟨_, _, _, _, _, _, _, movedRead, movedConstant, movedCreated, movedTuple, movedRaised⟩ :=
    raise_tagged_parts movedRun
  obtain ⟨rfl, reads⟩ := read_relocated paired sameContext prepared read movedRead
  obtain ⟨rfl, atoms⟩ := const_atom_relocated reads constant movedConstant
  obtain ⟨rfl, allocated⟩ := new_value_relocated atoms created movedCreated
  exact raise_error_relocated (emit_relocated allocated (by rfl) constructed movedTuple) sameCode raised movedRaised

/-- Exceptions whose reason is constructed from a fixed or prepared atom. -/
inductive RaiseKind where
  | badMatch | ifEnd | caseEnd | tryCaseEnd | badRecord

def raiseOpcode : RaiseKind → U16
  | .badMatch => 72#u16
  | .ifEnd => 73#u16
  | .caseEnd => 74#u16
  | .tryCaseEnd => 107#u16
  | .badRecord => 180#u16

def raiseTag (extra : Array U32 7#usize) (kind : RaiseKind) : Result U32 :=
  match kind with
  | .badMatch => ok beamc_core.abi.ATOM_BADMATCH
  | .ifEnd => ok beamc_core.abi.ATOM_IF_CLAUSE
  | .caseEnd => ok beamc_core.abi.ATOM_CASE_CLAUSE
  | .tryCaseEnd => Array.index_usize extra BeamcCore.Lift.ssa.program.XA_TRY_CLAUSE
  | .badRecord => ok beamc_core.abi.ATOM_BADRECORD

def raiseBody (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (kind : RaiseKind) (index : Usize) : LiftResult Unit := do
  let tag ← raiseTag input.extra kind
  match kind with
  | .ifEnd =>
    let (reason, ready) ← FnLift.const_atom_g state tag
    continueLift (FnLift.raise_error ready input reason index) (fun _ next => ok (.Ok (), next))
  | _ =>
    let arg ← Slice.index_usize args 0#usize
    continueLift (FnLift.raise_tagged state input tag arg index) (fun _ next => ok (.Ok (), next))

private theorem raise_body_eq (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (kind : RaiseKind) (index : Usize) :
    FnLift.lift_exception state input args (raiseOpcode kind) index = raiseBody state input args kind index := by
  cases kind <;> simp only [raiseOpcode] <;> unfold FnLift.lift_exception <;>
    beamc_lift_reduce_head <;> simp only [raiseBody, raiseTag, continueLift, bind_ok]
  all_goals repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

theorem raise_dispatch_parts {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr} {kind : RaiseKind}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = raiseOpcode kind)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    raiseBody state input ins.args.deref kind index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have unfolded : FnLift.lift_instr state input index block =
      continueLift (FnLift.lift_exception state input ins.args.deref (raiseOpcode kind) index)
        (fun _ next => ok (.Ok 0#usize, next)) := by
    rw [FnLift.lift_instr, indexed, bind_ok, opcode]
    cases kind <;> dsimp only [raiseOpcode] <;> beamc_lift_reduce_head <;> unfold continueLift
    all_goals repeat' first
      | rfl
      | (apply bind_cont_congr; intro value)
      | split
  rw [unfolded, raise_body_eq] at run
  obtain ⟨⟨⟩, _, emitted, eq⟩ := lift_continue_success run
  obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
  exact ⟨emitted, (core.result.Result.Ok.inj width).symm⟩

/-- The five fixed-reason exception opcodes relocate the real reason read
and the actual protected or unprotected exception exit. -/
theorem raise_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize}
    {ins : beam.BeamInstr} {kind : RaiseKind}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameContext : input.mc = shiftedInput.mc) (sameExtra : input.extra = shiftedInput.extra)
    (prepared : ∀ k root, FnLift.lit_root source input k = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = raiseOpcode kind)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨emitted, rfl⟩ := raise_dispatch_parts found opcode run
  obtain ⟨movedEmitted, rfl⟩ := raise_dispatch_parts (sameCode ▸ found) opcode movedRun
  refine ⟨rfl, ?_⟩
  unfold raiseBody at emitted movedEmitted
  rw [← sameExtra] at movedEmitted
  obtain ⟨tag, chosen, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  rw [chosen, bind_ok] at movedEmitted
  cases kind with
  | ifEnd =>
    obtain ⟨⟨reason, ready⟩, constant, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
    obtain ⟨⟨movedReason, movedReady⟩, movedConstant, movedEmitted⟩ := (bind_eq_ok _ _ _).mp movedEmitted
    obtain ⟨⟨⟩, _, raised, finished⟩ := lift_continue_success emitted
    obtain ⟨⟨⟩, _, movedRaised, movedFinished⟩ := lift_continue_success movedEmitted
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective movedFinished)
    obtain ⟨rfl, atoms⟩ := const_atom_relocated paired constant movedConstant
    exact raise_error_relocated atoms sameCode raised movedRaised
  | badMatch | caseEnd | tryCaseEnd | badRecord =>
    obtain ⟨arg, indexed, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
    rw [indexed, bind_ok] at movedEmitted
    obtain ⟨⟨⟩, _, raised, finished⟩ := lift_continue_success emitted
    obtain ⟨⟨⟩, _, movedRaised, movedFinished⟩ := lift_continue_success movedEmitted
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective movedFinished)
    exact raise_tagged_relocated paired sameCode sameContext prepared raised movedRaised

private def clearHandlerRegister (state : FnLift) (slot : Option U32) : Result FnLift :=
  match slot with
  | none => ok state
  | some slot => do
    let i ← lift (UScalar.cast .Usize slot)
    let (_, write) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId)) state.regs i
    ok { state with regs := write none }

private theorem clear_handler_register_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {slot : Option U32} (paired : RelatedStates base delta source shifted)
    (run : clearHandlerRegister source slot = ok after)
    (movedRun : clearHandlerRegister shifted slot = ok movedAfter) :
    RelatedStates base delta after movedAfter := by
  cases slot with
  | none =>
    obtain rfl := (Result.ok_injective run).symm
    obtain rfl := (Result.ok_injective movedRun).symm
    exact paired
  | some reg =>
    have sameRegs := congrArg FnLift.regs paired.fields
    change shifted.regs = source.regs at sameRegs
    simp only [clearHandlerRegister, sameRegs, lift, bind_ok] at run movedRun
    obtain ⟨⟨_, write⟩, found, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [found, bind_ok] at movedRun
    obtain rfl := (Result.ok_injective run).symm
    obtain rfl := (Result.ok_injective movedRun).symm
    exact with_registers_relocated paired (write none)

private def defineExceptionRegs (state : FnLift) (cls reason stack : ssa.ValId) : LiftResult Unit := do
  let (_, writeClass) ← alloc.vec.Vec.index_mut
    (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId)) state.regs 0#usize
  let (_, writeReason) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId))
    (writeClass (some cls)) 1#usize
  let (_, writeStack) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId))
    (writeReason (some reason)) 2#usize
  ok (.Ok (), { state with regs := writeStack (some stack) })

private def finishTryCase (state : FnLift) : LiftResult Unit := do
  let (cls, state) ← FnLift.new_val state .Term
  let (reason, state) ← FnLift.new_val state .Term
  let (stack, state) ← FnLift.new_val state .Term
  let read ← ssa.lift.get_exception_instr cls reason stack
  let emitted ← FnLift.emit state read
  let clobbered ← FnLift.clobber_x emitted
  defineExceptionRegs clobbered cls reason stack

private theorem finish_try_case_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    (paired : RelatedStates base delta source shifted)
    (run : finishTryCase source = ok (.Ok (), after))
    (movedRun : finishTryCase shifted = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  unfold finishTryCase at run movedRun
  obtain ⟨⟨_, _⟩, cls, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, movedCls, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨rfl, paired⟩ := new_value_relocated paired cls movedCls
  obtain ⟨⟨_, _⟩, reason, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, movedReason, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨rfl, paired⟩ := new_value_relocated paired reason movedReason
  obtain ⟨⟨_, _⟩, stack, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, movedStack, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨rfl, paired⟩ := new_value_relocated paired stack movedStack
  obtain ⟨read, built, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [uncurry_apply_pair, built, bind_ok] at movedRun
  obtain ⟨_, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, movedEmitted, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  have unchanged : RebasedInstr base delta read read := by
    simp only [ssa.lift.get_exception_instr] at built
    obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built
    obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built
    obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built
    obtain rfl := Result.ok_injective built
    rfl
  have paired := emit_relocated paired unchanged emitted movedEmitted
  obtain ⟨cleared, clobbered, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedCleared, movedClobbered, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  have paired := clobber_x_relocated paired clobbered movedClobbered
  have sameRegs := congrArg FnLift.regs paired.fields
  change movedCleared.regs = cleared.regs at sameRegs
  unfold defineExceptionRegs at run movedRun
  rw [sameRegs] at movedRun
  obtain ⟨⟨_, _⟩, writeClass, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [writeClass, bind_ok] at movedRun
  obtain ⟨⟨_, _⟩, writeReason, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [uncurry_apply_pair, writeReason, bind_ok] at movedRun
  obtain ⟨⟨_, _⟩, writeStack, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [uncurry_apply_pair, writeStack, bind_ok] at movedRun
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
  exact with_registers_relocated paired _

private def tryCaseBody (state : FnLift) (input : LiftInput)
    (args : Slice beam.BeamArg) (index : Usize) : LiftResult Unit := do
  let operand ← Slice.index_usize args 0#usize
  let slot ← FnLift.rid state operand
  let cleared ← clearHandlerRegister state slot
  continueLift (FnLift.apply_hstack cleared input index) (fun _ next => finishTryCase next)

private theorem lift_try_case_eq (state : FnLift) (input : LiftInput)
    (args : Slice beam.BeamArg) (index : Usize) :
    FnLift.lift_exception state input args 106#u16 index = tryCaseBody state input args index := by
  unfold FnLift.lift_exception
  beamc_lift_reduce_head
  simp only [tryCaseBody, clearHandlerRegister, continueLift, finishTryCase, defineExceptionRegs]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

private theorem try_case_dispatch_body {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 106#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    tryCaseBody state input ins.args.deref index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have shape : FnLift.lift_instr state input index block =
      continueLift (FnLift.lift_exception state input ins.args.deref 106#u16 index)
        (fun _ next => ok (.Ok 0#usize, next)) := by
    rw [FnLift.lift_instr, indexed, bind_ok, opcode]
    beamc_lift_reduce_head
    unfold continueLift
    repeat' first
      | rfl
      | (apply bind_cont_congr; intro value)
      | split
  rw [shape, lift_try_case_eq] at run
  obtain ⟨⟨⟩, _, lowered, finished⟩ := lift_continue_success run
  obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  exact ⟨lowered, (core.result.Result.Ok.inj width).symm⟩

/-- TRY_CASE relocates the full handler pop, exception read and register
definitions for every successful decoded operand. -/
theorem try_case_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize} {ins : beam.BeamInstr}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 106#u16)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨lowered, rfl⟩ := try_case_dispatch_body found opcode run
  obtain ⟨movedLowered, rfl⟩ := try_case_dispatch_body (sameCode ▸ found) opcode movedRun
  refine ⟨rfl, ?_⟩
  unfold tryCaseBody at lowered movedLowered
  obtain ⟨arg, indexed, lowered⟩ := (bind_eq_ok _ _ _).mp lowered
  rw [indexed, bind_ok, ← related_register_slot paired arg] at movedLowered
  obtain ⟨slot, resolved, lowered⟩ := (bind_eq_ok _ _ _).mp lowered
  rw [resolved, bind_ok] at movedLowered
  obtain ⟨_, cleared, lowered⟩ := (bind_eq_ok _ _ _).mp lowered
  obtain ⟨_, movedCleared, movedLowered⟩ := (bind_eq_ok _ _ _).mp movedLowered
  obtain ⟨⟨⟩, _, popped, finished⟩ := lift_continue_success lowered
  obtain ⟨⟨⟩, _, movedPopped, movedFinished⟩ := lift_continue_success movedLowered
  exact finish_try_case_relocated
    (apply_hstack_relocated (clear_handler_register_relocated paired cleared movedCleared) popped movedPopped)
    finished movedFinished

private def reRaiseBody (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (index : Usize) : LiftResult Unit := do
  let first ← Slice.index_usize args 0#usize
  continueLift (FnLift.read state input first index) fun stack next => do
    let second ← Slice.index_usize args 1#usize
    continueLift (FnLift.read next input second index) fun reason next =>
      continueLift (FnLift.exc_edge next input index) fun edge next => do
        let values := alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [stack, reason]))
        let emitted ← FnLift.prim0 next .ReRaise values edge
        let closed ← FnLift.terminate emitted .Unreachable
        ok (.Ok (), closed)

private def rawRaiseBody (state : FnLift) (input : LiftInput) (index : Usize) :
    LiftResult Unit := do
  let status ← FnLift.x_args state input 3#u32 index
  continueLift (ok (status, state)) fun args next =>
    continueLift (FnLift.exc_edge next input index) fun edge next => do
      let (dst, emitted) ← FnLift.prim1 next .RawRaise args .Term edge
      let (_, write) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (Option ssa.ValId)) emitted.regs 0#usize
      ok (.Ok (), { emitted with regs := write (some dst) })

def runtimeRaiseOpcode (raw : Bool) : U16 :=
  if raw then 161#u16 else 108#u16

private def runtimeRaiseBody (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (raw : Bool) (index : Usize) : LiftResult Unit :=
  if raw then rawRaiseBody state input index else reRaiseBody state input args index

private theorem runtime_raise_eq (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (raw : Bool) (index : Usize) :
    FnLift.lift_runtime state input args (runtimeRaiseOpcode raw) index =
      runtimeRaiseBody state input args raw index := by
  cases raw <;> simp only [runtimeRaiseOpcode, runtimeRaiseBody, Bool.false_eq_true, ite_false, ite_true] <;>
    unfold FnLift.lift_runtime <;> beamc_lift_reduce_head <;>
    simp only [rawRaiseBody, reRaiseBody, continueLift, bind_ok, lift]
  all_goals repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

private theorem runtime_raise_dispatch_body {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr} {raw : Bool}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = runtimeRaiseOpcode raw)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    runtimeRaiseBody state input ins.args.deref raw index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have shape : FnLift.lift_instr state input index block =
      continueLift (FnLift.lift_runtime state input ins.args.deref (runtimeRaiseOpcode raw) index)
        (fun _ next => ok (.Ok 0#usize, next)) := by
    rw [FnLift.lift_instr, indexed, bind_ok, opcode]
    cases raw <;> dsimp only [runtimeRaiseOpcode, Bool.false_eq_true, ite_true, ite_false] <;>
      beamc_lift_reduce_head <;> unfold continueLift
    all_goals repeat' first
      | rfl
      | (apply bind_cont_congr; intro value)
      | split
  rw [shape, runtime_raise_eq] at run
  obtain ⟨⟨⟩, _, raised, finished⟩ := lift_continue_success run
  obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  exact ⟨raised, (core.result.Result.Ok.inj width).symm⟩

/-- The runtime raise opcodes advance by one instruction. -/
theorem runtime_raise_dispatch_skip {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr} {raw : Bool}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = runtimeRaiseOpcode raw)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) : skip = 0#usize :=
  (runtime_raise_dispatch_body found opcode run).2

/-- The runtime raise opcodes produce the actual primitive, with the
resolved exception continuation and the specified terminator or X0 write. -/
theorem runtime_raise_dispatch_emission {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr} {raw : Bool}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = runtimeRaiseOpcode raw)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    if raw then
      ∃ args edge ready dst emitted,
        FnLift.x_args state input 3#u32 index = ok (.Ok args) ∧
        FnLift.exc_edge state input index = ok (.Ok edge, ready) ∧
        FnLift.prim1 ready .RawRaise args .Term edge = ok (dst, emitted) ∧
        after.regs.val[0]? = some (some dst) ∧
        after.regs.val = emitted.regs.val.set 0 (some dst) ∧ after = { emitted with regs := after.regs }
    else
      ∃ first second stack reason readStack readReason edge ready emitted,
        ins.args.val[0]? = some first ∧ ins.args.val[1]? = some second ∧
        FnLift.read state input first index = ok (.Ok stack, readStack) ∧
        FnLift.read readStack input second index = ok (.Ok reason, readReason) ∧
        FnLift.exc_edge readReason input index = ok (.Ok edge, ready) ∧
        FnLift.prim0 ready .ReRaise
          (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [stack, reason]))) edge =
          ok emitted ∧
        FnLift.terminate emitted .Unreachable = ok after := by
  obtain ⟨raised, _⟩ := runtime_raise_dispatch_body found opcode run
  cases raw
  · simp only [runtimeRaiseBody, Bool.false_eq_true, ite_false, reRaiseBody] at raised
    obtain ⟨first, firstAt, raised⟩ := (bind_eq_ok _ _ _).mp raised
    obtain ⟨stack, readStack, stackAt, raised⟩ := lift_continue_success raised
    obtain ⟨second, secondAt, raised⟩ := (bind_eq_ok _ _ _).mp raised
    obtain ⟨reason, readReason, reasonAt, raised⟩ := lift_continue_success raised
    obtain ⟨edge, ready, resolved, raised⟩ := lift_continue_success raised
    obtain ⟨emitted, primitive, raised⟩ := (bind_eq_ok _ _ _).mp raised
    obtain ⟨closed, terminated, raised⟩ := (bind_eq_ok _ _ _).mp raised
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective raised)
    obtain ⟨firstInside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ firstAt
    obtain ⟨secondInside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ secondAt
    refine ⟨_, _, stack, reason, readStack, readReason, edge, ready, emitted,
      ?_, ?_, stackAt, reasonAt, resolved, primitive, terminated⟩
    · simpa only [BeamcProofs.Ssa.deref_val, show (0#usize).val = 0 from rfl]
        using List.getElem?_eq_getElem firstInside
    · simpa only [BeamcProofs.Ssa.deref_val, show (1#usize).val = 1 from rfl]
        using List.getElem?_eq_getElem secondInside
  · simp only [runtimeRaiseBody, ite_true, rawRaiseBody] at raised
    obtain ⟨status, collected, raised⟩ := (bind_eq_ok _ _ _).mp raised
    obtain ⟨args, initial, read, raised⟩ := lift_continue_success raised
    obtain ⟨⟨rfl⟩, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
    obtain ⟨edge, ready, resolved, raised⟩ := lift_continue_success raised
    obtain ⟨⟨dst, emitted⟩, primitive, raised⟩ := (bind_eq_ok _ _ _).mp raised
    obtain ⟨⟨_, put⟩, writable, raised⟩ := (bind_eq_ok _ _ _).mp raised
    obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ writable
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective raised)
    exact ⟨args, edge, ready, dst, emitted, collected, resolved, primitive, by
      rw [alloc.vec.Vec.set_val_eq]
      exact List.getElem?_set_self (show 0 < emitted.regs.val.length from inside),
      by rw [alloc.vec.Vec.set_val_eq]; rfl, rfl⟩

private theorem re_raise_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {args : Slice beam.BeamArg} {index : Usize}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (run : reRaiseBody source input args index = ok (.Ok (), after))
    (movedRun : reRaiseBody shifted shiftedInput args index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  unfold reRaiseBody at run movedRun
  obtain ⟨first, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [indexed, bind_ok] at movedRun
  obtain ⟨_, _, read, run⟩ := lift_continue_success run
  obtain ⟨_, _, movedRead, movedRun⟩ := lift_continue_success movedRun
  obtain ⟨rfl, paired⟩ := read_relocated paired sameContext (prepared _) read movedRead
  obtain ⟨second, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [indexed, bind_ok] at movedRun
  obtain ⟨_, _, read, run⟩ := lift_continue_success run
  obtain ⟨_, _, movedRead, movedRun⟩ := lift_continue_success movedRun
  obtain ⟨rfl, paired⟩ := read_relocated paired sameContext (prepared _) read movedRead
  obtain ⟨_, _, resolved, run⟩ := lift_continue_success run
  obtain ⟨_, _, movedResolved, movedRun⟩ := lift_continue_success movedRun
  obtain ⟨rfl, paired⟩ := exception_edge_relocated paired sameCode resolved movedResolved
  obtain ⟨_, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, movedEmitted, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨_, closed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, movedClosed, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
  exact terminate_same_relocated (prim0_relocated paired emitted movedEmitted) closed movedClosed

private theorem raw_raise_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {index : Usize}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (run : rawRaiseBody source input index = ok (.Ok (), after))
    (movedRun : rawRaiseBody shifted shiftedInput index = ok (.Ok (), movedAfter)) :
    RelatedStates base delta after movedAfter := by
  unfold rawRaiseBody at run movedRun
  rw [← x_args_eq paired sameCode] at movedRun
  obtain ⟨status, collected, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [collected, bind_ok] at movedRun
  obtain ⟨args, ready, readings, run⟩ := lift_continue_success run
  obtain ⟨movedArgs, movedReady, movedReadings, movedRun⟩ := lift_continue_success movedRun
  obtain ⟨⟨rfl⟩, rfl⟩ := Prod.mk.inj (Result.ok_injective readings)
  obtain ⟨⟨rfl⟩, rfl⟩ := Prod.mk.inj (Result.ok_injective movedReadings)
  obtain ⟨_, _, resolved, run⟩ := lift_continue_success run
  obtain ⟨_, _, movedResolved, movedRun⟩ := lift_continue_success movedRun
  obtain ⟨rfl, paired⟩ := exception_edge_relocated paired sameCode resolved movedResolved
  obtain ⟨⟨_, emitted⟩, raised, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, movedEmitted⟩, movedRaised, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨rfl, paired⟩ := prim1_relocated paired raised movedRaised
  have sameRegs := congrArg FnLift.regs paired.fields
  change movedEmitted.regs = emitted.regs at sameRegs
  simp only [uncurry_apply_pair, sameRegs] at movedRun
  obtain ⟨⟨_, write⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [indexed, bind_ok] at movedRun
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
  exact with_registers_relocated paired _

/-- RAISE relocates both actual operand reads and its exit. RAW_RAISE
relocates the actual register reads, exception edge and X0 definition. -/
theorem runtime_raise_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {index block skip movedSkip : Usize} {ins : beam.BeamInstr} {raw : Bool}
    (paired : RelatedStates base delta source shifted) (sameCode : input.m = shiftedInput.m)
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = runtimeRaiseOpcode raw)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨raised, rfl⟩ := runtime_raise_dispatch_body found opcode run
  obtain ⟨movedRaised, rfl⟩ := runtime_raise_dispatch_body (sameCode ▸ found) opcode movedRun
  refine ⟨rfl, ?_⟩
  cases raw
  · exact re_raise_relocated paired sameCode sameContext prepared raised movedRaised
  · exact raw_raise_relocated paired sameCode raised movedRaised

/-- Opcode families whose relocation follows from a shared module context
and the prepared literal-root bounds. Native record references also use
`DataPoolRelocation` to preserve lookup of the root and its children.
Unboxed floating-point reads and bitstring flag lists use its prepared pool prefix.
The registry covers every named branch of the extracted dispatcher. -/
def RelocatedOpcode (opcode : U16) : Prop :=
  NamedCallOpcode opcode ∨ NamedBifOpcode opcode ∨
    (opcode = 64#u16 ∨ opcode = 69#u16 ∨ opcode = 164#u16 ∨ opcode = 66#u16 ∨
      opcode = 65#u16 ∨ ∃ head : Bool, opcode = (if head then 162#u16 else 163#u16)) ∨
    (∃ kind : ssa.CmpOp, opcode.val = LiftCompare.comparisonOpcode kind) ∨
    (∃ kind : Option ssa.TypeTest, opcode = unaryGuardOpcode kind) ∨
    (∃ kind : ExtendedGuard, opcode = extendedGuardOpcode kind) ∨
    LiftFrame.HandlerStackOpcode opcode ∨ (opcode = 12#u16 ∨ opcode = 18#u16) ∨
    (opcode = 1#u16 ∨ opcode = 94#u16 ∨ opcode = 95#u16 ∨ opcode = 149#u16) ∨
    (opcode = 19#u16 ∨ opcode = 61#u16 ∨ opcode = 59#u16 ∨ opcode = 60#u16) ∨
    (∃ kind : RaiseKind, opcode = raiseOpcode kind) ∨ opcode = 106#u16 ∨
    (∃ raw : Bool, opcode = runtimeRaiseOpcode raw) ∨
    (∃ kind : DataOpcode, opcode = dataOpcode kind) ∨
    (∃ kind : IndirectOpcode, opcode = indirectOpcode kind) ∨
    (∃ kind : FrameOpcode, opcode = frameOpcode kind) ∨
    (∃ kind : MessageOpcode, opcode = messageOpcode kind) ∨
    (∃ kind : FloatOpcode, opcode = floatOpcode kind) ∨
    (∃ kind : BitstringOpcode, opcode = bitstringOpcode kind) ∨
    (∃ create : Bool, opcode = bitLoopOpcode create) ∨
    (∃ kind : MiscOpcode, opcode = miscOpcode kind)

/-- Only successful paired dispatches outside the proved cases require
an additional relocation argument. -/
def RemainingDispatchRelocated (input shiftedInput : LiftInput) (base delta : U32) : Prop :=
  ∀ index block ins before moved output movedOutput skip movedSkip,
    input.m.code.val[index.val]? = some ins →
    ¬ RelocatedOpcode ins.opcode →
    RelatedStates base delta before moved →
    FnLift.lift_instr before input index block = ok (.Ok skip, output) →
    FnLift.lift_instr moved shiftedInput index block = ok (.Ok movedSkip, movedOutput) →
    skip = movedSkip ∧ RelatedStates base delta output movedOutput

/-- Discharge the covered cases at the instruction selected by production. -/
theorem dispatch_relocated_of_remaining {input shiftedInput : LiftInput} {base delta : U32}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (extra : input.extra = shiftedInput.extra) (atoms : input.atoms = shiftedInput.atoms)
    (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (remaining : RemainingDispatchRelocated input shiftedInput base delta) :
    DispatchRelocated input shiftedInput base delta := by
  intro index block before moved output movedOutput skip movedSkip related run movedRun
  have indexed := run
  unfold FnLift.lift_instr at indexed
  obtain ⟨ins, read, _⟩ := (bind_eq_ok _ _ _).mp indexed
  obtain ⟨inside, item⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  have found : input.m.code.val[index.val]? = some ins :=
    (List.getElem?_eq_getElem inside).trans (congrArg some item.symm)
  have close (result : movedSkip = skip ∧ RelatedStates base delta output movedOutput) :
      skip = movedSkip ∧ RelatedStates base delta output movedOutput :=
    ⟨result.1.symm, result.2⟩
  by_cases covered : RelocatedOpcode ins.opcode
  · rcases covered with (call | zeroArg) | arguments |
      (move | cons | tuple | projection | list | ⟨head, consProjection⟩) |
      ⟨kind, comparison⟩ | ⟨kind, typeTest⟩ | ⟨kind, extended⟩ | handler | frame | metadata | (ret | jump | select) | ⟨kind, raised⟩ | tryCase | ⟨raw, runtimeRaise⟩ | ⟨kind, data⟩ |
      ⟨kind, indirect⟩ | ⟨kind, frameExtra⟩ | ⟨kind, message⟩ | ⟨kind, floating⟩ | ⟨kind, bitstring⟩ | ⟨create, bitLoop⟩ | ⟨kind, misc⟩
    · exact close (named_call_dispatch_relocated related sameCode sameContext found call run movedRun)
    · exact close (bif0_dispatch_relocated related sameCode sameContext found zeroArg run movedRun)
    · exact close (argument_bif_dispatch_relocated related sameCode sameContext extra atoms
        prepared found arguments run movedRun)
    · exact close (move_dispatch_relocated related sameCode sameContext (prepared before) found move run movedRun)
    · exact close (cons_dispatch_relocated related sameCode sameContext (prepared before) found cons run movedRun)
    · exact close (tuple_dispatch_relocated related sameCode sameContext (prepared before) found tuple run movedRun)
    · exact close (tuple_projection_relocated related sameCode sameContext (prepared before) found projection run movedRun)
    · exact close (get_list_relocated related sameCode sameContext (prepared before) found list run movedRun)
    · exact close (cons_projection_relocated related sameCode sameContext (prepared before) found consProjection run movedRun)
    · exact close (comparison_dispatch_relocated related sameCode sameContext (prepared before) found comparison run movedRun)
    · exact close (unary_guard_dispatch_relocated related sameCode sameContext (prepared before) found typeTest run movedRun)
    · exact close (extended_guard_dispatch_relocated related sameCode sameContext prepared found extended run movedRun)
    · exact close (handler_stack_relocated related sameCode found handler run movedRun)
    · exact close (stack_dispatch_relocated related sameCode found frame run movedRun)
    · exact close (inert_metadata_relocated related sameCode found metadata run movedRun)
    · exact close (return_dispatch_relocated related sameCode found ret run movedRun)
    · exact close (jump_dispatch_relocated related sameCode found jump run movedRun)
    · exact close (select_dispatch_relocated related sameCode sameContext prepared found select run movedRun)
    · exact close (raise_dispatch_relocated related sameCode sameContext extra
        (prepared before) found raised run movedRun)
    · exact close (try_case_dispatch_relocated related sameCode found tryCase run movedRun)
    · exact close (runtime_raise_dispatch_relocated related sameCode sameContext prepared found runtimeRaise run movedRun)
    · exact close (data_dispatch_relocated related sameCode sameContext pool prepared found data run movedRun)
    · exact close (indirect_dispatch_relocated related sameCode sameContext prepared found indirect run movedRun)
    · exact close (frame_dispatch_relocated related sameCode sameContext prepared found frameExtra run movedRun)
    · exact close (message_dispatch_relocated related sameCode sameContext extra prepared found message run movedRun)
    · exact close (float_dispatch_relocated related sameCode sameContext pool prepared found floating run movedRun)
    · exact close (bitstring_dispatch_relocated related sameCode sameContext atoms pool prepared
        found bitstring run movedRun)
    · exact close (bit_loop_dispatch_relocated related sameCode sameContext atoms pool prepared
        found bitLoop run movedRun)
    · exact close (misc_dispatch_relocated related sameCode sameContext prepared found misc run movedRun)
  · exact remaining index block ins before moved output movedOutput skip movedSkip found covered related run movedRun

end BeamcProofs.Sim.BeamToSsa.LiftLiteral
