import BeamcProofs.Sim.BeamToSsa.LiftPushEdges
import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Sim.BeamToSsa.LiftTryOperandSites

/-! `try` 104 and `catch` 62 at a placed cursor (G4, `try` family): the production dispatch clears
the operand's name and pushes the analysed handler row, which is the row of the handler the source
pushes. The successor of the push is a placement (`production_handler_push_site`), which is what
`LocalStepSite.handlerPush` takes. -/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result ControlFlow Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Ssa (bind_eq_ok)
open scoped LiftSelectEdges
open private FramePlacement.advance_source from BeamcProofs.Sim.BeamToSsa.LiftMixed

variable {World : Type}

namespace LiftTryPush

/-- `def_arg` only records a definition. -/
theorem def_arg_fields {self : FnLift} {e e' : BeamcCore.Lift.ssa.lift.Eff} {a : beam.BeamArg}
    (run : FnLift.def_arg self e a = ok e') :
    e'.push = e.push ∧ e'.pop = e.pop ∧ e'.trim = e.trim := by
  unfold FnLift.def_arg at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain rfl := (Result.ok_injective run).symm
    exact ⟨rfl, rfl, rfl⟩
  | some r =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    exact ⟨rfl, rfl, rfl⟩

/-- The fresh effect of a `try` or `catch`: it pushes the row `(Y slot, label, is catch)` and
neither pops nor trims. -/
theorem handler_push_effect_fields {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (isPush : ins.opcode = 62#u16 ∨ ins.opcode = 104#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0)) :
    ∃ (a0 a1 : beam.BeamArg) (y label : U32) (isCatch : Bool),
      ins.args.val[0]? = some a0 ∧ (∀ self : FnLift, FnLift.y_num self a0 = ok y) ∧
      ins.args.val[1]? = some a1 ∧ BeamcCore.Lift.ssa.lift.label_of a1 = ok label ∧
      e0.push = some (y, label, isCatch) ∧ (isCatch = true ↔ ins.opcode = 62#u16) ∧
      e0.pop = none ∧ e0.trim = 0#u32 := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, eNew, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl : e = _ := (Result.ok_injective eNew).symm
  rcases isPush with opcode | opcode
  all_goals
    rw [opcode] at run
    reduce_at run
    obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨y, yRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, defRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨a1, a1At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨label, labelRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    obtain ⟨_, pop, trim⟩ := def_arg_fields defRun
    obtain ⟨inside0, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
    obtain ⟨inside1, a1Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a1At
    refine ⟨a0, a1, y, label, _, ?_, ?_, ?_, labelRun, rfl, ?_, pop, trim⟩
    · have h : ins.args.val[(0#usize).val]? = some a0 := by
        rw [List.getElem?_eq_getElem inside0, a0Val]
      exact h
    · intro self
      cases a0 <;> exact yRun
    · have h : ins.args.val[(1#usize).val]? = some a1 := by
        rw [List.getElem?_eq_getElem inside1, a1Val]
      exact h
    · rw [opcode]
      simp [beam.opcodes.OP_CATCH]

theorem computed_effect_fields {state after : FnLift} {input : LiftInput} {index : Usize}
    {effect : BeamcCore.Lift.ssa.lift.Eff} (P : BeamcCore.Lift.ssa.lift.Eff → Prop)
    (empty : state.effs.val = [])
    (fields : ∀ (self : FnLift) (e : BeamcCore.Lift.ssa.lift.Eff),
      FnLift.effect_of self input index = ok (.Ok e) → P e)
    (computed : FnLift.compute_effects state input = ok (.Ok (), after))
    (read : FnLift.eff after index = ok effect) : P effect := by
  unfold FnLift.compute_effects at computed
  obtain ⟨⟨status, rows⟩, calculate, computed⟩ := (bind_eq_ok _ _ _).mp computed
  obtain ⟨statusEq, afterEq⟩ := Prod.mk.inj (Result.ok_injective computed)
  subst status after
  unfold FnLift.eff at read
  obtain ⟨relative, subtract, read⟩ := (bind_eq_ok _ _ _).mp read
  have diff := UScalar.sub_equiv index state.fi.start
  rw [subtract] at diff
  have indexAt : index.val = relative.val + state.fi.start.val := diff.2.1
  obtain ⟨inside, found⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  have rowAt : rows.val[relative.val]? = some effect := by
    rw [List.getElem?_eq_getElem inside, found]
  let Shape (table : alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) :=
    ∀ e, table.val[relative.val]? = some e → P e
  let Cursor := alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff × Usize
  let Inv (cursor : Cursor) := cursor.2.val = cursor.1.val.length + state.fi.start.val ∧ Shape cursor.1
  let Post (out : core.result.Result Unit CompileError × alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) :=
    out.1 = .Ok () → Shape out.2
  unfold FnLift.compute_effects_loop at calculate
  refine (BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ _ _ ?_ calculate) rfl effect rowAt
  · rintro ⟨past, i⟩ next ⟨location, previous⟩ step
    change i.val = past.val.length + state.fi.start.val at location
    simp only [FnLift.compute_effects_loop.body] at step
    split at step
    · obtain ⟨status, analyzed, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok row =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨appended, push, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨advanced, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have appendedRows := BeamcProofs.Ssa.push_ok _ _ _ push
        have nextIndex := BeamcProofs.Ssa.add1_ok _ _ advance
        refine ⟨?_, ?_⟩
        · change advanced.val = appended.val.length + state.fi.start.val
          rw [appendedRows, List.length_append, nextIndex]
          simp only [List.length_singleton]
          omega
        · intro e found
          change appended.val[relative.val]? = some e at found
          rw [appendedRows] at found
          by_cases old : relative.val < past.val.length
          · rw [List.getElem?_append_left old] at found
            exact previous e found
          · rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at found
            have equal : relative.val = past.val.length := by
              have bound := List.getElem?_eq_some_iff.mp found
              have : relative.val - past.val.length < 1 := bound.1
              omega
            rw [equal, Nat.sub_self] at found
            obtain rfl := (Option.some.inj found).symm
            have currentEq : i = index := UScalar.eq_of_val_eq (by omega)
            subst i
            exact fields _ _ analyzed
    · cases Result.ok_injective step
  · rintro ⟨past, i⟩ out ⟨_, previous⟩ step success
    simp only [FnLift.compute_effects_loop.body] at step
    split at step
    · obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst out
        cases success
      | Ok row =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact previous
  · refine ⟨by simp [empty], ?_⟩
    intro e found
    change state.effs.val[relative.val]? = some e at found
    simp [empty] at found

/-- The analysed effect at a live `try`/`catch` cursor is the fresh push effect. -/
theorem computed_handler_push_effect {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index : Usize} {state : FnLift}
    {ins : beam.BeamInstr} {effect : BeamcCore.Lift.ssa.lift.Eff}
    (emission : lifted.emitsIn block index state)
    (atIndex : lifted.input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 62#u16 ∨ ins.opcode = 104#u16)
    (read : FnLift.eff state index = ok effect) :
    ∃ (a0 a1 : beam.BeamArg) (y label : U32) (isCatch : Bool),
      ins.args.val[0]? = some a0 ∧ (∀ self : FnLift, FnLift.y_num self a0 = ok y) ∧
      ins.args.val[1]? = some a1 ∧ BeamcCore.Lift.ssa.lift.label_of a1 = ok label ∧
      effect.push = some (y, label, isCatch) ∧ (isCatch = true ↔ ins.opcode = 62#u16) ∧
      effect.pop = none ∧ effect.trim = 0#u32 := by
  obtain ⟨_, _, split, layout, effects, pruned, _, _, splitRun, layoutRun, computed, prune, handlers, liveness⟩ :=
    lifted.prepared
  have splitEmpty : split.effs.val = [] := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutEmpty : layout.effs.val = [] := by
    unfold FnLift.compute_layout at layoutRun
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp layoutRun
    obtain ⟨⟨_, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact splitEmpty
  have preserved := (lifted.emitsIn_handler_effects emission).trans
    (lifted.startEffects.trans ((LiftLiteral.liveness_handler_effects liveness).trans
      ((LiftLiteral.handler_analysis_effects handlers).trans (LiftLiteral.guard_pruning_handler_effects prune))))
  obtain ⟨prior, readPrior, push, pop, trim⟩ := LiftLiteral.handler_effect_read_before preserved read
  obtain ⟨a0, a1, y, label, isCatch, at0, yOf, at1, labelOf, pushed, catchIff, noPop, noTrim⟩ :=
    computed_effect_fields (fun e => ∃ (a0 a1 : beam.BeamArg) (y label : U32) (isCatch : Bool),
        ins.args.val[0]? = some a0 ∧ (∀ self : FnLift, FnLift.y_num self a0 = ok y) ∧
        ins.args.val[1]? = some a1 ∧ BeamcCore.Lift.ssa.lift.label_of a1 = ok label ∧
        e.push = some (y, label, isCatch) ∧ (isCatch = true ↔ ins.opcode = 62#u16) ∧
        e.pop = none ∧ e.trim = 0#u32)
      layoutEmpty (fun _ _ run => handler_push_effect_fields atIndex opcode run) computed readPrior
  refine ⟨a0, a1, y, label, isCatch, at0, yOf, at1, labelOf, ?_, catchIff, ?_, ?_⟩
  · rw [← push]; exact pushed
  · rw [← pop]; exact noPop
  · rw [← trim]; exact noTrim

/-- A push with no pop or trim appends its row to the static stack. -/
theorem apply_stack_push {before after : alloc.vec.Vec (U32 × U32 × Bool)}
    {effect : BeamcCore.Lift.ssa.lift.Eff} {row : U32 × U32 × Bool}
    (pushed : effect.push = some row) (noPop : effect.pop = none) (noTrim : effect.trim = 0#u32)
    (run : FnLift.apply_stack before effect = ok (true, after)) :
    after.val = before.val ++ [row] := by
  have untrimmed : ¬ effect.trim > 0#u32 := by rw [noTrim]; exact lt_irrefl _
  rw [FnLift.apply_stack] at run
  simp only [pushed, noPop] at run
  obtain ⟨st1, push1, rest⟩ := (bind_eq_ok _ _ _).mp run
  rw [if_neg untrimmed] at rest
  obtain rfl := (Prod.mk.inj (Result.ok_injective rest)).2
  exact BeamcProofs.Ssa.push_ok _ _ _ push1

/-- The source push and the static push of the same row keep the handlers paired. -/
theorem handlers_push {ctx : Frontend.Context} {before after : FnLift}
    {source target : Frame} {handler : Handler} {effect : BeamcCore.Lift.ssa.lift.Eff}
    {row : U32 × U32 × Bool}
    (agreement : FrameHandlersAgree ctx before source target)
    (uncaught : source.caught = none)
    (pushed : effect.push = some row) (noPop : effect.pop = none) (noTrim : effect.trim = 0#u32)
    (applied : FnLift.apply_stack before.hstack effect = ok (true, after.hstack))
    (matched : HandlerRow ctx handler row) :
    FrameHandlersAgree ctx after { source with handlers := handler :: source.handlers } target := by
  have stack := apply_stack_push pushed noPop noTrim applied
  refine ⟨?_, agreement.2.1, agreement.2.2⟩
  have paired := agreement.1
  simp only [uncaught, Option.map_none, Option.toList_none, List.nil_append] at paired ⊢
  rw [stack, List.reverse_append, List.reverse_singleton, List.singleton_append]
  exact List.Forall₂.cons matched paired

/-- The source slot of a Y operand is `1024 +` its production Y number. -/
theorem y_slot {a : beam.BeamArg} {slot : Nat} {y : U32} {self : FnLift} (isY : LiftTryOperand.IsY a)
    (slotOf : Frontend.register a = some slot) (run : FnLift.y_num self a = ok y) :
    slot = 1024 + y.val := by
  cases a with
  | YReg r =>
    simp only [Frontend.register] at slotOf
    split at slotOf
    · obtain rfl := (Option.some.inj slotOf).symm
      obtain rfl := Result.ok_injective run
      rfl
    · cases slotOf
  | TypedReg r isY' t =>
    cases isY'
    · exact isY.elim
    · simp only [Frontend.register, if_true] at slotOf
      split at slotOf
      · obtain rfl := (Option.some.inj slotOf).symm
        obtain rfl := Result.ok_injective run
        rfl
      · cases slotOf
  | _ => exact isY.elim

theorem FramePlacement.after_handler_push {core : ssa.SsaProgram}
    {source target nextSource nextTarget : Frame} (site : FramePlacement core source target)
    {ins : beam.BeamInstr} {stop skip : Usize} {after : FnLift}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 62#u16 ∨ ins.opcode = 104#u16)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (source.point.pc + 1))
    (sourcePoint : nextSource.point = { source.point with pc := source.point.pc + 1 })
    (targetPoint : nextTarget.point = target.point)
    (sourceRegs : nextSource.regs = source.regs) (targetRegs : nextTarget.regs = target.regs)
    (handlers : ∀ effect, FnLift.eff site.state site.bytecode = ok effect →
      FnLift.apply_stack site.state.hstack effect = ok (true, after.hstack) →
      FrameHandlersAgree site.context after nextSource nextTarget) :
    FrameSite core nextSource nextTarget := by
  obtain ⟨skipEq, _, slot, _, _, bounded, applied⟩ :=
    LiftFrame.handler_stack_dispatch_fields bytecode (Or.inl opcode) dispatch
  subst skip
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have nextIndex : next.val = site.bytecode.val + 1 := by simpa using width
  let cleared := match slot with
    | none => site.state
    | some r => { site.state with regs := site.state.regs.set (UScalar.cast .Usize r) none }
  change FnLift.apply_hstack cleared site.lifted.input site.bytecode = ok (.Ok (), after) at applied
  obtain ⟨shape, effect, analyzed, stack⟩ := LiftFrame.apply_hstack_fields applied
  have stackSame : cleared.hstack = site.state.hstack := by cases slot <;> rfl
  have effectSame : FnLift.eff cleared site.bytecode = FnLift.eff site.state site.bytecode := by
    cases slot <;> rfl
  have sameLayout : after.lay = site.state.lay := by
    rw [shape]
    cases slot <;> rfl
  have sizedAndSurviving :
      after.regs.val.length = site.state.regs.val.length ∧
      ∀ (i : Nat) (id : ssa.ValId), after.regs.val[i]? = some (some id) →
        site.state.regs.val[i]? = some (some id) := by
    rw [shape]
    cases slot with
    | none => exact ⟨rfl, fun _ _ h => h⟩
    | some slot =>
      have registerShape : cleared.regs.val = site.state.regs.val.set slot.val none := by
        simp [cleared, alloc.vec.Vec.set_val_eq]
      change cleared.regs.val.length = _ ∧ ∀ i id, cleared.regs.val[i]? = _ → _
      rw [registerShape, List.length_set]
      refine ⟨rfl, fun i id bound => ?_⟩
      by_cases equal : slot.val = i
      · subst i
        rw [List.getElem?_set_self (bounded slot rfl)] at bound
        cases bound
      · rwa [List.getElem?_set_ne equal] at bound
  refine FramePlacement.advance_source site sourcePoint targetPoint (by rwa [nextIndex]) emission ?_ ?_ ?_ ?_ ?_
  · rw [shape]
    cases slot <;> exact site.active
  · rw [shape]
    cases slot <;> exact site.prefixAt
  · unfold LiftFrame.RegistersSized
    rw [sameLayout, sizedAndSurviving.1]
    exact site.registerWidth
  · rw [sourceRegs, targetRegs]
    constructor
    · intro i inX id bound
      rw [sameLayout] at inX
      exact site.registers.1 i inX id (sizedAndSurviving.2 _ _ bound)
    · intro i inY id bound
      rw [sameLayout] at inY bound
      exact site.registers.2 i inY id (sizedAndSurviving.2 _ _ bound)
  · exact handlers effect (effectSame ▸ analyzed) (stackSame ▸ stack)

/-- **The successor of a `try`/`catch` at a placed cursor is a placement.** The source pushes
`⟨slot, target, kind⟩`; the production dispatch clears the operand and pushes the analysed row of
the same handler. -/
theorem production_handler_push_site {core : ssa.SsaProgram} {source target : Frame}
    (site : FramePlacement core source target)
    {ins : beam.BeamInstr} {stop skip : Usize} {after : FnLift} {a0 a1 : beam.BeamArg}
    {slot handlerTarget : Nat} {isCatch : Bool}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = if isCatch then 62#u16 else 104#u16)
    (args : ins.args.val = [a0, a1])
    (isY : LiftTryOperand.IsY a0)
    (slotOf : Frontend.register a0 = some slot)
    (targetOf : site.context.jumpTarget a1 = some handlerTarget)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (source.point.pc + 1))
    (uncaught : source.caught = none) :
    FrameSite core
      { source with
        point := { source.point with pc := source.point.pc + 1 }
        handlers := ⟨slot, handlerTarget, if isCatch then .catchHandler else .tryHandler⟩ :: source.handlers }
      target := by
  have isPush : ins.opcode = 62#u16 ∨ ins.opcode = 104#u16 := by
    cases isCatch
    · exact .inr opcode
    · exact .inl opcode
  refine FramePlacement.after_handler_push site bytecode isPush dispatch stopAt within offset rfl rfl rfl rfl ?_
  intro effect analyzed stack
  obtain ⟨b0, b1, y, label, rowCatch, at0, yOf, at1, labelOf, pushed, catchIff, noPop, noTrim⟩ :=
    computed_handler_push_effect site.lifted site.emission bytecode isPush analyzed
  rw [args] at at0 at1
  obtain rfl : a0 = b0 := Option.some.inj at0
  obtain rfl : a1 = b1 := Option.some.inj at1
  have sameRow : HandlerRow site.context ⟨slot, handlerTarget, if isCatch then .catchHandler else .tryHandler⟩
      (y, label, rowCatch) := by
    refine ⟨y_slot isY slotOf (yOf site.state), ?_, ?_⟩
    · cases a1 with
      | Label v =>
        simp only [Frontend.Context.jumpTarget] at targetOf
        split at targetOf
        · cases targetOf
        · have same : label = v := Result.ok_injective labelOf.symm
          subst same
          exact targetOf
      | _ => cases targetOf
    · have : rowCatch = isCatch := by
        cases isCatch <;> cases rowCatch
        · rfl
        · exfalso
          have h := catchIff.mp rfl
          simp only [Bool.false_eq_true, ↓reduceIte] at opcode
          rw [opcode] at h
          exact absurd (congrArg UScalar.val h) (by first | decide | simp)
        · exfalso
          simp only [↓reduceIte] at opcode
          have h := catchIff.mpr opcode
          cases h
        · rfl
      subst this
      rfl
  exact handlers_push site.handlers uncaught pushed noPop noTrim stack sameRow

end LiftTryPush

end BeamcProofs.Sim.BeamToSsa.LiftMixed
