import BeamcProofs.Sim.BeamToSsa.LiftEffectTable
import BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin
import BeamcProofs.Sim.BeamToSsa.LiftMixed

/-! # Handler entry (`catch` 62, `try` 104)

The effect `effect_of` lists for a handler entry pushes the row (Y slot, handler label, kind) and neither pops nor
trims, and the cursor after the instruction has that row on top of its handler stack. The source pushes the handler
of the same slot, label and kind, so the two frames stay related (`FramePlacement.enter_handler`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftHandlerPush

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine
open LiftMixed
open scoped LiftSelectEdges

/-- The effect of a handler entry: one push, no pop, no trim. -/
theorem push_effect_fields {state : FnLift} {input : LiftInput} {index : Usize} {ins : beam.BeamInstr}
    {isCatch : Bool} (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = if isCatch then 62#u16 else 104#u16)
    {effect : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of state input index = ok (.Ok effect)) :
    ∃ operand target y label, ins.args.val[0]? = some operand ∧ ins.args.val[1]? = some target ∧
      FnLift.y_num state operand = ok y ∧ ssa.lift.label_of target = ok label ∧
      effect.push = some (y, label, isCatch) ∧ effect.pop = none ∧ effect.trim = 0#u32 := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨empty, created, run⟩ := (bind_eq_ok _ _ _).mp run
  have emptyFields : LiftEffectFields.fieldsOf empty = LiftEffectFields.defaultFields := by
    obtain rfl := (Result.ok_injective (show ok _ = ok empty from created)).symm
    rfl
  cases isCatch
  all_goals
    first
      | (replace opcode : ins.opcode = 104#u16 := opcode)
      | (replace opcode : ins.opcode = 62#u16 := opcode)
    rw [opcode] at run
    reduce_at run
    obtain ⟨operand, operandAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨y, slotRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨defined, definedRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨target, targetAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨label, labelRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    have fields := (LiftEffectFields.Worker.def_arg state empty operand defined definedRun).trans emptyFields
    obtain ⟨inside0, value0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ operandAt
    obtain ⟨inside1, value1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ targetAt
    refine ⟨operand, target, y, label, ?_, ?_, slotRun, labelRun, ?_, ?_, ?_⟩
    · have h : ins.args.val[(0#usize).val]? = some operand := by rw [List.getElem?_eq_getElem inside0, value0]
      exact h
    · have h : ins.args.val[(1#usize).val]? = some target := by rw [List.getElem?_eq_getElem inside1, value1]
      exact h
    · first
        | rfl
        | (simp only [beam.opcodes.OP_CATCH]; rfl)
        | simp [beam.opcodes.OP_CATCH]
    · exact congrArg (fun f => f.2.1) fields
    · exact congrArg (fun f => f.2.2) fields

/-- **The handler push read at a live cursor** is `effect_of`'s, kept by every later pass
(`LinkedLift.computed_handler_end_effect` for the entries). -/
theorem LinkedLift.computed_push_effect {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index : Usize} {state : FnLift} {ins : beam.BeamInstr} {isCatch : Bool}
    {effect : BeamcCore.Lift.ssa.lift.Eff} (emission : lifted.emitsIn block index state)
    (atIndex : lifted.input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = if isCatch then 62#u16 else 104#u16)
    (read : FnLift.eff state index = ok effect) :
    ∃ operand target y label, ins.args.val[0]? = some operand ∧ ins.args.val[1]? = some target ∧
      FnLift.y_num state operand = ok y ∧ ssa.lift.label_of target = ok label ∧
      effect.push = some (y, label, isCatch) ∧ effect.pop = none ∧ effect.trim = 0#u32 := by
  obtain ⟨_, _, split, layout, effects, pruned, _, _, splitRun, layoutRun, computed, prune, handlers, liveness⟩ :=
    lifted.prepared
  have splitEmpty : split.effs.val = [] := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutEmpty : layout.effs.val = [] := by
    unfold FnLift.compute_layout at layoutRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp layoutRun
    obtain ⟨⟨_, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact splitEmpty
  have preserved := (lifted.emitsIn_handler_effects emission).trans
    (lifted.startEffects.trans ((LiftLiteral.liveness_handler_effects liveness).trans
      ((LiftLiteral.handler_analysis_effects handlers).trans (LiftLiteral.guard_pruning_handler_effects prune))))
  obtain ⟨prior, readPrior, push, pop, trim⟩ := LiftLiteral.handler_effect_read_before preserved read
  obtain ⟨operand, target, y, label, operandAt, targetAt, slotRun, labelRun, fields⟩ :=
    push_effect_fields atIndex opcode (LiftEffectTable.computed_row layoutEmpty computed readPrior)
  refine ⟨operand, target, y, label, operandAt, targetAt, ?_, labelRun, ?_⟩
  · cases operand <;> exact slotRun
  · rwa [← push, ← pop, ← trim]

/-- A push with no pop and no trim puts its row on top. -/
theorem handler_push_reverse {before after : alloc.vec.Vec (U32 × U32 × Bool)}
    {effect : BeamcCore.Lift.ssa.lift.Eff} {row : U32 × U32 × Bool}
    (push : effect.push = some row) (noPop : effect.pop = none) (noTrim : effect.trim = 0#u32)
    (run : FnLift.apply_stack before effect = ok (true, after)) :
    after.val.reverse = row :: before.val.reverse := by
  simp only [FnLift.apply_stack, push, noPop] at run
  obtain ⟨pushed, appended, run⟩ := (bind_eq_ok _ _ _).mp run
  have untrimmed : ¬ effect.trim > 0#u32 := by rw [noTrim]; exact lt_irrefl _
  rw [ite_eq_right untrimmed] at run
  obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
  rw [BeamcProofs.Ssa.push_ok _ _ _ appended, List.reverse_append]
  rfl

/-- **The cursor after a handler entry** places the source that pushed the handler and the target that stood still. -/
theorem FramePlacement.enter_handler {core : ssa.SsaProgram} [ProgOf core] {source target : Frame}
    (site : FramePlacement core source target) {ins : beam.BeamInstr} {stop skip : Usize} {after : FnLift}
    {isCatch : Bool} {slot pc : Nat}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = if isCatch then 62#u16 else 104#u16)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (source.point.pc + 1))
    (uncaught : source.caught = none)
    (slotIs : ∀ operand y, ins.args.val[0]? = some operand → FnLift.y_num site.state operand = ok y →
      slot = 1024 + y.val)
    (targetIs : ∀ operand label, ins.args.val[1]? = some operand → ssa.lift.label_of operand = ok label →
      site.context.pc label.val = some pc) :
    FrameSite core { source with
      point := { source.point with pc := source.point.pc + 1 }
      handlers := ⟨slot, pc, if isCatch then .catchHandler else .tryHandler⟩ :: source.handlers } target := by
  have family : LiftFrame.HandlerStackOpcode ins.opcode := by
    cases isCatch
    · exact .inl (.inr opcode)
    · exact .inl (.inl opcode)
  refine site.after_handler_stack bytecode family dispatch stopAt within offset rfl rfl rfl rfl ?_
  intro effect analyzed stack
  obtain ⟨operand, label, y, l, operandAt, labelAt, slotRun, labelRun, push, noPop, noTrim⟩ :=
    LinkedLift.computed_push_effect site.lifted site.emission bytecode opcode analyzed
  have paired := site.handlers.1
  refine ⟨?_, site.handlers.2⟩
  rw [handler_push_reverse push noPop noTrim stack]
  simp only [uncaught, Option.map_none, Option.toList_none, List.nil_append] at paired ⊢
  exact .cons ⟨slotIs _ _ operandAt slotRun, targetIs _ _ labelAt labelRun, rfl⟩ paired

end BeamcProofs.Sim.BeamToSsa.LiftHandlerPush
