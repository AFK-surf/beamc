import BeamcProofs.Sim.BeamToSsa.LiftCatchAritySource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity

open Spec FullMachine BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

private theorem target_some : (LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external).isSome = true := by
  with_unfolding_all rfl

def target : LiftSsaExt.Program := (LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external).get target_some

theorem target_projected : LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target :=
  (Option.some_get target_some).symm

theorem target_entry : target.tables.exports 31 32 1 = .function 0 := by
  with_unfolding_all rfl

def targetSelect : LiftSsaExt.Block :=
  .select .TupleArity (.param 3) [(.int 2, ⟨3, []⟩), (.int 3, ⟨5, []⟩)] ⟨7, [(3, .param 3)]⟩

def exceptionTarget : LiftSsaExt.ExceptionTarget := ⟨12, .catchHandler⟩

private def jumpRow (pc slot : Nat) (arg : FullSsa.Operand) : LiftSsaExt.Block :=
  let edge : FullSsa.Edge := ⟨pc, [(slot, arg)]⟩
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

private def constantRow (slot : Nat) (value : FullVal) : LiftSsaExt.Block :=
  .reference (.prim ⟨.move, [.constant value], [slot], none⟩)

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), jumpRow 2 2 (.param 1), targetSelect,
    constantRow 6 (.int 22), jumpRow 11 4 (.param 7), constantRow 7 (.int 33), jumpRow 11 4 (.param 8),
    constantRow 8 (.atom 7), .reference (.prim ⟨.makeTuple, [.param 9, .param 4], [9], none⟩),
    .caughtPrimitive (.raise .error) [.param 10] [] exceptionTarget,
    .reference (.control (.ret (.param 0))), .reference (.control (.retMany [.param 5])),
    .landing .catchHandler [10], jumpRow 11 4 (.param 11)]

private def codeAt31 : LiftSsaExt.Program → Array LiftSsaExt.Block
  | .reference p => (p.blocks 31).map .reference
  | .extended _ code => code 31

/-- Check the emitted module's rows once, then reuse the projection in
execution proofs for every initial value and every checkpoint. -/
private theorem projected_rows : codeAt31 target = targetRows := by
  with_unfolding_all rfl

private theorem target_fetch (pc : Nat) : target.fetch ⟨31, pc⟩ = targetRows[pc]? := by
  rw [← projected_rows]
  generalize target = p
  cases p <;> simp [LiftSsaExt.Program.fetch, codeAt31]

theorem target_sites : target.fetch ⟨31, 2⟩ = some targetSelect ∧
    target.fetch ⟨31, 9⟩ = some (.caughtPrimitive (.raise .error) [.param 10] [] exceptionTarget) ∧
    target.fetch ⟨31, 12⟩ = some (.landing .catchHandler [10]) ∧
    target.fetch ⟨31, 11⟩ = some (.reference (.control (.retMany [.param 5]))) :=
  ⟨target_fetch 2, target_fetch 9, target_fetch 12, target_fetch 11⟩

def targetStep : Step := LiftSsaExt.step runtime target

def Hit.targetPc : Hit → Nat
  | .pair _ _ => 3
  | .triple _ _ _ => 5

private def Hit.resultSlot : Hit → Nat
  | .pair _ _ => 6
  | .triple _ _ _ => 7

section
attribute [local cbv_opaque] targetStep target

@[local cbv_eval] private theorem target_step_at_module
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    targetStep ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
      match targetRows[pc]? with
      | none => .stuck
      | some block => LiftSsaExt.exec runtime target ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ block := by
  obtain ⟨tables, code, h⟩ : ∃ tables code, target = .extended tables code := ⟨_, _, rfl⟩
  have rows := projected_rows
  rw [h] at rows
  change code 31 = targetRows at rows
  rw [targetStep, h]
  simp only [LiftSsaExt.step, State.currentModule, rows]
  rfl

private def atSelect (value : FullVal) : State Unit :=
  let s := (initial 0 value).atPc 2
  { (s.withRegs (s.frame.regs.write 2 value)) with process := { s.process with reds := 9 } }

private theorem target_prefix (value : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 2) (initial 0 value) = TracedStep.run targetStep fuel (atSelect value) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private theorem hit_route (hit : Hit) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 3) (initial 0 hit.value) =
      TracedStep.run targetStep fuel ((atSelect hit.value).atPc hit.targetPc) := by
  refine (target_prefix hit.value (fuel + 1)).trans ?_
  cases hit
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem target_hits (hit : Hit) : At targetStep 3 0 hit.value hit.targetPc [] none 2 hit.value :=
  ⟨_, hit_route hit 0, rfl, rfl, rfl, rfl, rfl⟩

private def normalLanding (hit : Hit) : State Unit :=
  let s := (atSelect hit.value).atPc 11
  s.withRegs ((s.frame.regs.write hit.resultSlot hit.answer).write 4 hit.answer)

private theorem hit_prefix (hit : Hit) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 5) (initial 0 hit.value) =
      TracedStep.run targetStep fuel (normalLanding hit) := by
  refine (hit_route hit (fuel + 2)).trans ?_
  cases hit
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem target_normal (hit : Hit) :
    At targetStep 5 0 hit.value 11 [] none 4 hit.answer ∧
    TracedStep.run targetStep 6 (initial 0 hit.value) = returned hit.answer := by
  refine ⟨⟨_, hit_prefix hit 0, rfl, rfl, rfl, rfl, rfl⟩, (hit_prefix hit 1).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private def defaultState (value : FullVal) : State Unit :=
  let s := (atSelect value).atPc 7
  s.withRegs (s.frame.regs.write 3 value)

private theorem miss_at_select (value : FullVal) (miss : FallsThrough value) :
    targetStep (atSelect value) = .next [] (defaultState value) := by
  have step := target_step_at_module 2 (atSelect value).frame.regs [] none [] (atSelect value).process
  change targetStep (atSelect value) = _ at step
  rw [step]
  change FullSsa.execEdge runtime (atSelect value)
    (LiftSsaExt.selectDestination .TupleArity value [(.int 2, ⟨3, []⟩), (.int 3, ⟨5, []⟩)] ⟨7, [(3, .param 3)]⟩) = _
  rw [select_default value _ _ _ miss]
  with_unfolding_all rfl

private theorem miss_route (value : FullVal) (miss : FallsThrough value) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 3) (initial 0 value) = TracedStep.run targetStep fuel (defaultState value) := by
  refine (target_prefix value (fuel + 1)).trans ?_
  simp only [TracedStep.run, miss_at_select value miss, List.nil_append]

theorem target_defaults (value : FullVal) (miss : FallsThrough value) :
    At targetStep 3 0 value 7 [] none 3 value :=
  ⟨_, miss_route value miss 0, rfl, rfl, rfl, rfl, rfl⟩

private def pending (value : FullVal) : State Unit :=
  let s := (defaultState value).atPc 12
  let s := s.withRegs ((s.frame.regs.write 8 (.atom 7)).write 9 (rejected value).reason)
  { s with frame := { s.frame with caught := some (exceptionTarget.handler, rejected value) } }

private theorem caught_prefix (value : FullVal) (miss : FallsThrough value) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 6) (initial 0 value) = TracedStep.run targetStep fuel (pending value) := by
  refine (miss_route value miss (fuel + 3)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private def afterReader (value : FullVal) : State Unit :=
  let s := (pending value).atPc 13
  { s with frame := { s.frame with regs := s.frame.regs.write 10 (caughtValue value), caught := none } }

private def caughtReturn (value : FullVal) : State Unit :=
  let s := (afterReader value).atPc 11
  { (s.withRegs (s.frame.regs.write 4 (caughtValue value))) with process := { s.process with reds := 8 } }

private theorem reads_exception (value : FullVal) :
    targetStep (pending value) = .next [] (afterReader value) := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem supplies_return (value : FullVal) :
    targetStep (afterReader value) = .next [] (caughtReturn value) := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem returns_caught_value (value : FullVal) :
    targetStep (caughtReturn value) = .done [.evReturn (caughtValue value)] (.returned (caughtValue value)) := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem target_caught (value : FullVal) (miss : FallsThrough value) :
    At targetStep 6 0 value 12 [] (some (exceptionTarget.handler, rejected value)) 3 value ∧
    At targetStep 7 0 value 13 [] none 10 (caughtValue value) ∧
    At targetStep 8 0 value 11 [] none 4 (caughtValue value) ∧
    TracedStep.run targetStep 9 (initial 0 value) = returned (caughtValue value) := by
  refine ⟨⟨_, caught_prefix value miss 0, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨afterReader value, (caught_prefix value miss 1).trans ?_, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨caughtReturn value, (caught_prefix value miss 2).trans ?_, rfl, rfl, rfl, rfl, rfl⟩,
    (caught_prefix value miss 3).trans ?_⟩
  all_goals simp only [TracedStep.run, reads_exception, supplies_return, returns_caught_value,
    List.nil_append, returned]

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity
