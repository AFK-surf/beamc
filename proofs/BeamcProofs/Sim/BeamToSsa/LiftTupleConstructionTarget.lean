import BeamcProofs.Sim.BeamToSsa.LiftTupleConstructionSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction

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

private def pairEdge : FullSsa.Edge := ⟨3, [(3, .param 3)]⟩
private def tripleEdge : FullSsa.Edge := ⟨7, [(4, .param 3)]⟩
private def fallbackEdge : FullSsa.Edge := ⟨12, [(5, .param 3)]⟩

def targetSelect : LiftSsaExt.Block :=
  .select .TupleArity (.param 3) [(.int 2, pairEdge), (.int 3, tripleEdge)] fallbackEdge

def targetFailure : LiftSsaExt.Block :=
  .reference (.control (.throwException .error (.param 16) (.constant .nil)))

private def jumpRow (pc slot : Nat) (arg : FullSsa.Operand) : LiftSsaExt.Block :=
  let edge : FullSsa.Edge := ⟨pc, [(slot, arg)]⟩
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

private def getElement (index operand dest : Nat) : LiftSsaExt.Block :=
  .reference (.prim ⟨.tupleGet index, [.param operand], [dest], none⟩)

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), jumpRow 2 2 (.param 1), targetSelect,
    getElement 0 4 7, getElement 1 4 8,
    .reference (.prim ⟨.makeTuple, [.param 9, .param 8], [9], none⟩),
    .reference (.control (.retMany [.param 10])),
    getElement 0 5 10, getElement 1 5 11, getElement 2 5 12,
    .reference (.prim ⟨.makeTuple, [.param 13, .param 11, .param 12], [13], none⟩),
    .reference (.control (.retMany [.param 14])),
    .reference (.prim ⟨.move, [.constant (.atom atomCaseClause)], [14], none⟩),
    .reference (.prim ⟨.makeTuple, [.param 15, .param 6], [15], none⟩), targetFailure]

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
    target.fetch ⟨31, 14⟩ = some targetFailure :=
  ⟨target_fetch 2, target_fetch 14⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

section
attribute [local cbv_opaque] targetStep target

@[local cbv_eval] private theorem target_step_at_module
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    targetStep ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
      match targetRows[pc]? with
      | none => .stuck
      | some block => LiftSsaExt.exec ClosureCall.runtime target ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ block := by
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

theorem target_normal (hit : Hit) :
    TracedStep.run targetStep hit.fuel (initial 0 hit.value) = returned hit.answer := by
  cases hit
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem target_pair_fields (a b : FullVal) :
    At targetStep 5 5 (initial 0 (.tuple [a, b])) [(7, a), (8, b)] := by
  let input : FullVal := .tuple [a, b]
  let state := (atSelect input).atPc 5
  let regs := ((state.frame.regs.write 3 input).write 7 a).write 8 b
  refine ⟨state.withRegs regs, ?_, rfl, rfl⟩
  conv_lhs => cbv
  with_unfolding_all rfl

theorem target_triple_fields (a b c : FullVal) :
    At targetStep 6 10 (initial 0 (.tuple [a, b, c])) [(10, a), (11, b), (12, c)] := by
  let input : FullVal := .tuple [a, b, c]
  let state := (atSelect input).atPc 10
  let regs := (((state.frame.regs.write 4 input).write 10 a).write 11 b).write 12 c
  refine ⟨state.withRegs regs, ?_, rfl, rfl⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private def defaultState (value : FullVal) : State Unit :=
  let s := (atSelect value).atPc 12
  s.withRegs (s.frame.regs.write 5 value)

private theorem miss_at_select (value : FullVal) (miss : FallsThrough value) :
    targetStep (atSelect value) = .next [] (defaultState value) := by
  have step := target_step_at_module 2 (atSelect value).frame.regs [] none [] (atSelect value).process
  change targetStep (atSelect value) = _ at step
  rw [step]
  change FullSsa.execEdge ClosureCall.runtime (atSelect value)
    (LiftSsaExt.selectDestination .TupleArity value [(.int 2, pairEdge), (.int 3, tripleEdge)] fallbackEdge) = _
  rw [select_default value _ _ _ miss]
  with_unfolding_all rfl

private theorem miss_route (value : FullVal) (miss : FallsThrough value) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 3) (initial 0 value) = TracedStep.run targetStep fuel (defaultState value) := by
  refine (target_prefix value (fuel + 1)).trans ?_
  simp only [TracedStep.run, miss_at_select value miss, List.nil_append]

theorem target_default (value : FullVal) (miss : FallsThrough value) :
    At targetStep 3 12 (initial 0 value) [(5, value)] :=
  ⟨_, miss_route value miss 0, rfl, rfl⟩

theorem target_rejects (value : FullVal) (miss : FallsThrough value) :
    TracedStep.run targetStep 6 (initial 0 value) = rejected value := by
  rw [miss_route value miss 3]
  conv_lhs => cbv
  with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction
