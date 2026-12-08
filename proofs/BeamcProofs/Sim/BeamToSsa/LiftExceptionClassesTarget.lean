import BeamcProofs.Sim.BeamToSsa.LiftExceptionClassesSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses

open Spec FullMachine BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

private theorem target_some : (LiftSsaExt.program compiledProgram ClosureCall.external).isSome = true := by
  with_unfolding_all rfl

def target : LiftSsaExt.Program := (LiftSsaExt.program compiledProgram ClosureCall.external).get target_some

theorem target_projected : LiftSsaExt.program compiledProgram ClosureCall.external = some target :=
  (Option.some_get target_some).symm

theorem target_entry : target.tables.exports 31 32 4 = .function 0 := by
  with_unfolding_all rfl

def raiseEdge : LiftSsaExt.ExceptionTarget := ⟨9, .tryHandler⟩

def targetRaise : LiftSsaExt.Block :=
  .caughtPrimitive (.reference .rawRaise) [.param 9, .param 10, .param 11] [16] raiseEdge

def targetCompare : LiftSsaExt.Block :=
  .primitive (.comparison ClosureCall.atoms.val .EqExact) [.param 18, .param 13] [20] none

def targetBuild : LiftSsaExt.Block := .reference (.prim ⟨.buildStacktrace, [.param 20], [22], none⟩)

def targetRethrow : LiftSsaExt.Block := .reference (.prim ⟨.reRaise, [.param 15, .param 14], [], none⟩)

private def jumpRow (pc : Nat) (params : List (Nat × FullSsa.Operand)) : LiftSsaExt.Block :=
  let edge : FullSsa.Edge := ⟨pc, params⟩
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)),
    jumpRow 2 [(8, .param 1), (9, .param 2), (10, .param 3), (11, .param 4)],
    targetRaise, .reference (.control (.retMany [.param 10])),
    .landing .tryHandler [17, 18, 19], targetCompare,
    .reference (.control (.condBr (.param 21) ⟨10, []⟩ ⟨7, [(13, .param 19), (14, .param 20)]⟩)),
    targetRethrow, .reference (.control (.ret (.param 0))), jumpRow 4 [(12, .param 12)],
    .reference (.prim ⟨.makeTuple, [.param 18, .param 19, .param 20], [21], none⟩),
    targetBuild, .reference (.prim ⟨.makeTuple, [.param 22, .param 23], [23], none⟩),
    .reference (.control (.retMany [.param 24]))]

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

theorem target_sites : target.fetch ⟨31, 2⟩ = some targetRaise ∧
    target.fetch ⟨31, 4⟩ = some (.landing .tryHandler [17, 18, 19]) ∧
    target.fetch ⟨31, 5⟩ = some targetCompare ∧
    target.fetch ⟨31, 11⟩ = some targetBuild ∧
    target.fetch ⟨31, 7⟩ = some targetRethrow :=
  ⟨target_fetch 2, target_fetch 4, target_fetch 5, target_fetch 11, target_fetch 7⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

section
attribute [local cbv_opaque] targetStep target FullVal.exactEq unpackStacktrace
attribute [local cbv_eval] unpack_caught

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

private def beforeRaise (classValue reason traceInput wanted : FullVal) : State Unit :=
  let state := (start 0 classValue reason traceInput wanted).atPc 2
  let regs := (((state.frame.regs.write 8 classValue).write 9 reason).write 10 traceInput).write 11 wanted
  { (state.withRegs regs) with process := { state.process with reds := 9 } }

private def atGuard (payload : Payload) (wanted : FullVal) : State Unit :=
  let state := (beforeRaise payload.classValue payload.reason payload.traceInput wanted).atPc 5
  let regs := (((state.frame.regs.write 12 wanted).write 17 payload.classValue).write 18 payload.reason).write 19 payload.raw
  { (state.withRegs regs) with process := { state.process with reds := 8 } }

private theorem caught_prefix (payload : Payload) (wanted : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 5) (initial 0 payload wanted) =
      TracedStep.run targetStep fuel (atGuard payload wanted) := by
  obtain ⟨cls, reason, trace⟩ := payload
  cases cls
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem target_caught (payload : Payload) (wanted : FullVal) :
    At targetStep 5 5 (initial 0 payload wanted) [] none
      [(17, payload.classValue), (18, payload.reason), (19, payload.raw), (12, wanted)] :=
  ⟨atGuard payload wanted, caught_prefix payload wanted 0, rfl, rfl, rfl, rfl⟩

theorem target_matched (payload : Payload) (wanted : FullVal)
    (matching : payload.classValue.exactEq wanted = true) :
    TracedStep.run targetStep 11 (initial 0 payload wanted) = returned payload.answer := by
  rw [caught_prefix payload wanted 6]
  conv_lhs => cbv
  conv at matching => lhs; cbv
  simp only [matching, ite_true]
  conv_lhs => cbv
  with_unfolding_all rfl

theorem target_unmatched (payload : Payload) (wanted : FullVal)
    (mismatch : payload.classValue.exactEq wanted = false) :
    TracedStep.run targetStep 8 (initial 0 payload wanted) = exited payload.exception := by
  rw [caught_prefix payload wanted 3]
  conv_lhs => cbv
  conv at mismatch => lhs; cbv
  simp only [mismatch, Bool.false_eq_true, ite_false]
  conv_lhs => cbv
  with_unfolding_all rfl

private def normalAfterRaise (reason trace wanted : FullVal) : State Unit :=
  let state := (beforeRaise normalInput reason trace wanted).atPc 3
  state.withRegs (state.frame.regs.write 16 (.atom atomBadarg))

private theorem normal_prefix (reason trace wanted : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 3) (start 0 normalInput reason trace wanted) =
      TracedStep.run targetStep fuel (normalAfterRaise reason trace wanted) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

theorem target_normal (reason trace wanted : FullVal) :
    At targetStep 3 3 (start 0 normalInput reason trace wanted) [] none
      [(16, .atom atomBadarg), (9, reason)] ∧
    TracedStep.run targetStep 4 (start 0 normalInput reason trace wanted) = returned reason := by
  refine ⟨⟨normalAfterRaise reason trace wanted, normal_prefix reason trace wanted 0, rfl, rfl, rfl, rfl⟩, ?_⟩
  rw [normal_prefix reason trace wanted 1]
  conv_lhs => cbv
  with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses
