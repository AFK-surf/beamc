import BeamcProofs.Sim.BeamToSsa.LiftNestedRaiseSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NestedRaise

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

theorem target_entry : target.tables.exports 31 32 3 = .function 0 := by
  with_unfolding_all rfl

def innerEdge : LiftSsaExt.ExceptionTarget := ⟨11, .tryHandler⟩
def outerEdge : LiftSsaExt.ExceptionTarget := ⟨12, .tryHandler⟩

def targetRaise : LiftSsaExt.Block :=
  .caughtPrimitive (.reference .rawRaise) [.param 7, .param 8, .param 9] [10] innerEdge

def targetBuild : LiftSsaExt.Block := .reference (.prim ⟨.buildStacktrace, [.param 14], [14], none⟩)

def targetRethrow : LiftSsaExt.Block :=
  .caughtPrimitive (.reference .reRaise) [.param 14, .param 13] [] outerEdge

def jumpRow (pc : Nat) (params : List (Nat × FullSsa.Operand)) : LiftSsaExt.Block :=
  let edge : FullSsa.Edge := ⟨pc, params⟩
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), jumpRow 2 [(6, .param 1), (7, .param 2), (8, .param 3)],
    targetRaise, .reference (.control (.retMany [.param 11])),
    .landing .tryHandler [11, 12, 13], targetBuild, targetRethrow, .reference (.control (.ret (.param 0))),
    .landing .tryHandler [15, 16, 17], .reference (.prim ⟨.makeTuple, [.param 16, .param 17, .param 18], [18], none⟩),
    .reference (.control (.retMany [.param 19])), jumpRow 4 [], jumpRow 8 []]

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

theorem target_sites :
    target.fetch ⟨31, 2⟩ = some targetRaise ∧
    target.fetch ⟨31, 4⟩ = some (.landing .tryHandler [11, 12, 13]) ∧
    target.fetch ⟨31, 5⟩ = some targetBuild ∧
    target.fetch ⟨31, 6⟩ = some targetRethrow ∧
    target.fetch ⟨31, 8⟩ = some (.landing .tryHandler [15, 16, 17]) ∧
    target.fetch ⟨31, 11⟩ = some (jumpRow 4 []) ∧
    target.fetch ⟨31, 12⟩ = some (jumpRow 8 []) :=
  ⟨target_fetch 2, target_fetch 4, target_fetch 5, target_fetch 6, target_fetch 8, target_fetch 11,
    target_fetch 12⟩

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

private def beforeRaise (payload : Payload) : State Unit :=
  let s := (initial 0 payload).atPc 2
  let regs := ((s.frame.regs.write 6 payload.classValue).write 7 payload.reason).write 8 payload.trace
  { (s.withRegs regs) with process := { s.process with reds := 9 } }

private theorem entry_prefix (payload : Payload) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 2) (initial 0 payload) =
      TracedStep.run targetStep fuel (beforeRaise payload) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private def innerPending (payload : Payload) : State Unit :=
  let s := (beforeRaise payload).atPc 11
  { s with frame := { s.frame with caught := some (innerEdge.handler, payload.exception) } }

private theorem raise_prefix (payload : Payload) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 3) (initial 0 payload) =
      TracedStep.run targetStep fuel (innerPending payload) := by
  refine (entry_prefix payload (fuel + 1)).trans ?_
  obtain ⟨cls, reason, first, second⟩ := payload
  cases cls
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv

private def innerLanding (payload : Payload) : State Unit :=
  let s := (innerPending payload).atPc 5
  let regs := ((s.frame.regs.write 11 payload.classValue).write 12 payload.reason).write 13 payload.raw
  { s with frame := { s.frame with regs := regs, caught := none }, process := { s.process with reds := 8 } }

private theorem inner_prefix (payload : Payload) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 5) (initial 0 payload) =
      TracedStep.run targetStep fuel (innerLanding payload) := by
  refine (raise_prefix payload (fuel + 2)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private def built (payload : Payload) : State Unit :=
  let s := (innerLanding payload).atPc 6
  s.withRegs (s.frame.regs.write 14 payload.trace)

private theorem build_prefix (payload : Payload) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 6) (initial 0 payload) =
      TracedStep.run targetStep fuel (built payload) := by
  refine (inner_prefix payload (fuel + 1)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private def outerPending (payload : Payload) : State Unit :=
  let s := (built payload).atPc 12
  { s with frame := { s.frame with caught := some (outerEdge.handler, payload.exception) } }

private theorem rethrow_prefix (payload : Payload) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 7) (initial 0 payload) =
      TracedStep.run targetStep fuel (outerPending payload) := by
  refine (build_prefix payload (fuel + 1)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

private def outerLanding (payload : Payload) : State Unit :=
  let s := (outerPending payload).atPc 9
  let regs := ((s.frame.regs.write 15 payload.classValue).write 16 payload.reason).write 17 payload.raw
  { s with frame := { s.frame with regs := regs, caught := none }, process := { s.process with reds := 7 } }

private theorem outer_prefix (payload : Payload) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 9) (initial 0 payload) =
      TracedStep.run targetStep fuel (outerLanding payload) := by
  refine (rethrow_prefix payload (fuel + 2)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

theorem target_trace (payload : Payload) :
    At targetStep 3 0 payload 11 [] (some (innerEdge.handler, payload.exception)) [(10, none)] ∧
    At targetStep 5 0 payload 5 [] none
      [(11, some payload.classValue), (12, some payload.reason), (13, some payload.raw)] ∧
    At targetStep 6 0 payload 6 [] none
      [(12, some payload.reason), (13, some payload.raw), (14, some payload.trace)] ∧
    At targetStep 7 0 payload 12 [] (some (outerEdge.handler, payload.exception)) [] ∧
    At targetStep 9 0 payload 9 [] none
      [(15, some payload.classValue), (16, some payload.reason), (17, some payload.raw)] ∧
    TracedStep.run targetStep 11 (initial 0 payload) = returned payload.answer := by
  refine ⟨⟨_, raise_prefix payload 0, rfl, rfl, rfl, rfl⟩,
    ⟨_, inner_prefix payload 0, rfl, rfl, rfl, rfl⟩,
    ⟨_, build_prefix payload 0, rfl, rfl, rfl, rfl⟩,
    ⟨_, rethrow_prefix payload 0, rfl, rfl, rfl, rfl⟩,
    ⟨_, outer_prefix payload 0, rfl, rfl, rfl, rfl⟩,
    (outer_prefix payload 2).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NestedRaise
