import BeamcProofs.Sim.BeamToSsa.LiftMapMultiSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapMulti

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

theorem target_entry : target.tables.exports 31 32 4 = .function 0 := by
  with_unfolding_all rfl

def targetGuard : LiftSsaExt.Block := .primitive .isMap [.param 9] [18] none

def targetPut : LiftSsaExt.Block :=
  .reference (.prim ⟨.putMapAssoc, [.param 9, .param 10, .param 11], [19], none⟩)

def targetGet : LiftSsaExt.Block :=
  .reference (.prim ⟨.getMapElements, [.param 20, .param 10, .param 12], [20, 21], some 12⟩)

def targetBad : LiftSsaExt.Block :=
  .reference (.prim ⟨.putMapAssoc, [.param 15, .param 16, .param 17], [24], none⟩)

private def jumpRow (edge : FullSsa.Edge) : LiftSsaExt.Block :=
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

def targetFailure : LiftSsaExt.Block := jumpRow ⟨4, [(12, .param 9), (13, .param 20)]⟩

private def tuple (items : List FullSsa.Operand) (dest : Nat) : LiftSsaExt.Block :=
  .reference (.prim ⟨.makeTuple, items, [dest], none⟩)

private def ret (slot : Nat) : LiftSsaExt.Block := .reference (.control (.retMany [.param slot]))

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)),
    jumpRow ⟨2, [(8, .param 1), (9, .param 2), (10, .param 3), (11, .param 4)]⟩,
    targetGuard, .reference (.control (.condBr (.param 19) ⟨8, []⟩
      ⟨6, [(14, .param 9), (15, .param 10), (16, .param 11)]⟩)),
    tuple [.param 13, .param 14] 23, ret 24,
    targetBad, ret 25,
    targetPut, targetGet, tuple [.param 21, .param 22, .param 20] 22, ret 23,
    targetFailure]

private def codeAt31 : LiftSsaExt.Program → Array LiftSsaExt.Block
  | .reference p => (p.blocks 31).map .reference
  | .extended _ code => code 31

private theorem projected_rows : codeAt31 target = targetRows := by
  with_unfolding_all rfl

private theorem target_fetch (pc : Nat) : target.fetch ⟨31, pc⟩ = targetRows[pc]? := by
  rw [← projected_rows]
  generalize target = p
  cases p <;> simp [LiftSsaExt.Program.fetch, codeAt31]

theorem target_sites :
    target.fetch ⟨31, 2⟩ = some targetGuard ∧ target.fetch ⟨31, 8⟩ = some targetPut ∧
    target.fetch ⟨31, 9⟩ = some targetGet ∧ target.fetch ⟨31, 12⟩ = some targetFailure ∧
    target.fetch ⟨31, 6⟩ = some targetBad :=
  ⟨target_fetch 2, target_fetch 8, target_fetch 9, target_fetch 12, target_fetch 6⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

section
attribute [local cbv_opaque] targetStep target updated lookupBoth isMap Prim.eval ClosureCall.runtime
attribute [local cbv_eval] target_map_test eval_put eval_get eval_tuple

@[local cbv_eval] private theorem step_at_module
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    targetStep ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
      match targetRows[pc]? with
      | none => .stuck
      | some block => LiftSsaExt.exec ClosureCall.runtime target ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ block := by
  cases row : targetRows[pc]? with
  | some block =>
    exact LiftSsaExt.step_of_fetch ClosureCall.runtime target ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩
      ((target_fetch pc).trans row)
  | none =>
    have missing := (target_fetch pc).trans row
    unfold targetStep
    generalize target = program at missing ⊢
    cases program with
    | reference code =>
      have empty : (code.blocks 31)[pc]? = none := Option.map_eq_none_iff.mp missing
      simp only [LiftSsaExt.step, FullSsa.step, State.currentModule, empty]
    | extended tables code =>
      change (code 31)[pc]? = none at missing
      simp only [LiftSsaExt.step, State.currentModule, missing]

private def afterGuard (input key value probe : FullVal) (pc : Nat) : State Unit :=
  let s := (initial 0 input key value probe).atPc pc
  let rs := (((s.frame.regs.write 8 input).write 9 key).write 10 value).write 11 probe
  let rs := rs.write 18 (.bool (isMap input))
  { (s.withRegs rs) with process := { s.process with reds := 9 } }

private def beforeLookup (entries : Bindings) (key value probe : FullVal) : State Unit :=
  let s := afterGuard (.map entries) key value probe 9
  s.withRegs (s.frame.regs.write 19 (.map (updated entries key value)))

private theorem update_prefix (entries : Bindings) (key value probe : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 5) (initial 0 (.map entries) key value probe) =
      TracedStep.run targetStep fuel (beforeLookup entries key value probe) := by
  conv_lhs => cbv
  simp only [isMap, ite_true]
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem target_updated (entries : Bindings) (key value probe : FullVal) :
    At targetStep 5 9 (initial 0 (.map entries) key value probe)
      [(8, some (.map entries)), (19, some (.map (updated entries key value)))] :=
  ⟨_, update_prefix entries key value probe 0, rfl, rfl⟩

private def afterHit (entries : Bindings) (key value probe first second : FullVal) : State Unit :=
  let s := (beforeLookup entries key value probe).atPc 10
  s.withRegs ((s.frame.regs.write 20 first).write 21 second)

private theorem hit_prefix (entries : Bindings) (key value probe first second : FullVal)
    (found : lookupBoth (updated entries key value) key probe = some [first, second]) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 6) (initial 0 (.map entries) key value probe) =
      TracedStep.run targetStep fuel (afterHit entries key value probe first second) := by
  refine (update_prefix entries key value probe (fuel + 1)).trans ?_
  conv_lhs => cbv
  simp only [found]
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem target_hit (entries : Bindings) (key value probe first second : FullVal)
    (found : lookupBoth (updated entries key value) key probe = some [first, second]) :
    At targetStep 6 10 (initial 0 (.map entries) key value probe)
      [(20, some first), (21, some second), (19, some (.map (updated entries key value)))] ∧
    TracedStep.run targetStep 9 (initial 0 (.map entries) key value probe) =
      returned (.tuple [first, second, .map (updated entries key value)]) := by
  refine ⟨⟨_, hit_prefix entries key value probe first second found 0, rfl, rfl⟩,
    (hit_prefix entries key value probe first second found 3).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem miss_prefix (entries : Bindings) (key value probe : FullVal)
    (missing : lookupBoth (updated entries key value) key probe = none) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 6) (initial 0 (.map entries) key value probe) =
      TracedStep.run targetStep fuel ((beforeLookup entries key value probe).atPc 12) := by
  refine (update_prefix entries key value probe (fuel + 1)).trans ?_
  conv_lhs => cbv
  simp only [missing]
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem target_miss (entries : Bindings) (key value probe : FullVal)
    (missing : lookupBoth (updated entries key value) key probe = none) :
    At targetStep 6 12 (initial 0 (.map entries) key value probe) [(20, none), (21, none)] ∧
    TracedStep.run targetStep 9 (initial 0 (.map entries) key value probe) =
      returned (.tuple [.map entries, .map (updated entries key value)]) := by
  refine ⟨⟨_, miss_prefix entries key value probe missing 0, rfl, rfl⟩,
    (miss_prefix entries key value probe missing 3).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private def beforeReject (input key value probe : FullVal) : State Unit :=
  let s := afterGuard input key value probe 6
  s.withRegs (((s.frame.regs.write 14 input).write 15 key).write 16 value)

private theorem reject_prefix (input key value probe : FullVal) (nonMap : isMap input = false) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 4) (initial 0 input key value probe) =
      TracedStep.run targetStep fuel (beforeReject input key value probe) := by
  conv_lhs => cbv
  simp only [nonMap, Bool.false_eq_true, ite_false]
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals simp only [nonMap]
  all_goals with_unfolding_all rfl

theorem target_bad (input key value probe : FullVal) (nonMap : isMap input = false) :
    TracedStep.run targetStep 5 (initial 0 input key value probe) = rejected input := by
  rw [reject_prefix input key value probe nonMap 1]
  let state := beforeReject input key value probe
  have atPut : target.fetch state.frame.point = some targetBad := target_fetch 6
  have fault : targetStep state = .done [.evExit (badmap input)] (.exited (badmap input)) := by
    rw [targetStep, LiftSsaExt.step_of_fetch ClosureCall.runtime target state atPut]
    have read : ([.param 15, .param 16, .param 17] : List FullSsa.Operand).mapM
        (FullSsa.Operand.read state.frame.regs) = some [input, key, value] := rfl
    have moduleId : state.currentModule = 31 := rfl
    simp only [targetBad, LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, read, moduleId,
      eval_reject state.process input key value nonMap]
    simp [state, beforeReject, afterGuard, initial, State.initial, State.atPc, State.withRegs,
      State.raise, unwind, TracedStep.prepend]
  change TracedStep.run (targetStep) 1 state = rejected input
  simp only [TracedStep.run, fault, rejected]

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapMulti
