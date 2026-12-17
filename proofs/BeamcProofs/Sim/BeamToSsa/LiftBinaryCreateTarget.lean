import BeamcProofs.Sim.BeamToSsa.LiftBinaryCreateSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryCreate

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

theorem target_entry : target.tables.exports 31 32 3 = .function 0 := by
  with_unfolding_all rfl

def targetConstruct : LiftSsaExt.Block :=
  .reference (.prim ⟨.bsCreateBin modelSegments, [.param 7, .param 11, .param 8, .param 9], [11], some 7⟩)

private def jumpRow (edge : FullSsa.Edge) : LiftSsaExt.Block :=
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

def targetFailure : LiftSsaExt.Block := jumpRow ⟨5, []⟩

private def constantRow (slot : Nat) (value : Int) : LiftSsaExt.Block :=
  .reference (.prim ⟨.move, [.constant (.int value)], [slot], none⟩)

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), jumpRow ⟨2, [(6, .param 1), (7, .param 2), (8, .param 3)]⟩,
    constantRow 10 8, targetConstruct, .reference (.control (.retMany [.param 12])),
    constantRow 12 (-1), .reference (.control (.retMany [.param 13])), targetFailure]

private def codeAt31 : LiftSsaExt.Program → Array LiftSsaExt.Block
  | .reference p => (p.blocks 31).map .reference
  | .extended _ code => code 31

private theorem projected_rows : codeAt31 target = targetRows := by
  with_unfolding_all rfl

private theorem target_fetch (pc : Nat) : target.fetch ⟨31, pc⟩ = targetRows[pc]? := by
  rw [← projected_rows]
  generalize target = p
  cases p <;> simp [LiftSsaExt.Program.fetch, codeAt31]

theorem target_sites : target.fetch ⟨31, 3⟩ = some targetConstruct ∧
    target.fetch ⟨31, 7⟩ = some targetFailure :=
  ⟨target_fetch 3, target_fetch 7⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

private theorem step_at (s : State Unit) (pc : Nat) (point : s.frame.point = ⟨31, pc⟩)
    (block : LiftSsaExt.Block) (row : targetRows[pc]? = some block) :
    targetStep s = LiftSsaExt.exec ClosureCall.runtime target s block := by
  apply LiftSsaExt.step_of_fetch
  rw [point, target_fetch, row]

private def charged (v : Inputs) : State Unit :=
  let s := (initial 0 v).atPc 1
  { s with process := { s.process with reds := 9 } }

private def entered (v : Inputs) : State Unit :=
  let s := (charged v).atPc 2
  s.withRegs (((s.frame.regs.write 6 v.integer).write 7 v.slice).write 8 v.width)

private def beforeConstruct (v : Inputs) : State Unit :=
  let s := (entered v).atPc 3
  s.withRegs (s.frame.regs.write 10 (.int 8))

private theorem enter_prefix (v : Inputs) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 3) (initial 0 v) = TracedStep.run targetStep fuel (beforeConstruct v) := by
  have charge : targetStep (initial 0 v) = .next [] (charged v) :=
    step_at _ 0 rfl _ rfl
  have enter : targetStep (charged v) = .next [] (entered v) :=
    step_at _ 1 rfl _ rfl
  have setWidth : targetStep (entered v) = .next [] (beforeConstruct v) :=
    step_at _ 2 rfl _ rfl
  simp only [TracedStep.run, charge, enter, setWidth, List.nil_append]

private def afterConstruct (v : Inputs) (bits : List Bool) : State Unit :=
  let s := (beforeConstruct v).atPc 4
  s.withRegs (s.frame.regs.write 11 (.bitstring ⟨bits⟩))

private def afterFailure (v : Inputs) : State Unit := (beforeConstruct v).atPc 7

private theorem construction_step (v : Inputs) (out : Option (List Bool)) (built : v.build = out) :
    targetStep (beforeConstruct v) =
      match out with
      | some bits => .next [] (afterConstruct v bits)
      | none => .next [] (afterFailure v) := by
  rw [step_at (beforeConstruct v) 3 rfl targetConstruct rfl]
  have read : ([.param 7, .param 11, .param 8, .param 9] : List FullSsa.Operand).mapM
      (FullSsa.Operand.read (beforeConstruct v).frame.regs) = some v.operands := rfl
  cases out <;>
    simp only [targetConstruct, LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, read, construction_eval, built] <;>
    rfl

theorem target_hits (v : Inputs) (bits : List Bool) (built : v.build = some bits) :
    At targetStep 4 0 v 4 11 (some (.bitstring ⟨bits⟩)) ∧
    TracedStep.run targetStep 5 (initial 0 v) = returned (.bitstring ⟨bits⟩) := by
  have step := construction_step v (some bits) built
  have ret : targetStep (afterConstruct v bits) =
      .done [.evReturn (.bitstring ⟨bits⟩)] (.returned (.bitstring ⟨bits⟩)) :=
    step_at _ 4 rfl _ rfl
  constructor
  · exact ⟨afterConstruct v bits, (enter_prefix v 1).trans (by simp only [TracedStep.run, step, List.nil_append]), rfl, rfl, rfl⟩
  · rw [enter_prefix v 2]
    simp only [TracedStep.run, step, ret, List.nil_append]
    rfl

private def failureLanding (v : Inputs) : State Unit :=
  let s := (afterFailure v).atPc 5
  { s with process := { s.process with reds := 8 } }

private theorem failure_edge (v : Inputs) :
    targetStep (afterFailure v) = .next [] (failureLanding v) :=
  step_at _ 7 rfl _ rfl

private theorem failure_return (v : Inputs) :
    TracedStep.run targetStep 2 (failureLanding v) = returned (.int (-1)) := by
  let s := failureLanding v
  let moved := (s.atPc 6).withRegs (s.frame.regs.write 12 (.int (-1)))
  have move : targetStep s = .next [] moved := step_at _ 5 rfl _ rfl
  have ret : targetStep moved = .done [.evReturn (.int (-1))] (.returned (.int (-1))) :=
    step_at _ 6 rfl _ rfl
  change TracedStep.run targetStep 2 s = _
  simp only [TracedStep.run, move, ret, List.nil_append]
  rfl

theorem target_rejects (v : Inputs) (built : v.build = none) :
    At targetStep 4 0 v 7 11 none ∧ At targetStep 5 0 v 5 11 none ∧
    TracedStep.run targetStep 7 (initial 0 v) = returned (.int (-1)) := by
  have step := construction_step v none built
  refine ⟨⟨afterFailure v, (enter_prefix v 1).trans ?_, rfl, rfl, rfl⟩,
    ⟨failureLanding v, (enter_prefix v 2).trans ?_, rfl, rfl, rfl⟩, (enter_prefix v 4).trans ?_⟩
  · simp only [TracedStep.run, step, List.nil_append]
  · simp only [TracedStep.run, step, failure_edge, List.nil_append]
  · rw [show TracedStep.run targetStep 4 (beforeConstruct v) =
        TracedStep.run targetStep 2 (failureLanding v) from by
      simp only [TracedStep.run, step, failure_edge, List.nil_append]]
    exact failure_return v

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryCreate
