import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveFixture
import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveResults

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive

open Spec FullMachine BeamcCore.Opt BeamcCore.Lift
open BeamcProofs.Opt.Extracted

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

@[local cbv_eval] theorem bind_no_results (regs : RegFile) :
    FullSsa.bindResults regs [] [] = some regs := rfl

private def goto (edge : FullSsa.Edge) : LiftSsaExt.Block :=
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

private def prim (op : Prim) (args : List FullSsa.Operand) (writes : List Nat) : LiftSsaExt.Block :=
  .reference (.prim ⟨op, args, writes, none⟩)

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), goto ⟨2, [(2, .param 1)]⟩,
    prim .recvMarkerReserve [] [4], prim .recvMarkerBind [.param 5, .param 3] [],
    prim .recvMarkerUse [.param 3] [], prim .recvMarkerClear [.param 3] [], goto ⟨7, []⟩,
    .reference (.control (.checkReductions 1)), .recvPeek 5 6,
    .reference (.control (.condBr (.param 7) ⟨16, []⟩ ⟨12, []⟩)),
    prim .recvNext [] [], goto ⟨7, []⟩,
    prim .move [.constant (.int 5)] [9], .primitive .checkTimeout [.param 10] [] none,
    .recvWait (.param 10) 21, goto ⟨7, []⟩,
    prim .move [.constant (.int 7)] [7], .primitive (.comparison echoAtoms .EqExact) [.param 6, .param 8] [8] none,
    .reference (.control (.condBr (.param 9) ⟨19, []⟩ ⟨10, []⟩)),
    prim .removeMessage [] [], .reference (.control (.retMany [.param 6])),
    prim .move [.constant (.int 0)] [10], .reference (.control (.retMany [.param 11]))]

private def code (module : Nat) : Array LiftSsaExt.Block :=
  ([(31, targetRows)].lookup module).getD #[]

private theorem checked_target :
    ∃ tables : FullSsa.Program,
      LiftSsaExt.program (funIndex := none) compiledProgram Receive.external = some (.extended tables code) ∧
      tables.exports 31 32 1 = .function 0 := by
  refine ⟨?tables, ?projection, ?entry⟩
  case projection => with_unfolding_all rfl
  case entry => with_unfolding_all rfl

noncomputable def target : LiftSsaExt.Program := .extended checked_target.choose code

theorem target_projected : LiftSsaExt.program (funIndex := none) compiledProgram Receive.external = some target :=
  checked_target.choose_spec.1

theorem target_entry : target.tables.exports 31 32 1 = .function 0 := checked_target.choose_spec.2

@[local cbv_eval] theorem target_fetch (pc : Nat) : target.fetch ⟨31, pc⟩ = targetRows[pc]? := rfl

noncomputable def targetStep : Step := LiftSsaExt.step runtime target

@[local cbv_eval] theorem target_step_at_module
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process World) :
    targetStep ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
      match targetRows[pc]? with
      | none => .stuck
      | some block => LiftSsaExt.exec runtime target ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ block := by
  cases row : targetRows[pc]? with
  | some block =>
    exact LiftSsaExt.step_of_fetch runtime target ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩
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

attribute [local cbv_opaque] targetStep target LiftSsaExt.Program.fetch

private def scanning (input : FullVal) (scenario : Scenario) (mailbox : Mailbox) : State World :=
  let start := initial 7 input scenario
  { start.withRegs ((start.frame.regs.write 2 input).write 4 (.int 0)) with
    process := { start.process with mailbox, reds := 39, world := (1, scenario) } }

section
attribute [local cbv_opaque] Prim.eval runtime initialMailbox beforeMarker atMarker
  referenceOf Mailbox.bind Mailbox.useMarker Mailbox.clearMarker
attribute [local cbv_eval] eval_reserve eval_bind eval_use eval_clear reference_of_ref use_reserved clear_reserved

private theorem marked_prefix (ref : EntityId) (scenario : Scenario) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 7) (initial 0 (.ref ref) scenario) =
      TracedStep.run targetStep fuel (scanning (.ref ref) scenario atMarker) := by
  conv_lhs => cbv
  rw [clear_reserved]
  simp only [Prod.eta]
  cases fuel <;> rfl

theorem target_unmarked_prefix (input : FullVal) (notRef : referenceOf input = none)
    (scenario : Scenario) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 7) (initial 0 input scenario) =
      TracedStep.run targetStep fuel (scanning input scenario beforeMarker) := by
  conv_lhs => cbv
  simp only [notRef]
  simp only [Prod.eta]
  cases fuel <;> rfl

end

private def waiting (ref : EntityId) (scenario : Scenario) : State World :=
  let scan := scanning (.ref ref) scenario atMarker
  let regs : RegFile := fun slot => if 5 = slot then none else scan.frame.regs slot
  { (scan.atPc 14).withRegs ((regs.write 6 (.bool false)).write 9 (.int 5)) with
    process := { scan.process with reds := 38, mailbox := atWait, world := (2, scenario) } }

theorem target_waiting_prefix (ref : EntityId) (scenario : Scenario) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 12) (initial 0 (.ref ref) scenario) =
      TracedStep.run targetStep fuel (waiting ref scenario) := by
  rw [show fuel + 12 = (fuel + 5) + 7 from rfl, marked_prefix]
  conv_lhs => cbv
  simp only [Prod.eta]
  cases fuel <;> rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive
