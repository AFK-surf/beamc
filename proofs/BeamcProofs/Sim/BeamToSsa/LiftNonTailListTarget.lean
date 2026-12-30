import BeamcProofs.Sim.BeamToSsa.LiftNonTailListSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NonTailList

open Spec FullMachine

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

private def jumpRow (edge : FullSsa.Edge) : LiftSsaExt.Block :=
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

def targetHead : LiftSsaExt.Block := .reference (.prim ⟨.consHead, [.param 3], [7], none⟩)
def targetTail : LiftSsaExt.Block := .reference (.prim ⟨.consTail, [.param 3], [8], none⟩)
def targetCall : LiftSsaExt.Block := .reference (.control (.callDirect 0 [.param 9] (.keepMany [9])))
def targetTuple : LiftSsaExt.Block := .reference (.prim ⟨.makeTuple, [.param 8, .param 10], [10], none⟩)
def targetRaise : LiftSsaExt.Block := .reference (.control (.throwException .error (.param 14) (.constant .nil)))

private def ret (arg : Nat) : LiftSsaExt.Block := .reference (.control (.retMany [.param arg]))

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), jumpRow ⟨2, [(2, .param 1)]⟩,
    .primitive .isCons [.param 3] [6] none,
    .reference (.control (.condBr (.param 7) ⟨9, []⟩ ⟨4, [(3, .param 3)]⟩)),
    .primitive .isNil [.param 4] [11] none,
    .reference (.control (.condBr (.param 12) ⟨14, []⟩ ⟨6, [(4, .param 4)]⟩)),
    .reference (.prim ⟨.move, [.constant (.atom atomBadmatch)], [12], none⟩),
    .reference (.prim ⟨.makeTuple, [.param 13, .param 5], [13], none⟩), targetRaise,
    targetHead, targetTail, targetCall, targetTuple, ret 11, ret 4]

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
    target.fetch ⟨31, 9⟩ = some targetHead ∧
    target.fetch ⟨31, 10⟩ = some targetTail ∧
    target.fetch ⟨31, 11⟩ = some targetCall ∧
    target.fetch ⟨31, 12⟩ = some targetTuple ∧
    target.fetch ⟨31, 8⟩ = some targetRaise :=
  ⟨target_fetch 9, target_fetch 10, target_fetch 11, target_fetch 12, target_fetch 8⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

private def saved (head tail : FullVal) : Continuation :=
  let frame := (initial 12 0 (.cons head tail)).frame
  let regs := (frame.regs.write 2 (.cons head tail)).write 6 (.bool true)
  ⟨{ frame with regs := (regs.write 7 head).write 8 tail }, 0, some [9], none⟩

def targetEntered (outer inner tail : FullVal) : State Unit :=
  { initial 0 6 tail with stack := [saved inner tail, saved outer (.cons inner tail)] }

def targetLeafReturn (outer inner : FullVal) : State Unit :=
  let s := targetEntered outer inner .nil
  let frame := (saved inner .nil).frame
  ⟨{ frame with regs := frame.regs.write 9 .nil }, [saved outer (.cons inner .nil)], { s.process with reds := 5 }⟩

def targetInnerReturn (outer inner : FullVal) : State Unit :=
  let s := targetLeafReturn outer inner
  let frame := (saved outer (.cons inner .nil)).frame
  { s with frame := { frame with regs := frame.regs.write 9 (innerResult inner) }, stack := [] }

def targetFault (outer inner : FullVal) (bad : Int) : State Unit :=
  let value := FullVal.int bad
  let s := targetEntered outer inner value
  let regs := (s.frame.regs.write 2 value).write 6 (.bool false)
  let regs := ((regs.write 3 value).write 11 (.bool false)).write 4 value
  let regs := (regs.write 12 (.atom atomBadmatch)).write 13 (badmatch value).reason
  { (s.atPc 8).withRegs regs with process := { s.process with reds := 5 } }

section
attribute [local cbv_opaque] targetStep target

@[local cbv_eval] private theorem step_at_module
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    targetStep ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
    match targetRows[pc]? with
    | none => .stuck
    | some block => LiftSsaExt.exec ClosureCall.runtime target
        ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ block := by
  obtain ⟨tables, code, h⟩ : ∃ tables code, target = .extended tables code := ⟨_, _, rfl⟩
  have rows := target_fetch pc
  rw [h] at rows
  change (code 31)[pc]? = targetRows[pc]? at rows
  rw [targetStep, h]
  simp only [LiftSsaExt.step, State.currentModule, rows]
  cases targetRows[pc]? <;> rfl

theorem target_calls (outer inner tail : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 14) (initial 0 10 (inputValue outer inner tail)) =
      TracedStep.run targetStep fuel (targetEntered outer inner tail) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private theorem target_ret_leaf (outer inner : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 7) (targetEntered outer inner .nil) =
      TracedStep.run targetStep fuel (targetLeafReturn outer inner) := by
  conv_lhs => cbv
  conv_rhs => cbv

private theorem target_ret_inner (outer inner : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 2) (targetLeafReturn outer inner) =
      TracedStep.run targetStep fuel (targetInnerReturn outer inner) := by
  conv_lhs => cbv
  conv_rhs => cbv

private theorem target_ret_outer (outer inner : FullVal) :
    TracedStep.run targetStep 2 (targetInnerReturn outer inner) = returned (answer outer inner) := by
  conv_lhs => cbv
  rfl

private theorem target_fault_prefix (outer inner : FullVal) (bad : Int) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 8) (targetEntered outer inner (.int bad)) =
      TracedStep.run targetStep fuel (targetFault outer inner bad) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private theorem target_unwind (outer inner : FullVal) (bad : Int) :
    TracedStep.run targetStep 1 (targetFault outer inner bad) = exited (.int bad) := by
  conv_lhs => cbv
  rfl

end

theorem target_returns (outer inner : FullVal) :
    TracedStep.run targetStep 21 (initial 0 10 (inputValue outer inner .nil)) =
      ([], some (.inr (targetLeafReturn outer inner))) ∧
    TracedStep.run targetStep 23 (initial 0 10 (inputValue outer inner .nil)) =
      ([], some (.inr (targetInnerReturn outer inner))) ∧
    TracedStep.run targetStep 25 (initial 0 10 (inputValue outer inner .nil)) = returned (answer outer inner) :=
  ⟨(target_calls outer inner .nil 7).trans (target_ret_leaf outer inner 0),
    (target_calls outer inner .nil 9).trans
      ((target_ret_leaf outer inner 2).trans (target_ret_inner outer inner 0)),
    (target_calls outer inner .nil 11).trans
      ((target_ret_leaf outer inner 4).trans
        ((target_ret_inner outer inner 2).trans (target_ret_outer outer inner)))⟩

theorem target_rejects (outer inner : FullVal) (bad : Int) :
    TracedStep.run targetStep 22 (initial 0 10 (inputValue outer inner (.int bad))) =
      ([], some (.inr (targetFault outer inner bad))) ∧
    TracedStep.run targetStep 23 (initial 0 10 (inputValue outer inner (.int bad))) = exited (.int bad) :=
  ⟨(target_calls outer inner (.int bad) 8).trans (target_fault_prefix outer inner bad 0),
    (target_calls outer inner (.int bad) 9).trans
      ((target_fault_prefix outer inner bad 1).trans (target_unwind outer inner bad))⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NonTailList
