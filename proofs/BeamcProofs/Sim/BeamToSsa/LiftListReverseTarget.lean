import BeamcProofs.Sim.BeamToSsa.LiftListReverseSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ListReverse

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

theorem target_entry : target.tables.exports 31 32 2 = .function 0 := by
  with_unfolding_all rfl

private def jumpRow (edge : FullSsa.Edge) : LiftSsaExt.Block :=
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

def targetCons : LiftSsaExt.Block := .primitive .isCons [.param 5] [9] none
def targetHead : LiftSsaExt.Block := .reference (.prim ⟨.consHead, [.param 5], [10], none⟩)
def targetTail : LiftSsaExt.Block := .reference (.prim ⟨.consTail, [.param 5], [11], none⟩)
def targetPush : LiftSsaExt.Block := .primitive .makeCons [.param 11, .param 6] [12] none
def targetRecurse : LiftSsaExt.Block := .reference (.control (.callDirect 0 [.param 12, .param 13] .tail))
def targetNil : LiftSsaExt.Block := .primitive .isNil [.param 7] [13] none

private def ret (arg : Nat) : LiftSsaExt.Block := .reference (.control (.retMany [.param arg]))

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), jumpRow ⟨2, [(4, .param 1), (5, .param 2)]⟩,
    targetCons, .reference (.control (.condBr (.param 10) ⟨8, []⟩ ⟨4, [(6, .param 5), (7, .param 6)]⟩)),
    targetNil, .reference (.control (.condBr (.param 14) ⟨12, []⟩ ⟨6, []⟩)),
    .reference (.prim ⟨.move, [.constant (.int (-1))], [14], none⟩), ret 15,
    targetHead, targetTail, targetPush, targetRecurse, ret 8]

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
    target.fetch ⟨31, 2⟩ = some targetCons ∧
    target.fetch ⟨31, 8⟩ = some targetHead ∧
    target.fetch ⟨31, 9⟩ = some targetTail ∧
    target.fetch ⟨31, 10⟩ = some targetPush ∧
    target.fetch ⟨31, 11⟩ = some targetRecurse ∧
    target.fetch ⟨31, 4⟩ = some targetNil :=
  ⟨target_fetch 2, target_fetch 8, target_fetch 9, target_fetch 10, target_fetch 11, target_fetch 4⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

section
attribute [local cbv_opaque] targetStep target Spec.charge
attribute [local cbv_eval] charge_one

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

/-- After both SSA field reads, construction reuses the accumulator as the
new cons tail. The self-tail call reenters without pushing a continuation. -/
theorem target_cons_prefix (head tail acc : FullVal) (budget fuel : Nat) :
    TracedStep.run targetStep (fuel + 8) (initial 0 (budget + 2) (.cons head tail) acc) =
      TracedStep.run targetStep fuel (initial 0 budget tail (.cons head acc)) := by
  conv_lhs => cbv
  conv_rhs => cbv

private theorem target_finish (endValue : Terminator) (budget : Nat) (acc : FullVal) :
    TracedStep.run targetStep 8 (initial 0 (budget + 1) endValue.value acc) =
      returned (answer [] endValue acc) := by
  cases endValue <;> (conv_lhs => cbv) <;> rfl

end

theorem target_runs (elements : List FullVal) (endValue : Terminator)
    (acc : FullVal) (budget : Nat) (enough : 2 * elements.length + 1 ≤ budget) :
    TracedStep.run targetStep (8 * elements.length + 8)
      (initial 0 budget (spine elements endValue) acc) = returned (answer elements endValue acc) := by
  induction elements generalizing acc budget with
  | nil =>
    obtain ⟨budget, rfl⟩ : ∃ n, budget = n + 1 := ⟨budget - 1, by simp at enough; omega⟩
    exact target_finish endValue budget acc
  | cons head tail ih =>
    obtain ⟨budget, rfl⟩ : ∃ n, budget = n + 2 := by
      simp only [List.length_cons, Nat.mul_succ] at enough
      exact ⟨budget - 2, by omega⟩
    have bounded : 2 * tail.length + 1 ≤ budget := by
      simp only [List.length_cons, Nat.mul_succ] at enough
      omega
    change TracedStep.run targetStep (8 * (tail.length + 1) + 8)
      (initial 0 (budget + 2) (.cons head (spine tail endValue)) acc) = _
    rw [Nat.mul_succ, target_cons_prefix]
    cases endValue <;> simpa [answer] using ih (.cons head acc) budget bounded

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ListReverse
