import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards

open Spec FullMachine BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

-- `cbv` must not decide `intFits` on a symbolic integer: its bound is `2 ^ 4194240`.
attribute [local cbv_opaque] intFits

private theorem target_some : (LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external).isSome = true := by
  with_unfolding_all rfl

def target : LiftSsaExt.Program := (LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external).get target_some

theorem target_projected : LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target :=
  (Option.some_get target_some).symm

theorem target_entry : target.tables.exports 31 32 2 = .function 0 := by
  with_unfolding_all rfl

private def arithmeticRow (op : Prim) (dest : Nat) : LiftSsaExt.Block :=
  .reference (.prim ⟨op, [.param 5, .param 6], [dest], none⟩)

def targetAdd : LiftSsaExt.Block := arithmeticRow .add 16
def targetSub : LiftSsaExt.Block := arithmeticRow .sub 17
def targetMul : LiftSsaExt.Block := arithmeticRow .mul 18

def targetLt : LiftSsaExt.Block := .primitive (.comparison atoms.val .Lt) [.param 5, .param 20] [20] none
def targetGe : LiftSsaExt.Block := .primitive (.comparison atoms.val .Ge) [.param 8, .param 22] [22] none
def targetEq : LiftSsaExt.Block := .primitive (.comparison atoms.val .EqExact) [.param 12, .param 24] [24] none

private def jumpRow (edge : FullSsa.Edge) : LiftSsaExt.Block :=
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

private def zero (slot : Nat) : LiftSsaExt.Block :=
  .reference (.prim ⟨.move, [.constant (.int 0)], [slot], none⟩)

private def ret (slot : Nat) : LiftSsaExt.Block := .reference (.control (.retMany [.param slot]))

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), jumpRow ⟨2, [(4, .param 1), (5, .param 2)]⟩,
    targetAdd, targetSub, targetMul, zero 19, targetLt,
    .reference (.control (.condBr (.param 21) ⟨15, []⟩
      ⟨8, [(6, .param 5), (7, .param 6), (8, .param 17), (9, .param 18), (10, .param 19)]⟩)),
    zero 21, targetGe,
    .reference (.control (.condBr (.param 23) ⟨16, []⟩ ⟨11, [(11, .param 7), (12, .param 9), (13, .param 11)]⟩)),
    zero 23, targetEq,
    .reference (.control (.condBr (.param 25) ⟨17, []⟩ ⟨14, [(14, .param 14)]⟩)),
    ret 15, ret 17, ret 10, ret 13]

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
    target.fetch ⟨31, 2⟩ = some targetAdd ∧
    target.fetch ⟨31, 3⟩ = some targetSub ∧
    target.fetch ⟨31, 4⟩ = some targetMul ∧
    target.fetch ⟨31, 6⟩ = some targetLt ∧
    target.fetch ⟨31, 9⟩ = some targetGe ∧
    target.fetch ⟨31, 12⟩ = some targetEq :=
  ⟨target_fetch 2, target_fetch 3, target_fetch 4, target_fetch 6, target_fetch 9, target_fetch 12⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

section
attribute [local cbv_opaque] targetStep target Comparison.test FullVal.exactEq negative nonnegativeValue isZero Int.add Int.sub Int.mul
attribute [local cbv_eval] test_lt test_ge test_eq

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

private def beforeAdd (left right : FullVal) : State Unit :=
  let state := (initial 0 left right).atPc 2
  { (state.withRegs ((state.frame.regs.write 4 left).write 5 right)) with
    process := { state.process with reds := 9 } }

private theorem entry_prefix (left right : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 2) (initial 0 left right) =
      TracedStep.run targetStep fuel (beforeAdd left right) := by
  conv_lhs => cbv
  conv_rhs => cbv
  all_goals with_unfolding_all rfl

private def afterArith (left right : Int) : State Unit :=
  let s := (beforeAdd (.int left) (.int right)).atPc 5
  s.withRegs (((s.frame.regs.write 16 (.int (left + right))).write 17 (.int (left - right))).write
    18 (.int (left * right)))

private theorem arith_prefix (left right : Int) (fits : ResultsFit left right) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 5) (initial 0 (.int left) (.int right)) =
      TracedStep.run targetStep fuel (afterArith left right) := by
  obtain ⟨fitsAdd, fitsSub, fitsMul⟩ := fits
  -- `cbv` leaves the operations as `Int.add`, `Int.sub` and `Int.mul`.
  have fitsAddRaw : intFits (left.add right) = true := fitsAdd
  have fitsSubRaw : intFits (left.sub right) = true := fitsSub
  have fitsMulRaw : intFits (left.mul right) = true := fitsMul
  conv_lhs => cbv
  all_goals try simp only [fitsAddRaw, fitsSubRaw, fitsMulRaw, fitsAdd, fitsSub, fitsMul, ↓reduceIte]
  all_goals try conv_lhs => cbv
  all_goals try simp only [fitsAddRaw, fitsSubRaw, fitsMulRaw, fitsAdd, fitsSub, fitsMul, ↓reduceIte]
  all_goals try conv_lhs => cbv
  all_goals try simp only [fitsAddRaw, fitsSubRaw, fitsMulRaw, fitsAdd, fitsSub, fitsMul, ↓reduceIte]
  all_goals try conv_lhs => cbv
  all_goals try simp only [fitsAddRaw, fitsSubRaw, fitsMulRaw, fitsAdd, fitsSub, fitsMul, ↓reduceIte]
  all_goals try conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem target_results (left right : Int) (fits : ResultsFit left right) :
    resultsView (TracedStep.run targetStep 5 (initial 0 (.int left) (.int right))) [16, 17, 18] =
      ([], some (⟨31, 5⟩, outputs left right)) := by
  rw [arith_prefix left right fits 0]
  rfl

private theorem returns_lt (left right : Int) (lt : negative left = true) :
    TracedStep.run targetStep 10 (afterArith left right) = returned (left + right) := by
  conv_lhs => cbv
  simp only [lt, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem returns_ge (left right : Int) (lt : negative left = false) (ge : nonnegativeValue right = true) :
    TracedStep.run targetStep 10 (afterArith left right) = returned (left - right) := by
  conv_lhs => cbv
  simp only [lt, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  simp only [ge, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem returns_eq (left right : Int) (lt : negative left = false) (ge : nonnegativeValue right = false) (eq : isZero left = true) :
    TracedStep.run targetStep 10 (afterArith left right) = returned (left + right) := by
  conv_lhs => cbv
  simp only [lt, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  simp only [ge, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  simp only [eq, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem returns_remaining (left right : Int) (lt : negative left = false) (ge : nonnegativeValue right = false) (eq : isZero left = false) :
    TracedStep.run targetStep 10 (afterArith left right) = returned (left * right) := by
  conv_lhs => cbv
  simp only [lt, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  simp only [ge, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  simp only [eq, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem target_returns (left right : Int) (fits : ResultsFit left right) :
    TracedStep.run targetStep 15 (initial 0 (.int left) (.int right)) = returned (selected left right) := by
  rw [arith_prefix left right fits 10]
  cases lt : negative left with
  | true => simpa only [selected, lt, ite_true] using returns_lt left right lt
  | false =>
    cases ge : nonnegativeValue right with
    | true => simpa only [selected, lt, ge, Bool.false_eq_true, ite_false, ite_true] using returns_ge left right lt ge
    | false =>
      cases eq : isZero left with
      | true => simpa only [selected, lt, ge, eq, Bool.false_eq_true, ite_false, ite_true] using returns_eq left right lt ge eq
      | false => simpa only [selected, lt, ge, eq, Bool.false_eq_true, ite_false] using returns_remaining left right lt ge eq

theorem target_bad (left right : FullVal) (nonNumeric : NonNumeric left ∨ NonNumeric right) :
    TracedStep.run targetStep 3 (initial 0 left right) = rejected := by
  have fault : targetStep (beforeAdd left right) = .done [.evExit badarith] (.exited badarith) := by
    have atAdd : target.fetch (beforeAdd left right).frame.point = some targetAdd := target_fetch 2
    rw [targetStep, LiftSsaExt.step_of_fetch ClosureCall.runtime target (beforeAdd left right) atAdd]
    have read : ([.param 5, .param 6] : List FullSsa.Operand).mapM
        (FullSsa.Operand.read (beforeAdd left right).frame.regs) = some [left, right] := rfl
    have moduleId : (beforeAdd left right).currentModule = 31 := rfl
    simp only [targetAdd, arithmeticRow, LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, read, moduleId,
      add_rejects (beforeAdd left right).process left right nonNumeric]
    simp [beforeAdd, initial, State.initial, State.atPc, State.withRegs, State.raise, unwind, TracedStep.prepend]
  rw [entry_prefix left right 1]
  simp only [TracedStep.run, fault, rejected]

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards
