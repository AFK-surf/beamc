import BeamcProofs.Sim.BeamToSsa.LiftBinaryUnpackSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryUnpack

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

def targetStart : LiftSsaExt.Block := .reference (.prim ⟨.bsStartMatch, [.param 3], [4], some 11⟩)
def targetEnsure : LiftSsaExt.Block := .reference (.prim ⟨.bsEnsureAtLeast 32 1 false, [.param 5], [5], none⟩)
def targetBig : LiftSsaExt.Block :=
  .reference (.prim ⟨.bsGetInteger 1 .big false, [.param 5, .param 7], [7], none⟩)
def targetLittle : LiftSsaExt.Block :=
  .reference (.prim ⟨.bsGetInteger 1 .little false, [.param 5, .param 9], [9], none⟩)
def targetTail : LiftSsaExt.Block := .primitive (.bsTestTail 0) [.param 5] [10] none

private def jumpRow (edge : FullSsa.Edge) : LiftSsaExt.Block :=
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

private def constantRow (slot : Nat) (value : Int) : LiftSsaExt.Block :=
  .reference (.prim ⟨.move, [.constant (.int value)], [slot], none⟩)

private def returnRow (slot : Nat) : LiftSsaExt.Block := .reference (.control (.retMany [.param slot]))

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), jumpRow ⟨2, [(2, .param 1)]⟩,
    targetStart, targetEnsure, .reference (.control (.condBr (.param 6) ⟨12, []⟩ ⟨7, []⟩)),
    constantRow 12 (-1), returnRow 13, constantRow 13 (-2), returnRow 14, constantRow 14 (-3), returnRow 15,
    jumpRow ⟨5, []⟩, constantRow 6 16, targetBig, constantRow 8 16, targetLittle, targetTail,
    .reference (.control (.condBr (.param 11) ⟨18, []⟩ ⟨9, []⟩)),
    .reference (.prim ⟨.makeTuple, [.param 8, .param 10], [11], none⟩), returnRow 12]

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
    target.fetch ⟨31, 2⟩ = some targetStart ∧
    target.fetch ⟨31, 3⟩ = some targetEnsure ∧
    target.fetch ⟨31, 13⟩ = some targetBig ∧
    target.fetch ⟨31, 15⟩ = some targetLittle ∧
    target.fetch ⟨31, 16⟩ = some targetTail :=
  ⟨target_fetch 2, target_fetch 3, target_fetch 13, target_fetch 15, target_fetch 16⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

section
attribute [local cbv_opaque] targetStep target Nat.mod
@[local cbv_eval] private theorem mod_one (n : Nat) : Nat.mod n 1 = 0 := Nat.mod_one n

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

private def beforeStart (value : FullVal) : State Unit :=
  let s := (initial 0 value).atPc 2
  { (s.withRegs (s.frame.regs.write 2 value)) with process := { s.process with reds := 9 } }

private def afterLength (bits : BitSlice) (passed : Bool) (pc : Nat) : State Unit :=
  let s := (beforeStart (.bitstring bits)).atPc pc
  { (s.withRegs ((s.frame.regs.write 4 (.matchCtx 0)).write 5 (.bool passed))) with
    process := { s.process with heap := #[⟨bits, 0⟩] } }

private def afterReads (bits : BitSlice) : State Unit :=
  let s := afterLength bits true 16
  let regs := (((s.frame.regs.write 6 (.int 16)).write 7 firstField).write 8 (.int 16)).write 9 secondField
  { (s.withRegs regs) with process := { s.process with heap := #[⟨bits, 32⟩] } }

private def unpackedSlots : List (Nat × Option FullVal) :=
  [(7, some firstField), (9, some secondField)]

private theorem hit_prefix (fuel : Nat) :
    TracedStep.run targetStep (fuel + 9) (initial 0 (.bitstring packet)) =
      TracedStep.run targetStep fuel (afterReads packet) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

theorem target_hit :
    At targetStep 9 0 (.bitstring packet) 16 #[⟨packet, 32⟩] unpackedSlots ∧
    TracedStep.run targetStep 13 (initial 0 (.bitstring packet)) = returned fieldsValue :=
  ⟨⟨_, hit_prefix 0, rfl, rfl, rfl⟩, (hit_prefix 4).trans (by
    conv_lhs => cbv
    with_unfolding_all rfl)⟩

private theorem trailing_prefix (fuel : Nat) :
    TracedStep.run targetStep (fuel + 9) (initial 0 (.bitstring trailingPacket)) =
      TracedStep.run targetStep fuel (afterReads trailingPacket) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

theorem target_trailing :
    At targetStep 9 0 (.bitstring trailingPacket) 16 #[⟨trailingPacket, 32⟩] unpackedSlots ∧
    TracedStep.run targetStep 13 (initial 0 (.bitstring trailingPacket)) = returned (.int (-3)) :=
  ⟨⟨_, trailing_prefix 0, rfl, rfl, rfl⟩, (trailing_prefix 4).trans (by
    conv_lhs => cbv
    with_unfolding_all rfl)⟩

private theorem short_prefix (fuel : Nat) :
    TracedStep.run targetStep (fuel + 5) (initial 0 (.bitstring shortPacket)) =
      TracedStep.run targetStep fuel (afterLength shortPacket false 7) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

theorem target_short :
    At targetStep 5 0 (.bitstring shortPacket) 7 #[⟨shortPacket, 0⟩] [(7, none), (9, none)] ∧
    TracedStep.run targetStep 7 (initial 0 (.bitstring shortPacket)) = returned (.int (-2)) :=
  ⟨⟨_, short_prefix 0, rfl, rfl, rfl⟩, (short_prefix 2).trans (by
    conv_lhs => cbv
    with_unfolding_all rfl)⟩

private theorem nonbit_prefix (value : Int) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 3) (initial 0 (.int value)) =
      TracedStep.run targetStep fuel ((beforeStart (.int value)).atPc 11) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

theorem target_nonbit (value : Int) :
    At targetStep 3 0 (.int value) 11 #[] [(7, none), (9, none)] ∧
    TracedStep.run targetStep 6 (initial 0 (.int value)) = returned (.int (-1)) :=
  ⟨⟨_, nonbit_prefix value 0, rfl, rfl, rfl⟩, (nonbit_prefix value 3).trans (by
    conv_lhs => cbv
    with_unfolding_all rfl)⟩

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryUnpack
