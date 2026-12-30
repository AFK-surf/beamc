import BeamcProofs.Sim.BeamToSsa.LiftBinaryMatchFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryMatch

open Spec FullMachine BeamcCore.Opt BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

def linkage : Frontend.Linkage := ⟨atoms.val, ClosureCall.linkage.builtin, fun _ => none, fun _ => 0⟩

private theorem source_some (table : ssa.atoms.AtomTable) :
    (LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals).isSome = true := by
  with_unfolding_all rfl

def decoded (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals).get
    (source_some table)

theorem source_projected (table : ssa.atoms.AtomTable) :
    LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) :=
  (Option.some_get (source_some table)).symm

theorem source_entry (table : ssa.atoms.AtomTable) : (decoded table).1.tables.exports 31 32 1 = .function 2 := by
  have sp : (LiftGuard.projectSource linkage beamModule (ClosureCall.literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 1) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := linkage) (m := 31) (f := 32) (a := 1) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def sourceStart : FullBeam.Instr := .exec .bsStartMatch [.reg 0] [0] (some 9)
def sourceEnsure : FullBeam.Instr := .exec (.bsEnsure 8 (some 1)) [.reg 2048] [] (some 12)
def sourceSeek : FullBeam.Instr := .exec .bsSetPosition [.reg 0, .lit (.int 8)] []
def sourceTail : FullBeam.Instr := .exec .bsGetTail [.reg 0] [0]

private def referenceRows : Array FullBeam.Instr :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  let ret := FullBeam.Instr.ret (.reg 0)
  #[.jump 1, info, .jump 3, sourceStart,
    .exec .move [.reg 0] [2048], sourceEnsure, sourceSeek, sourceTail,
    ret, .jump 10, .exec .move [.lit (.int (-1))] [0], ret,
    .jump 13, .exec .move [.lit (.int (-2))] [0], ret, .jump 16]

private def sourceRows : Array LiftGuard.SourceInstruction := referenceRows.map .reference

private def sourceCode : LiftGuard.SourceProgram → Array LiftGuard.SourceInstruction
  | .reference p => (p.code 31).map .reference
  | .extended _ code => code 31

private theorem projected_rows (table : ssa.atoms.AtomTable) : sourceCode (decoded table).1 = sourceRows := by
  with_unfolding_all rfl

private theorem source_fetch (table : ssa.atoms.AtomTable) (pc : Nat) :
    (decoded table).1.fetch ⟨31, pc⟩ = sourceRows[pc]? := by
  rw [← projected_rows table]
  generalize (decoded table).1 = p
  cases p <;> simp [LiftGuard.SourceProgram.fetch, sourceCode]

theorem source_sites (table : ssa.atoms.AtomTable) :
    (decoded table).1.fetch ⟨31, 3⟩ = some (.reference sourceStart) ∧
    (decoded table).1.fetch ⟨31, 5⟩ = some (.reference sourceEnsure) ∧
    (decoded table).1.fetch ⟨31, 6⟩ = some (.reference sourceSeek) ∧
    (decoded table).1.fetch ⟨31, 7⟩ = some (.reference sourceTail) :=
  by
    with_unfolding_all
      exact ⟨source_fetch table 3, source_fetch table 5, source_fetch table 6, source_fetch table 7⟩

def prefixed (tail : BitSlice) : BitSlice := ⟨[true, false, true, false, false, true, false, true] ++ tail.bits⟩

inductive Short where
  | empty
  | sevenBits

def Short.bits : Short → BitSlice
  | .empty => ⟨[]⟩
  | .sevenBits => ⟨[true, false, true, false, false, true, false]⟩

abbrev Step := State Unit → TracedStep (State Unit)

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

def initial (entry : Nat) (value : FullVal) : State Unit :=
  State.initial ⟨31, entry⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [value]

def returned (value : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evReturn value], some (.inl (.returned value)))

/-- A machine checkpoint records the match context heap and the value in
each selected register. Both failure cases produce no intermediate event. -/
def At (step : Step) (fuel entry : Nat) (value : FullVal) (pc : Nat)
    (heap : Array MatchCtx) (slots : List (Nat × Option FullVal)) : Prop :=
  ∃ s, TracedStep.run step fuel (initial entry value) = ([], some (.inr s)) ∧
    s.frame.point = ⟨31, pc⟩ ∧ s.process.heap = heap ∧
    slots.map (fun row => s.frame.regs row.1) = slots.map Prod.snd

private def sourceTables (table : ssa.atoms.AtomTable) : FullBeam.Program := (decoded table).1.tables

section
attribute [local cbv_opaque] sourceStep sourceTables

@[local cbv_eval] private theorem step_at_module (table : ssa.atoms.AtomTable)
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    sourceStep table ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
    match referenceRows[pc]? with
    | none => .stuck
    | some ins => FullBeam.exec ClosureCall.runtime (sourceTables table) ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ ins := by
  have fetch := source_fetch table pc
  simp only [sourceRows, Array.getElem?_map] at fetch
  cases row : referenceRows[pc]? with
  | some ins =>
    rw [row] at fetch
    exact LiftGuard.source_fetch_reference ClosureCall.runtime (decoded table).1 _ fetch
  | none =>
    rw [row] at fetch
    change (decoded table).1.fetch ⟨31, pc⟩ = none at fetch
    unfold sourceStep
    generalize (decoded table).1 = program at fetch ⊢
    cases program with
    | reference tables =>
      have absent : (tables.code 31)[pc]? = none := Option.map_eq_none_iff.mp fetch
      simp only [LiftGuard.sourceStep, FullBeam.step, State.currentModule, absent]
    | extended tables code =>
      change (code 31)[pc]? = none at fetch
      simp only [LiftGuard.sourceStep, State.currentModule, fetch]

attribute [local cbv_opaque] Nat.mod
@[local cbv_eval] private theorem mod_one (n : Nat) : Nat.mod n 1 = 0 := Nat.mod_one n

private theorem entry_prefix (table : ssa.atoms.AtomTable) (value : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 1) (initial 2 value) =
      TracedStep.run (sourceStep table) fuel ((initial 2 value).atPc 3) := by
  conv_lhs => cbv
  conv_rhs => cbv

private def beforeEnsure (bits : BitSlice) : State Unit :=
  let s := (initial 2 (.bitstring bits)).atPc 5
  let regs := (s.frame.regs.write 0 (.matchCtx 0)).write 2048 (.matchCtx 0)
  { s.withRegs regs with process := { s.process with heap := #[⟨bits, 0⟩] } }

private theorem start_prefix (table : ssa.atoms.AtomTable) (bits : BitSlice) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 3) (initial 2 (.bitstring bits)) =
      TracedStep.run (sourceStep table) fuel (beforeEnsure bits) := by
  refine (entry_prefix table _ (fuel + 2)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

private def afterSeek (tail : BitSlice) : State Unit :=
  let s := (beforeEnsure (prefixed tail)).atPc 7
  { s with process := { s.process with heap := #[⟨prefixed tail, 8⟩] } }

private theorem seek_prefix (table : ssa.atoms.AtomTable) (tail : BitSlice) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 5) (initial 2 (.bitstring (prefixed tail))) =
      TracedStep.run (sourceStep table) fuel (afterSeek tail) := by
  refine (start_prefix table _ (fuel + 2)).trans ?_
  conv_lhs => cbv
  simp only [mod_one]
  conv_lhs => cbv
  conv_rhs => cbv

theorem source_hit (table : ssa.atoms.AtomTable) (tail : BitSlice) :
    At (sourceStep table) 3 2 (.bitstring (prefixed tail)) 5 #[⟨prefixed tail, 0⟩] [(0, some (.matchCtx 0))] ∧
    At (sourceStep table) 5 2 (.bitstring (prefixed tail)) 7 #[⟨prefixed tail, 8⟩] [(0, some (.matchCtx 0))] ∧
    TracedStep.run (sourceStep table) 7 (initial 2 (.bitstring (prefixed tail))) = returned (.bitstring tail) := by
  refine ⟨⟨_, start_prefix table _ 0, rfl, rfl, rfl⟩, ⟨_, seek_prefix table tail 0, rfl, rfl, rfl⟩,
    (seek_prefix table tail 2).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem short_prefix (table : ssa.atoms.AtomTable) (short : Short) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 4) (initial 2 (.bitstring short.bits)) =
      TracedStep.run (sourceStep table) fuel ((beforeEnsure short.bits).atPc 12) := by
  refine (start_prefix table _ (fuel + 1)).trans ?_
  cases short
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv

theorem source_short (table : ssa.atoms.AtomTable) (short : Short) :
    At (sourceStep table) 4 2 (.bitstring short.bits) 12 #[⟨short.bits, 0⟩] [(0, some (.matchCtx 0))] ∧
    TracedStep.run (sourceStep table) 7 (initial 2 (.bitstring short.bits)) = returned (.int (-2)) := by
  refine ⟨⟨_, short_prefix table short 0, rfl, rfl, rfl⟩, (short_prefix table short 3).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem nonbit_prefix (table : ssa.atoms.AtomTable) (value : Int) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 2) (initial 2 (.int value)) =
      TracedStep.run (sourceStep table) fuel ((initial 2 (.int value)).atPc 9) := by
  refine (entry_prefix table _ (fuel + 1)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

theorem source_nonbit (table : ssa.atoms.AtomTable) (value : Int) :
    At (sourceStep table) 2 2 (.int value) 9 #[] [(0, some (.int value))] ∧
    TracedStep.run (sourceStep table) 5 (initial 2 (.int value)) = returned (.int (-1)) := by
  refine ⟨⟨_, nonbit_prefix table value 0, rfl, rfl, rfl⟩, (nonbit_prefix table value 3).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryMatch
