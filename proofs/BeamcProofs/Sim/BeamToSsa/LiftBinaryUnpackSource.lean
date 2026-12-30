import BeamcProofs.Sim.BeamToSsa.LiftBinaryUnpackFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryUnpack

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

def sourceStart : FullBeam.Instr := .exec .bsStartMatch [.reg 0] [0] (some 11)
def sourceEnsure : FullBeam.Instr := .exec (.bsEnsure 32 (some 1)) [.reg 2048] [] (some 14)
def sourceBig : FullBeam.Instr := .exec (.bsGetInteger 1 .big false) [.reg 2048, .lit (.int 16)] [1]
def sourceLittle : FullBeam.Instr := .exec (.bsGetInteger 1 .little false) [.reg 2048, .lit (.int 16)] [2]
def sourceTail : FullBeam.Instr := .exec (.bsEnsure 0 none) [.reg 0] [] (some 17)

private def referenceRows : Array FullBeam.Instr :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  let ret := FullBeam.Instr.ret (.reg 0)
  let failure := fun n => FullBeam.Instr.exec .move [.lit (.int n)] [0]
  #[.jump 1, info, .jump 3, sourceStart, .exec .move [.reg 0] [2048],
    sourceEnsure, sourceBig, sourceLittle, sourceTail, .exec .makeTuple [.reg 1, .reg 2] [0], ret,
    .jump 12, failure (-1), ret, .jump 15, failure (-2), ret, .jump 18, failure (-3), ret, .jump 21]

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
    (decoded table).1.fetch ⟨31, 6⟩ = some (.reference sourceBig) ∧
    (decoded table).1.fetch ⟨31, 7⟩ = some (.reference sourceLittle) ∧
    (decoded table).1.fetch ⟨31, 8⟩ = some (.reference sourceTail) :=
  by
    with_unfolding_all
      exact ⟨source_fetch table 3, source_fetch table 5, source_fetch table 6, source_fetch table 7, source_fetch table 8⟩

def packet : BitSlice := .ofBytes [0x12, 0x34, 0x56, 0x78]

def trailingPacket : BitSlice := ⟨packet.bits ++ [true]⟩

def shortPacket : BitSlice := ⟨packet.bits.take 31⟩

def firstField : FullVal := .int 0x1234
def secondField : FullVal := .int 0x7856
def fieldsValue : FullVal := .tuple [firstField, secondField]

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

private def afterStart (bits : BitSlice) (pc : Nat) : State Unit :=
  let s := (initial 2 (.bitstring bits)).atPc pc
  { (s.withRegs ((s.frame.regs.write 0 (.matchCtx 0)).write 2048 (.matchCtx 0))) with
    process := { s.process with heap := #[⟨bits, 0⟩] } }

private def afterReads (bits : BitSlice) : State Unit :=
  let s := afterStart bits 8
  { (s.withRegs ((s.frame.regs.write 1 firstField).write 2 secondField)) with
    process := { s.process with heap := #[⟨bits, 32⟩] } }

private def unpackedSlots : List (Nat × Option FullVal) :=
  [(1, some firstField), (2, some secondField)]

private theorem hit_prefix (table : ssa.atoms.AtomTable) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 6) (initial 2 (.bitstring packet)) =
      TracedStep.run (sourceStep table) fuel (afterReads packet) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

theorem source_hit (table : ssa.atoms.AtomTable) :
    At (sourceStep table) 6 2 (.bitstring packet) 8 #[⟨packet, 32⟩] unpackedSlots ∧
    TracedStep.run (sourceStep table) 9 (initial 2 (.bitstring packet)) = returned fieldsValue :=
  ⟨⟨_, hit_prefix table 0, rfl, rfl, rfl⟩, (hit_prefix table 3).trans (by
    conv_lhs => cbv
    with_unfolding_all rfl)⟩

private theorem trailing_prefix (table : ssa.atoms.AtomTable) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 6) (initial 2 (.bitstring trailingPacket)) =
      TracedStep.run (sourceStep table) fuel (afterReads trailingPacket) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

theorem source_trailing (table : ssa.atoms.AtomTable) :
    At (sourceStep table) 6 2 (.bitstring trailingPacket) 8 #[⟨trailingPacket, 32⟩] unpackedSlots ∧
    TracedStep.run (sourceStep table) 10 (initial 2 (.bitstring trailingPacket)) = returned (.int (-3)) :=
  ⟨⟨_, trailing_prefix table 0, rfl, rfl, rfl⟩, (trailing_prefix table 4).trans (by
    conv_lhs => cbv
    with_unfolding_all rfl)⟩

private theorem short_prefix (table : ssa.atoms.AtomTable) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 4) (initial 2 (.bitstring shortPacket)) =
      TracedStep.run (sourceStep table) fuel (afterStart shortPacket 14) := by
  conv_lhs => cbv
  conv_rhs => cbv

theorem source_short (table : ssa.atoms.AtomTable) :
    At (sourceStep table) 4 2 (.bitstring shortPacket) 14 #[⟨shortPacket, 0⟩] [(1, none), (2, none)] ∧
    TracedStep.run (sourceStep table) 7 (initial 2 (.bitstring shortPacket)) = returned (.int (-2)) :=
  ⟨⟨_, short_prefix table 0, rfl, rfl, rfl⟩, (short_prefix table 3).trans (by
    conv_lhs => cbv
    with_unfolding_all rfl)⟩

private theorem nonbit_prefix (table : ssa.atoms.AtomTable) (value : Int) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 2) (initial 2 (.int value)) =
      TracedStep.run (sourceStep table) fuel ((initial 2 (.int value)).atPc 11) := by
  conv_lhs => cbv
  conv_rhs => cbv

theorem source_nonbit (table : ssa.atoms.AtomTable) (value : Int) :
    At (sourceStep table) 2 2 (.int value) 11 #[] [(1, none), (2, none)] ∧
    TracedStep.run (sourceStep table) 5 (initial 2 (.int value)) = returned (.int (-1)) :=
  ⟨⟨_, nonbit_prefix table value 0, rfl, rfl, rfl⟩, (nonbit_prefix table value 3).trans (by
    conv_lhs => cbv
    with_unfolding_all rfl)⟩

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryUnpack
