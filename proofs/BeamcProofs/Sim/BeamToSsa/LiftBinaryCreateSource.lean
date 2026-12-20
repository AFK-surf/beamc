import BeamcProofs.Sim.BeamToSsa.LiftBinaryCreateFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryCreate

open Spec FullMachine BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

def linkage : Frontend.Linkage := ⟨atoms.val, fun _ _ _ => false, fun _ => none, fun _ => 0⟩

private theorem source_some (table : ssa.atoms.AtomTable) :
    (LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals).isSome = true := by
  with_unfolding_all rfl

def decoded (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals).get (source_some table)

theorem source_projected (table : ssa.atoms.AtomTable) :
    LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) :=
  (Option.some_get (source_some table)).symm

theorem source_entry (table : ssa.atoms.AtomTable) : (decoded table).1.tables.exports 31 32 3 = .function 2 := by
  have sp : (LiftGuard.projectSource linkage beamModule (ClosureCall.literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 3) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := linkage) (m := 31) (f := 32) (a := 3) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def modelSegments : List BinSegment := [.integer (.fromOperand 1) .big, .bits (.fromOperand 1)]

def sourceConstruct : FullBeam.Instr :=
  .exec (.bsCreateBin modelSegments) [.reg 0, .lit (.int 8), .reg 1, .reg 2] [0] (some 5)

private def referenceRows : Array FullBeam.Instr :=
  #[.jump 1, .raise .error (.lit (.atom atomFunctionClause)) (.lit .nil), .jump 3, sourceConstruct,
    .ret (.reg 0), .jump 6, .exec .move [.lit (.int (-1))] [0], .ret (.reg 0), .jump 9]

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

theorem source_site (table : ssa.atoms.AtomTable) :
    (decoded table).1.fetch ⟨31, 3⟩ = some (.reference sourceConstruct) :=
  (source_fetch table 3).trans (by with_unfolding_all rfl)

structure Inputs where
  integer : FullVal
  slice : FullVal
  width : FullVal

def Inputs.operands (v : Inputs) : List FullVal := [v.integer, .int 8, v.slice, v.width]

def Inputs.build (v : Inputs) : Option (List Bool) :=
  BinSegment.build ClosureCall.runtime.allAtom modelSegments v.operands

def joinedBits (integer : Int) (slice : BitSlice) (width : Nat) : List Bool :=
  (BitSlice.encodeInteger .big 8 integer).bits ++ slice.bits.take width

private theorem build_integer_inputs (integer : Int) (slice : BitSlice) (width : Int) :
    Inputs.build ⟨.int integer, .bitstring slice, .int width⟩ =
      (createWidth (.int width) 1).bind fun n =>
        (slice.extract 0 n).map fun part => (BitSlice.encodeInteger .big 8 integer).bits ++ part.bits := by
  have first : BinSegment.emit ClosureCall.runtime.allAtom (.integer (.fromOperand 1) .big)
      [.int integer, .int 8, .bitstring slice, .int width] =
      some (BitSlice.encodeInteger .big 8 integer, [.bitstring slice, .int width]) := rfl
  have second : BinSegment.emit ClosureCall.runtime.allAtom (.bits (.fromOperand 1))
      [.bitstring slice, .int width] =
      (createWidth (.int width) 1).bind fun n => (slice.extract 0 n).map fun part => (part, []) := by
    change (do
      let (size, rest) ← (createWidth (.int width) 1).map fun n => (some n, ([] : List FullVal))
      match size with
      | some n => (slice.extract 0 n).map (·, rest)
      | none => if slice.bits.length % 1 = 0 then some (slice, rest) else none) = _
    cases createWidth (.int width) 1 <;> rfl
  simp only [Inputs.build, Inputs.operands, modelSegments, BinSegment.build, first, second, bind, Option.bind]
  cases size : createWidth (.int width) 1 with
  | none => rfl
  | some n => cases part : slice.extract 0 n <;> simp [part, BinSegment.build]

private theorem width_fits (n : Nat) (small : (n : Int) ≤ fixMax) :
    createWidth (.int n) 1 = some n := by
  have withinWord : n < 9223372036854775808 := by
    unfold fixMax at small
    omega
  simp [createWidth, small, withinWord]

theorem build_success (integer : Int) (slice : BitSlice) (n : Nat)
    (small : (n : Int) ≤ fixMax) (enough : n ≤ slice.bits.length) :
    Inputs.build ⟨.int integer, .bitstring slice, .int n⟩ = some (joinedBits integer slice n) := by
  rw [build_integer_inputs, width_fits n small]
  simp [joinedBits, BitSlice.extract, enough]

theorem build_too_short (integer : Int) (slice : BitSlice) (n : Nat)
    (small : (n : Int) ≤ fixMax) (short : slice.bits.length < n) :
    Inputs.build ⟨.int integer, .bitstring slice, .int n⟩ = none := by
  rw [build_integer_inputs, width_fits n small]
  simp [BitSlice.extract, Nat.not_le.mpr short]

theorem build_negative (integer : Int) (slice : BitSlice) (n : Int) (negative : n < 0) :
    Inputs.build ⟨.int integer, .bitstring slice, .int n⟩ = none := by
  rw [build_integer_inputs]
  simp [createWidth, Int.not_le.mpr negative]

theorem build_integer_type (value : BitSlice) (slice width : FullVal) :
    Inputs.build ⟨.bitstring value, slice, width⟩ = none := rfl

theorem build_binary_type (integer invalid : Int) (n : FullVal) :
    Inputs.build ⟨.int integer, .int invalid, n⟩ = none := rfl

theorem build_width_type (integer : Int) (slice width : BitSlice) :
    Inputs.build ⟨.int integer, .bitstring slice, .bitstring width⟩ = none := rfl

theorem construction_eval (pcModule : Nat) (process : Process Unit) (v : Inputs) :
    Prim.eval ClosureCall.runtime pcModule process (.bsCreateBin modelSegments) v.operands =
      match v.build with
      | some bits => .values [.bitstring ⟨bits⟩] process
      | none => .failed (bsCreateBinFailure modelSegments v.operands) process := rfl

abbrev Step := State Unit → TracedStep (State Unit)

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

def initial (entry : Nat) (v : Inputs) : State Unit :=
  State.initial ⟨31, entry⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [v.integer, v.slice, v.width]

def returned (value : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evReturn value], some (.inl (.returned value)))

/-- A checkpoint records the selected register, with no pending exception or
intermediate event. A failed construction leaves its destination unwritten. -/
def At (step : Step) (fuel entry : Nat) (v : Inputs) (pc slot : Nat) (value : Option FullVal) : Prop :=
  ∃ s, TracedStep.run step fuel (initial entry v) = ([], some (.inr s)) ∧
    s.frame.point = ⟨31, pc⟩ ∧ s.frame.regs slot = value ∧ s.frame.caught = none

private def beforeConstruct (v : Inputs) : State Unit := (initial 2 v).atPc 3

private def afterConstruct (v : Inputs) (bits : List Bool) : State Unit :=
  let s := (beforeConstruct v).atPc 4
  s.withRegs (s.frame.regs.write 0 (.bitstring ⟨bits⟩))

private def afterFailure (v : Inputs) : State Unit := (beforeConstruct v).atPc 5

private theorem source_prefix (table : ssa.atoms.AtomTable) (v : Inputs) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 1) (initial 2 v) =
      TracedStep.run (sourceStep table) fuel (beforeConstruct v) := by
  have fetched : (decoded table).1.fetch (initial 2 v).frame.point = some (.reference (.jump 3)) :=
    (source_fetch table 2).trans (by with_unfolding_all rfl)
  have one := LiftGuard.source_fetch_reference ClosureCall.runtime (decoded table).1 (initial 2 v) fetched
  change sourceStep table (initial 2 v) = .next [] (beforeConstruct v) at one
  simp only [TracedStep.run, one, List.nil_append]

private theorem construction_step (table : ssa.atoms.AtomTable) (v : Inputs) (out : Option (List Bool))
    (built : v.build = out) :
    sourceStep table (beforeConstruct v) =
      match out with
      | some bits => .next [] (afterConstruct v bits)
      | none => .next [] (afterFailure v) := by
  have fetched : (decoded table).1.fetch (beforeConstruct v).frame.point = some (.reference sourceConstruct) :=
    source_site table
  rw [sourceStep, LiftGuard.source_fetch_reference ClosureCall.runtime (decoded table).1 (beforeConstruct v) fetched]
  have read : ([.reg 0, .lit (.int 8), .reg 1, .reg 2] : List FullBeam.Src).mapM
      (FullBeam.Src.read (beforeConstruct v).frame.regs) = some v.operands := rfl
  cases out <;> simp only [sourceConstruct, FullBeam.exec, read, construction_eval, built] <;> rfl

private theorem hit_return (table : ssa.atoms.AtomTable) (v : Inputs) (bits : List Bool) :
    sourceStep table (afterConstruct v bits) = .done [.evReturn (.bitstring ⟨bits⟩)] (.returned (.bitstring ⟨bits⟩)) := by
  have fetched : (decoded table).1.fetch (afterConstruct v bits).frame.point =
      some (.reference (.ret (.reg 0))) := (source_fetch table 4).trans (by with_unfolding_all rfl)
  rw [sourceStep, LiftGuard.source_fetch_reference ClosureCall.runtime (decoded table).1 (afterConstruct v bits) fetched]
  rfl

theorem source_hits (table : ssa.atoms.AtomTable) (v : Inputs) (bits : List Bool) (built : v.build = some bits) :
    At (sourceStep table) 2 2 v 4 0 (some (.bitstring ⟨bits⟩)) ∧
    TracedStep.run (sourceStep table) 3 (initial 2 v) = returned (.bitstring ⟨bits⟩) := by
  have step := construction_step table v (some bits) built
  constructor
  · exact ⟨afterConstruct v bits, (source_prefix table v 1).trans (by simp only [TracedStep.run, step, List.nil_append]), rfl, rfl, rfl⟩
  · rw [source_prefix table v 2]
    simp only [TracedStep.run, step, hit_return, List.nil_append]
    rfl

private theorem source_fail_return (table : ssa.atoms.AtomTable) (v : Inputs) :
    TracedStep.run (sourceStep table) 3 (afterFailure v) = returned (.int (-1)) := by
  have fetch (pc : Nat) (ins : FullBeam.Instr) (row : referenceRows[pc]? = some ins)
      (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
      (stack : List Continuation) (process : Process Unit) :
      sourceStep table ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
        FullBeam.exec ClosureCall.runtime (decoded table).1.tables ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ ins := by
    apply LiftGuard.source_fetch_reference
    simp only [source_fetch, sourceRows, Array.getElem?_map, row, Option.map_some]
  let s := afterFailure v
  let jumped := s.atPc 6
  let moved := (jumped.atPc 7).withRegs (jumped.frame.regs.write 0 (.int (-1)))
  have jumpStep : sourceStep table s = .next [] jumped := fetch 5 (.jump 6) rfl _ _ _ _ _
  have moveStep : sourceStep table jumped = .next [] moved := fetch 6 _ rfl _ _ _ _ _
  have retStep : sourceStep table moved = .done [.evReturn (.int (-1))] (.returned (.int (-1))) :=
    fetch 7 (.ret (.reg 0)) rfl _ _ _ _ _
  change TracedStep.run (sourceStep table) 3 s = _
  simp only [TracedStep.run, jumpStep, moveStep, retStep, List.nil_append]
  rfl

theorem source_rejects (table : ssa.atoms.AtomTable) (v : Inputs) (built : v.build = none) :
    At (sourceStep table) 2 2 v 5 0 (some v.integer) ∧
    TracedStep.run (sourceStep table) 5 (initial 2 v) = returned (.int (-1)) := by
  have step := construction_step table v none built
  constructor
  · exact ⟨afterFailure v, (source_prefix table v 1).trans (by simp only [TracedStep.run, step, List.nil_append]), rfl, rfl, rfl⟩
  · refine (source_prefix table v 4).trans ?_
    rw [show TracedStep.run (sourceStep table) 4 (beforeConstruct v) =
        TracedStep.run (sourceStep table) 3 (afterFailure v) from by
      rw [TracedStep.run, step]
      simp]
    exact source_fail_return table v

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryCreate
