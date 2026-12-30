import BeamcProofs.Sim.BeamToSsa.LiftBinaryHeaderSliceFixture
import BeamcProofs.Sim.BeamToSsa.LiftBinaryHeaderSliceResults
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryHeaderSlice

open Spec FullMachine BeamcCore.Opt BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

private theorem source_some (table : ssa.atoms.AtomTable) :
    (LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals).isSome = true := by
  with_unfolding_all rfl

def decoded (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals).get (source_some table)

theorem source_projected (table : ssa.atoms.AtomTable) :
    LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) :=
  (Option.some_get (source_some table)).symm

theorem source_entry (table : ssa.atoms.AtomTable) : (decoded table).1.tables.exports 31 32 2 = .function 2 := by
  have sp : (LiftGuard.projectSource ClosureCall.linkage beamModule (ClosureCall.literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 2) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := ClosureCall.linkage) (m := 31) (f := 32) (a := 2) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def sourceStart : FullBeam.Instr := .exec .bsStartMatch [.reg 0] [2] (some 10)
def sourceHeader : FullBeam.Instr := .exec (.bsGetInteger 1 .big false) [.reg 2, .lit (.int 8)] [3] (some 10)
def sourceSkip : FullBeam.Instr := .exec (.bsSkip 1) [.reg 2, .lit (.int 3)] [] (some 10)
def sourcePayload : FullBeam.Instr := .exec (.bsGetBinary 8) [.reg 2, .reg 1] [4] (some 10)
def sourceTail : FullBeam.Instr := .exec (.bsEnsure 0 none) [.reg 2] [] (some 10)

private def referenceRows : Array FullBeam.Instr :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  let ret := FullBeam.Instr.ret (.reg 0)
  #[.jump 1, info, .jump 3, sourceStart, sourceHeader, sourceSkip, sourcePayload, sourceTail,
    .exec .makeTuple [.reg 3, .reg 4] [0], ret, .jump 11, .exec .move [.lit (.int (-1))] [0], ret, .jump 14]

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
    (decoded table).1.fetch ⟨31, 4⟩ = some (.reference sourceHeader) ∧
    (decoded table).1.fetch ⟨31, 5⟩ = some (.reference sourceSkip) ∧
    (decoded table).1.fetch ⟨31, 6⟩ = some (.reference sourcePayload) ∧
    (decoded table).1.fetch ⟨31, 7⟩ = some (.reference sourceTail) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [source_fetch]
  all_goals with_unfolding_all rfl

abbrev Step := State Unit → TracedStep (State Unit)

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

def initial (entry : Nat) (input size : FullVal) : State Unit :=
  State.initial ⟨31, entry⟩ (processAt 10) [input, size]

def returned (value : FullVal) : Trace × Option (Final ⊕ State Unit) :=
  ([.evReturn value], some (.inl (.returned value)))

/-- Observe the cursor, unchanged input and extracted header before reading the payload. -/
def AtPayload (step : Step) (fuel pc inputSlot headerSlot : Nat) (start : State Unit) (bits : BitSlice) : Prop :=
  ∃ state, TracedStep.run step fuel start = ([], some (.inr state)) ∧
    state.frame.point = ⟨31, pc⟩ ∧ state.process.heap = #[⟨bits, 11⟩] ∧
    state.frame.regs inputSlot = some (.bitstring bits) ∧ state.frame.regs headerSlot = some (header bits)

private def sourceTables (table : ssa.atoms.AtomTable) : FullBeam.Program := (decoded table).1.tables

section
attribute [local cbv_opaque] sourceStep sourceTables Prim.eval ClosureCall.runtime atCursor
  header payload payloadWidth payloadEnd startOutcome List.length Nat.sub Nat.beq
attribute [local cbv_eval] eval_start start_bitstring eval_header eval_skip eval_payload eval_tail eval_move eval_tuple cursor_replace cursor_reds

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

private def afterStart (bits : BitSlice) (size : FullVal) : State Unit :=
  let state := (initial 2 (.bitstring bits) size).atPc 4
  { (state.withRegs (state.frame.regs.write 2 (.matchCtx 0))) with process := atCursor state.process bits 0 }

private def afterHeader (bits : BitSlice) (size : FullVal) : State Unit :=
  let state := (afterStart bits size).atPc 5
  { (state.withRegs (state.frame.regs.write 3 (header bits))) with process := atCursor (processAt 10) bits 8 }

private def afterPadding (bits : BitSlice) (size : FullVal) : State Unit :=
  let state := (afterHeader bits size).atPc 6
  { state with process := atCursor (processAt 10) bits 11 }

private theorem start_prefix (table : ssa.atoms.AtomTable) (bits : BitSlice) (size : FullVal) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 2) (initial 2 (.bitstring bits) size) =
      TracedStep.run (sourceStep table) fuel (afterStart bits size) := by
  conv_lhs => cbv
  conv_rhs => cbv

private theorem header_prefix (table : ssa.atoms.AtomTable) (bits : BitSlice) (size : FullVal)
    (enough : 8 ≤ bits.bits.length) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 3) (initial 2 (.bitstring bits) size) =
      TracedStep.run (sourceStep table) fuel (afterHeader bits size) := by
  refine (start_prefix table bits size (fuel + 1)).trans ?_
  conv_lhs => cbv
  simp only [enough, ite_true]
  conv_lhs => cbv
  conv_rhs => cbv

private theorem pad_prefix (table : ssa.atoms.AtomTable) (bits : BitSlice) (size : FullVal)
    (enough : 11 ≤ bits.bits.length) (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 4) (initial 2 (.bitstring bits) size) =
      TracedStep.run (sourceStep table) fuel (afterPadding bits size) := by
  refine (header_prefix table bits size (by omega) (fuel + 1)).trans ?_
  conv_lhs => cbv
  simp only [enough, ite_true]
  conv_lhs => cbv
  conv_rhs => cbv

theorem source_padding (table : ssa.atoms.AtomTable) (bits : BitSlice) (size : FullVal)
    (enough : 11 ≤ bits.bits.length) :
    AtPayload (sourceStep table) 4 6 0 3 (initial 2 (.bitstring bits) size) bits :=
  ⟨afterPadding bits size, pad_prefix table bits size enough 0, rfl, rfl, rfl, rfl⟩

private theorem source_bits (table : ssa.atoms.AtomTable) (bits : BitSlice) (size : FullVal) :
    TracedStep.run (sourceStep table) 10 (initial 2 (.bitstring bits) size) =
      returned (expected (.bitstring bits) size) := by
  by_cases prefixFits : 11 ≤ bits.bits.length
  · rw [pad_prefix table bits size prefixFits 6]
    by_cases fullPayload : payloadWidth bits size = some (bits.bits.length - 11)
    · have within : 11 + (bits.bits.length - 11) ≤ bits.bits.length := by omega
      have done : Nat.sub bits.bits.length (payloadEnd (Nat.sub bits.bits.length 11)) = 0 := by
        change bits.bits.length - (11 + (bits.bits.length - 11)) = 0
        omega
      conv_lhs => cbv
      simp only [fullPayload, within, ite_true]
      conv_lhs => cbv
      simp only [done, ite_true]
      conv_lhs => cbv
      simp only [expected, prefixFits, fullPayload, and_self, ite_true, payload_exact, acceptedValue, returned]
    · cases width : payloadWidth bits size with
      | none =>
        conv_lhs => cbv
        simp only [width]
        conv_lhs => cbv
        simp only [expected, prefixFits, fullPayload, and_false, ite_false, returned, rejectedValue]
      | some n =>
        by_cases within : 11 + n ≤ bits.bits.length
        · have tail : Nat.sub bits.bits.length (payloadEnd n) ≠ 0 := by
            change bits.bits.length - (11 + n) ≠ 0
            intro zero
            apply fullPayload
            rw [width]
            congr 1
            omega
          conv_lhs => cbv
          simp only [width, within, ite_true]
          conv_lhs => cbv
          simp only [tail, ite_false]
          conv_lhs => cbv
          simp only [expected, prefixFits, fullPayload, and_false, ite_false, returned, rejectedValue]
        · conv_lhs => cbv
          simp only [width, within, ite_false]
          conv_lhs => cbv
          simp only [expected, prefixFits, fullPayload, and_false, ite_false, returned, rejectedValue]
  · by_cases hasHeader : 8 ≤ bits.bits.length
    · rw [header_prefix table bits size hasHeader 7]
      conv_lhs => cbv
      simp only [prefixFits, ite_false]
      conv_lhs => cbv
      simp only [expected, prefixFits, false_and, ite_false, returned, rejectedValue]
    · rw [start_prefix table bits size 8]
      conv_lhs => cbv
      simp only [hasHeader, ite_false]
      conv_lhs => cbv
      simp only [expected, prefixFits, false_and, ite_false, returned, rejectedValue]

private theorem source_nonbit (table : ssa.atoms.AtomTable) (input size : FullVal) (nonbit : isBitstring input = false) :
    TracedStep.run (sourceStep table) 10 (initial 2 input size) = returned (expected input size) := by
  conv_lhs => cbv
  simp only [start_reject _ _ nonbit]
  conv_lhs => cbv
  rw [expected_nonbit input size nonbit]
  with_unfolding_all rfl

theorem source_run (table : ssa.atoms.AtomTable) (input size : FullVal) :
    TracedStep.run (sourceStep table) 10 (initial 2 input size) = returned (expected input size) := by
  cases input
  case bitstring bits => exact source_bits table bits size
  all_goals exact source_nonbit table _ size rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryHeaderSlice
