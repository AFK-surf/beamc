import BeamcProofs.Top.LiftFamilyWiring
import BeamcProofs.Top.LiftOpcodeStops

/-! # The stop cases of `arith` and `binary` (G5)

* `arith_family_stops`: `FamilyStops .arith`;
* `binary_family_stops`: `FamilyStops .binary`.

The opcodes that can end a run have their stop from their site (`OpcodeRuns.stops`), except the float
instructions (F3), `set_tuple_element` (F4) and the UTF and float reads (F5), which have stop theorems of their own.
-/

namespace BeamcProofs.Top.LiftFamilyStops

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftOpcodeStops
open BeamcProofs.Top.LiftFamilyWiring

set_option maxHeartbeats 2000000

/-- The float instructions (F3) stop as their source does. -/
theorem float_stops {op : Nat} (float : 96 ≤ op ∧ op ≤ 102) : OpcodeStops .arith op := by
  intro World runtime core _ real lifted folded entry s t instruction p family noNext
  exact LiftFloatFamilySites.float_family_stops_inv runtime core real lifted folded p.setting
    p.shape.toPlainBytecode s t instruction
    (LiftCleanEntry.caughtInv_reachableDrain p.setting p.clean p.reached) p.fetched (float_source float p family)
    p.agree p.notStuck noNext

/-- `set_tuple_element` (F4, 67) stops as its source does. -/
theorem tuple_set_stops : OpcodeStops .arith 67 := by
  intro World runtime core _ real lifted folded entry s t instruction p family noNext
  obtain ⟨index, a, w, fl, rfl⟩ := tuple_set_source p family
  exact LiftTupleSetFamily.tuple_set_stops_inv runtime core real lifted folded p.setting p.shape.toPlainBytecode
    s t (LiftCleanEntry.caughtInv_reachableDrain p.setting p.clean p.reached) p.fetched p.agree p.notStuck noNext

/-- The UTF and float reads (F5) stop as their source does. -/
theorem bit_stops {op : Nat} (bit : op = 118 ∨ (138 ≤ op ∧ op ≤ 143)) : OpcodeStops .binary op := by
  intro World runtime core _ real lifted folded entry s t instruction p family noNext
  exact LiftBitFamilySites.bit_family_stops_inv runtime core real lifted folded p.setting
    { toPlainBytecode := p.shape.toPlainBytecode, tries := p.shape.tries } s t instruction
    (LiftCleanEntry.caughtInv_reachableDrain p.setting p.clean p.reached) p.fetched (bit_source bit p family) p.agree
    p.notStuck noNext

/-- **`FamilyStops .arith`.** -/
theorem arith_family_stops : FamilyStops .arith := by
  apply arith_stops_of_opcodes
  intro op inside
  simp only [arithOpcodes, arithReferenceOpcodes, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at inside
  by_cases compared : 39 ≤ op ∧ op ≤ 44
  · exact OpcodeRuns.stops (op := op) (LiftTestOpcodes.comparison_opcodes compared) (.inl rfl)
  by_cases float : 96 ≤ op ∧ op ≤ 102
  · exact float_stops float
  by_cases unary : op = 45 ∨ op = 47 ∨ op = 49 ∨ op = 50 ∨ op = 51 ∨ op = 53 ∨ op = 55 ∨ op = 77 ∨ op = 114 ∨
      op = 129 ∨ op = 186
  · exact OpcodeRuns.stops (op := op) (LiftTestOpcodes.unary_test_opcodes unary) (.inl rfl)
  by_cases quiet : op = 17 ∨ op = 48 ∨ op = 52 ∨ op = 56 ∨ op = 57 ∨ op = 58 ∨ op = 64 ∨ op = 65 ∨ op = 66 ∨
      op = 69 ∨ op = 133 ∨ op = 162 ∨ op = 163 ∨ op = 164 ∨ op = 169 ∨ op = 182
  · exact quiet_opcodes quiet
  have others : op = 11 ∨ op = 125 ∨ op = 46 ∨ op = 67 ∨ op = 115 ∨ op = 159 ∨ op = 187 ∨ op = 190 := by omega
  rcases others with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OpcodeRuns.stops (op := 11) (LiftArithmeticEdge.arithmetic_opcode false) (.inl rfl)
  · exact OpcodeRuns.stops (op := 125) (LiftArithmeticEdge.arithmetic_opcode true) (.inl rfl)
  · exact LiftTestOpcodes.float_test_opcode.stops (.inl rfl)
  · exact tuple_set_stops
  · exact LiftTestOpcodes.function_arity_opcode.stops (.inl rfl)
  · exact LiftTestOpcodes.tagged_tuple_opcode.stops (.inl rfl)
  · exact LiftTestOpcodes.native_record_opcode.stops (.inl rfl)
  · exact LiftTestOpcodes.record_accessible_opcode.stops (.inl rfl)

/-- **`FamilyStops .binary`**, given that a size call the type analysis marks total returns (10, 124). -/
theorem binary_stops_from_totals (totals : ∀ gc, LiftBitSizeSite.TotalSizeReturns gc) : FamilyStops .binary := by
  refine binary_stops_of_opcodes (fun op inside => ?_)
  by_cases bit : op = 118 ∨ (138 ≤ op ∧ op ≤ 143)
  · exact bit_stops bit
  simp only [binaryOpcodes, List.mem_cons, List.not_mem_nil, or_false] at inside
  have others : op = 10 ∨ op = 124 ∨ op = 117 ∨ op = 119 ∨ op = 120 ∨ op = 121 ∨ op = 131 ∨ op = 132 ∨ op = 165 ∨
      op = 166 ∨ op = 167 ∨ op = 168 ∨ op = 170 ∨ op = 177 := by omega
  rcases others with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OpcodeRuns.stops (op := 10) (LiftBitSizeSite.size_opcode false (totals false)) (.inr (.inl rfl))
  · exact OpcodeRuns.stops (op := 124) (LiftBitSizeSite.size_opcode true (totals true)) (.inr (.inl rfl))
  · exact LiftBitGetSites.get_integer_opcode.stops (.inr (.inl rfl))
  · exact LiftBitAllSite.get_binary_opcode.stops (.inr (.inl rfl))
  · exact LiftBitSkipSite.skip_bits_opcode.stops (.inr (.inl rfl))
  · exact LiftBitTests.test_tail_opcode.stops (.inr (.inl rfl))
  · exact LiftBitTests.test_unit_opcode.stops (.inr (.inl rfl))
  · exact LiftBitStringSite.match_string_opcode.stops (.inr (.inl rfl))
  · exact OpcodeRuns.stops (op := 165) (LiftBitPositionSites.get_position_opcode true) (.inr (.inl rfl))
  · exact LiftBitGetSites.start_match_opcode.stops (.inr (.inl rfl))
  · exact OpcodeRuns.stops (op := 167) (LiftBitPositionSites.get_position_opcode false) (.inr (.inl rfl))
  · exact LiftBitPositionSites.set_position_opcode.stops (.inr (.inl rfl))
  · exact LiftBitPositionSites.start_match4_opcode.stops (.inr (.inl rfl))
  · exact LiftBitCreateSite.create_bin_opcode.stops (.inr (.inl rfl))

/-- **`FamilyStops .binary`.** -/
theorem binary_family_stops : FamilyStops .binary := binary_stops_from_totals LiftTotalSize.total_size_returns

/-- **`FamilyStopsDrain .arith`.** -/
theorem arith_family_stops_drain : FamilyStopsDrain .arith := by
  apply arith_stops_of_opcodes_drain
  intro op inside
  simp only [arithOpcodes, arithReferenceOpcodes, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at inside
  by_cases compared : 39 ≤ op ∧ op ≤ 44
  · exact OpcodeRuns.stops (op := op) (LiftTestOpcodes.comparison_opcodes compared) (.inl rfl)
  by_cases float : 96 ≤ op ∧ op ≤ 102
  · exact float_stops float
  by_cases unary : op = 45 ∨ op = 47 ∨ op = 49 ∨ op = 50 ∨ op = 51 ∨ op = 53 ∨ op = 55 ∨ op = 77 ∨ op = 114 ∨
      op = 129 ∨ op = 186
  · exact OpcodeRuns.stops (op := op) (LiftTestOpcodes.unary_test_opcodes unary) (.inl rfl)
  by_cases quiet : op = 17 ∨ op = 48 ∨ op = 52 ∨ op = 56 ∨ op = 57 ∨ op = 58 ∨ op = 64 ∨ op = 65 ∨ op = 66 ∨
      op = 69 ∨ op = 133 ∨ op = 162 ∨ op = 163 ∨ op = 164 ∨ op = 169 ∨ op = 182
  · exact quiet_opcodes quiet
  have others : op = 11 ∨ op = 125 ∨ op = 46 ∨ op = 67 ∨ op = 115 ∨ op = 159 ∨ op = 187 ∨ op = 190 := by omega
  rcases others with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OpcodeRuns.stops (op := 11) (LiftArithmeticEdge.arithmetic_opcode false) (.inl rfl)
  · exact OpcodeRuns.stops (op := 125) (LiftArithmeticEdge.arithmetic_opcode true) (.inl rfl)
  · exact LiftTestOpcodes.float_test_opcode.stops (.inl rfl)
  · exact tuple_set_stops
  · exact LiftTestOpcodes.function_arity_opcode.stops (.inl rfl)
  · exact LiftTestOpcodes.tagged_tuple_opcode.stops (.inl rfl)
  · exact LiftTestOpcodes.native_record_opcode.stops (.inl rfl)
  · exact LiftTestOpcodes.record_accessible_opcode.stops (.inl rfl)

/-- **`FamilyStopsDrain .binary`.** -/
theorem binary_family_stops_drain : FamilyStopsDrain .binary := by
  refine binary_stops_of_opcodes_drain (fun op inside => ?_)
  by_cases bit : op = 118 ∨ (138 ≤ op ∧ op ≤ 143)
  · exact bit_stops bit
  simp only [binaryOpcodes, List.mem_cons, List.not_mem_nil, or_false] at inside
  have others : op = 10 ∨ op = 124 ∨ op = 117 ∨ op = 119 ∨ op = 120 ∨ op = 121 ∨ op = 131 ∨ op = 132 ∨ op = 165 ∨
      op = 166 ∨ op = 167 ∨ op = 168 ∨ op = 170 ∨ op = 177 := by omega
  rcases others with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OpcodeRuns.stops (op := 10) (LiftBitSizeSite.size_opcode false (LiftTotalSize.total_size_returns false)) (.inr (.inl rfl))
  · exact OpcodeRuns.stops (op := 124) (LiftBitSizeSite.size_opcode true (LiftTotalSize.total_size_returns true)) (.inr (.inl rfl))
  · exact LiftBitGetSites.get_integer_opcode.stops (.inr (.inl rfl))
  · exact LiftBitAllSite.get_binary_opcode.stops (.inr (.inl rfl))
  · exact LiftBitSkipSite.skip_bits_opcode.stops (.inr (.inl rfl))
  · exact LiftBitTests.test_tail_opcode.stops (.inr (.inl rfl))
  · exact LiftBitTests.test_unit_opcode.stops (.inr (.inl rfl))
  · exact LiftBitStringSite.match_string_opcode.stops (.inr (.inl rfl))
  · exact OpcodeRuns.stops (op := 165) (LiftBitPositionSites.get_position_opcode true) (.inr (.inl rfl))
  · exact LiftBitGetSites.start_match_opcode.stops (.inr (.inl rfl))
  · exact OpcodeRuns.stops (op := 167) (LiftBitPositionSites.get_position_opcode false) (.inr (.inl rfl))
  · exact LiftBitPositionSites.set_position_opcode.stops (.inr (.inl rfl))
  · exact LiftBitPositionSites.start_match4_opcode.stops (.inr (.inl rfl))
  · exact LiftBitCreateSite.create_bin_opcode.stops (.inr (.inl rfl))

end BeamcProofs.Top.LiftFamilyStops
