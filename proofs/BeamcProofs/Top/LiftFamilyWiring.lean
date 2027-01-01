import BeamcProofs.Top.LiftTestOpcodes
import BeamcProofs.Top.LiftDataOpcodes
import BeamcProofs.Top.LiftArithOpcodes
import BeamcProofs.Top.LiftArithmeticEdge
import BeamcProofs.Top.LiftBitFamilySites
import BeamcProofs.Top.LiftBitTests
import BeamcProofs.Top.LiftBitGetSites
import BeamcProofs.Top.LiftBitSkipSite
import BeamcProofs.Top.LiftBitStringSite
import BeamcProofs.Top.LiftBitPieceSites
import BeamcProofs.Top.LiftBitCreateSite
import BeamcProofs.Top.LiftBitPositionSites
import BeamcProofs.Top.LiftBitAllSite
import BeamcProofs.Top.LiftBitSizeSite
import BeamcProofs.Top.LiftTotalSize

/-! # The families `arith` and `binary` (G4)

The float instructions (F3), `set_tuple_element` (F4) and the bit instructions (F5) as `OpcodeSites`, and the
two families from the opcodes:

* `arith_family`: `FamilySites .arith`;
* `binary_family`: `FamilySites .binary`.
-/

namespace BeamcProofs.Top.LiftFamilyWiring

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftOpcodeOrigin (InstrOrigin Origin lowered_origin)

set_option maxHeartbeats 2000000

/-- The source instruction of a placed float opcode is one of the float instructions. -/
theorem float_source {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}
    {op : Nat} (float : 96 ≤ op ∧ op ≤ 102) {instruction : LiftGuard.SourceInstruction}
    (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (family : instrFamily instruction = .arith) : LiftFloatFamilySites.FloatSource instruction := by
  have opcode := p.opcode
  rcases arith_lowered p.lowered family with ⟨f, l, rfl, low, _, _⟩ | ⟨_, _, decoded, _⟩ | ⟨_, _, decoded, _⟩
  · have origin := lowered_origin low (first := f) rfl
    cases f with
    | exec prim a w fl =>
      cases prim
      all_goals first
        | exact trivial
        | (exfalso; cases family; done)
        | exact False.elim origin
        | (exfalso; simp only [InstrOrigin, Origin] at origin; omega)
    | _ => cases family
  · have := guard_opcode decoded
    omega
  · have := data_opcode decoded
    omega

/-- **The float instructions** (F3): `fmove`, `fconv`, `fadd`, `fsub`, `fmul`, `fdiv`, `fnegate`. -/
theorem float_opcodes {op : Nat} (float : 96 ≤ op ∧ op ≤ 102) : OpcodeSites .arith op := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  exact LiftFloatFamilySites.float_family_sites_inv runtime core real lifted folded p.setting
    p.shape.toPlainBytecode s t s' events instruction
    (LiftCleanEntry.caughtInv_reachableDrain p.setting p.clean p.reached) p.fetched (float_source float p family)
    p.agree moves

/-- The source instruction of a placed `set_tuple_element` is a `tupleSet`. -/
theorem tuple_set_source {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}
    {instruction : LiftGuard.SourceInstruction}
    (p : PlacedAt runtime core real lifted folded entry s t 67 instruction)
    (family : instrFamily instruction = .arith) :
    ∃ index a w fl, instruction = .reference (.exec (.tupleSet index) a w fl) := by
  have opcode := p.opcode
  rcases arith_lowered p.lowered family with ⟨f, l, rfl, low, _, _⟩ | ⟨_, _, decoded, _⟩ | ⟨_, _, decoded, _⟩
  · have origin := lowered_origin low (first := f) rfl
    cases f with
    | exec prim a w fl =>
      cases prim
      all_goals first
        | exact ⟨_, _, _, _, rfl⟩
        | (exfalso; cases family; done)
        | exact False.elim origin
        | (exfalso; simp only [InstrOrigin, Origin] at origin; omega)
    | _ => cases family
  · have := guard_opcode decoded
    omega
  · have := data_opcode decoded
    omega

/-- **`set_tuple_element`** (F4, 67). -/
theorem tuple_set_opcode : OpcodeSites .arith 67 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨index, a, w, fl, rfl⟩ := tuple_set_source p family
  exact LiftTupleSetFamily.tuple_set_sites_inv runtime core real lifted folded p.setting p.shape.toPlainBytecode
    s t s' events (LiftCleanEntry.caughtInv_reachableDrain p.setting p.clean p.reached) p.fetched p.agree moves

/-- **`bs_init_writable`** (F5, 133): its source instruction is a `move`. -/
theorem init_writable_opcode : OpcodeSites .arith 133 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p _ _
  exact LiftBitFamilySites.init_writable_sites p.setting p.site p.found p.opcode p.agree.process

/-- The source instruction of a placed UTF or float read is one of them. -/
theorem bit_source {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}
    {op : Nat} (bit : op = 118 ∨ (138 ≤ op ∧ op ≤ 143)) {instruction : LiftGuard.SourceInstruction}
    (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (family : instrFamily instruction = .binary) : LiftBitFamilySites.BitSource instruction := by
  have opcode := p.opcode
  obtain ⟨f, l, rfl, low, _, _⟩ := binary_lowered p.lowered family
  have origin := lowered_origin low (first := f) rfl
  cases f with
  | exec prim a w fl =>
    cases prim
    all_goals first
      | exact trivial
      | (exfalso; cases family; done)
      | exact False.elim origin
      | (exfalso; simp only [InstrOrigin, Origin] at origin; omega)
  | _ => cases family

/-- **The UTF and float reads** (F5): 118 and 138–143. -/
theorem bit_opcodes {op : Nat} (bit : op = 118 ∨ (138 ≤ op ∧ op ≤ 143)) : OpcodeSites .binary op := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  exact LiftBitFamilySites.bit_family_sites_inv runtime core real lifted folded p.setting
    { toPlainBytecode := p.shape.toPlainBytecode, tries := p.shape.tries } s t s' events instruction
    (LiftCleanEntry.caughtInv_reachableDrain p.setting p.clean p.reached) p.fetched (bit_source bit p family) p.agree moves

/-! ## The families -/

/-- **`FamilySites .arith`.** -/
theorem arith_family : FamilySites .arith := by
  apply arith_of_opcodes
  intro op inside
  simp only [arithOpcodes, arithReferenceOpcodes, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at inside
  by_cases compared : 39 ≤ op ∧ op ≤ 44
  · exact OpcodeRuns.sites (op := op) (LiftTestOpcodes.comparison_opcodes compared)
  by_cases float : 96 ≤ op ∧ op ≤ 102
  · exact float_opcodes float
  by_cases guards : op = 48 ∨ op = 52 ∨ op = 56 ∨ op = 57 ∨ op = 58
  · exact LiftTestOpcodes.type_guard_opcodes guards
  by_cases unary : op = 45 ∨ op = 47 ∨ op = 49 ∨ op = 50 ∨ op = 51 ∨ op = 53 ∨ op = 55 ∨ op = 77 ∨ op = 114 ∨
      op = 129 ∨ op = 186
  · exact OpcodeRuns.sites (op := op) (LiftTestOpcodes.unary_test_opcodes unary)
  by_cases float_test : op = 46
  · subst float_test
    exact LiftTestOpcodes.float_test_opcode.sites
  by_cases bif2 : op = 11
  · subst bif2
    exact OpcodeRuns.sites (op := 11) (LiftArithmeticEdge.arithmetic_opcode false)
  by_cases gcBif2 : op = 125
  · subst gcBif2
    exact OpcodeRuns.sites (op := 125) (LiftArithmeticEdge.arithmetic_opcode true)
  by_cases entry : op = 182
  · subst entry
    exact LiftArithOpcodes.match_entry_opcode
  have others : op = 17 ∨ op = 64 ∨ op = 65 ∨ op = 66 ∨ op = 69 ∨ op = 162 ∨ op = 163 ∨ op = 164 ∨ op = 169 ∨
      op = 67 ∨ op = 115 ∨ op = 133 ∨ op = 159 ∨ op = 187 ∨ op = 190 := by omega
  rcases others with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact LiftDataOpcodes.init_opcode
  · exact LiftDataOpcodes.move_opcode
  · exact LiftDataOpcodes.split_cons_opcode
  · exact LiftDataOpcodes.tuple_get_opcode
  · exact LiftDataOpcodes.make_cons_opcode
  · exact LiftDataOpcodes.cons_get_opcode true
  · exact LiftDataOpcodes.cons_get_opcode false
  · exact LiftDataOpcodes.make_tuple_opcode
  · exact LiftDataOpcodes.swap_opcode
  · exact tuple_set_opcode
  · exact LiftTestOpcodes.function_arity_opcode.sites
  · exact init_writable_opcode
  · exact LiftTestOpcodes.tagged_tuple_opcode.sites
  · exact LiftTestOpcodes.native_record_opcode.sites
  · exact LiftTestOpcodes.record_accessible_opcode.sites

/-- **`FamilySites .binary`**, given that a size call the type analysis marks total returns (10, 124). -/
theorem binary_from_totals (totals : ∀ gc, LiftBitSizeSite.TotalSizeReturns gc) : FamilySites .binary := by
  refine binary_of_opcodes (fun op inside => ?_) LiftBitPieceSites.match_pieces
  by_cases size : op = 10
  · subst size
    exact OpcodeRuns.sites (op := 10) (LiftBitSizeSite.size_opcode false (totals false))
  by_cases gcSize : op = 124
  · subst gcSize
    exact OpcodeRuns.sites (op := 124) (LiftBitSizeSite.size_opcode true (totals true))
  · simp only [binaryOpcodes, List.mem_cons, List.not_mem_nil, or_false] at inside
    by_cases tail : op = 121
    · subst tail
      exact LiftBitTests.test_tail_opcode.sites
    by_cases unit : op = 131
    · subst unit
      exact LiftBitTests.test_unit_opcode.sites
    by_cases getInteger : op = 117
    · subst getInteger
      exact LiftBitGetSites.get_integer_opcode.sites
    by_cases getBinary : op = 119
    · subst getBinary
      exact LiftBitAllSite.get_binary_opcode.sites
    by_cases skipBits : op = 120
    · subst skipBits
      exact LiftBitSkipSite.skip_bits_opcode.sites
    by_cases startMatch : op = 166
    · subst startMatch
      exact LiftBitGetSites.start_match_opcode.sites
    by_cases matchString : op = 132
    · subst matchString
      exact LiftBitStringSite.match_string_opcode.sites
    by_cases create : op = 177
    · subst create
      exact LiftBitCreateSite.create_bin_opcode.sites
    by_cases getTail : op = 165
    · subst getTail
      exact OpcodeRuns.sites (op := 165) (LiftBitPositionSites.get_position_opcode true)
    by_cases getPosition : op = 167
    · subst getPosition
      exact OpcodeRuns.sites (op := 167) (LiftBitPositionSites.get_position_opcode false)
    by_cases setPosition : op = 168
    · subst setPosition
      exact LiftBitPositionSites.set_position_opcode.sites
    by_cases startMatch4 : op = 170
    · subst startMatch4
      exact LiftBitPositionSites.start_match4_opcode.sites
    exact bit_opcodes (by omega)

/-- **`FamilySites .binary`.** -/
theorem binary_family : FamilySites .binary := binary_from_totals LiftTotalSize.total_size_returns

/-- **`FamilySitesDrain .arith`.** -/
theorem arith_family_drain : FamilySitesDrain .arith := by
  apply arith_of_opcodes_drain
  intro op inside
  simp only [arithOpcodes, arithReferenceOpcodes, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at inside
  by_cases compared : 39 ≤ op ∧ op ≤ 44
  · exact OpcodeRuns.sites (op := op) (LiftTestOpcodes.comparison_opcodes compared)
  by_cases float : 96 ≤ op ∧ op ≤ 102
  · exact float_opcodes float
  by_cases guards : op = 48 ∨ op = 52 ∨ op = 56 ∨ op = 57 ∨ op = 58
  · exact LiftTestOpcodes.type_guard_opcodes guards
  by_cases unary : op = 45 ∨ op = 47 ∨ op = 49 ∨ op = 50 ∨ op = 51 ∨ op = 53 ∨ op = 55 ∨ op = 77 ∨ op = 114 ∨
      op = 129 ∨ op = 186
  · exact OpcodeRuns.sites (op := op) (LiftTestOpcodes.unary_test_opcodes unary)
  by_cases float_test : op = 46
  · subst float_test
    exact LiftTestOpcodes.float_test_opcode.sites
  by_cases bif2 : op = 11
  · subst bif2
    exact OpcodeRuns.sites (op := 11) (LiftArithmeticEdge.arithmetic_opcode false)
  by_cases gcBif2 : op = 125
  · subst gcBif2
    exact OpcodeRuns.sites (op := 125) (LiftArithmeticEdge.arithmetic_opcode true)
  by_cases entry : op = 182
  · subst entry
    exact LiftArithOpcodes.match_entry_opcode
  have others : op = 17 ∨ op = 64 ∨ op = 65 ∨ op = 66 ∨ op = 69 ∨ op = 162 ∨ op = 163 ∨ op = 164 ∨ op = 169 ∨
      op = 67 ∨ op = 115 ∨ op = 133 ∨ op = 159 ∨ op = 187 ∨ op = 190 := by omega
  rcases others with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact LiftDataOpcodes.init_opcode
  · exact LiftDataOpcodes.move_opcode
  · exact LiftDataOpcodes.split_cons_opcode
  · exact LiftDataOpcodes.tuple_get_opcode
  · exact LiftDataOpcodes.make_cons_opcode
  · exact LiftDataOpcodes.cons_get_opcode true
  · exact LiftDataOpcodes.cons_get_opcode false
  · exact LiftDataOpcodes.make_tuple_opcode
  · exact LiftDataOpcodes.swap_opcode
  · exact tuple_set_opcode
  · exact LiftTestOpcodes.function_arity_opcode.sites
  · exact init_writable_opcode
  · exact LiftTestOpcodes.tagged_tuple_opcode.sites
  · exact LiftTestOpcodes.native_record_opcode.sites
  · exact LiftTestOpcodes.record_accessible_opcode.sites

/-- **`FamilySitesDrain .binary`.** -/
theorem binary_family_drain : FamilySitesDrain .binary := by
  refine binary_of_opcodes_drain (fun op inside => ?_) LiftBitPieceSites.match_pieces_inv
  by_cases size : op = 10
  · subst size
    exact OpcodeRuns.sites (op := 10) (LiftBitSizeSite.size_opcode false (LiftTotalSize.total_size_returns false))
  by_cases gcSize : op = 124
  · subst gcSize
    exact OpcodeRuns.sites (op := 124) (LiftBitSizeSite.size_opcode true (LiftTotalSize.total_size_returns true))
  · simp only [binaryOpcodes, List.mem_cons, List.not_mem_nil, or_false] at inside
    by_cases tail : op = 121
    · subst tail
      exact LiftBitTests.test_tail_opcode.sites
    by_cases unit : op = 131
    · subst unit
      exact LiftBitTests.test_unit_opcode.sites
    by_cases getInteger : op = 117
    · subst getInteger
      exact LiftBitGetSites.get_integer_opcode.sites
    by_cases getBinary : op = 119
    · subst getBinary
      exact LiftBitAllSite.get_binary_opcode.sites
    by_cases skipBits : op = 120
    · subst skipBits
      exact LiftBitSkipSite.skip_bits_opcode.sites
    by_cases startMatch : op = 166
    · subst startMatch
      exact LiftBitGetSites.start_match_opcode.sites
    by_cases matchString : op = 132
    · subst matchString
      exact LiftBitStringSite.match_string_opcode.sites
    by_cases create : op = 177
    · subst create
      exact LiftBitCreateSite.create_bin_opcode.sites
    by_cases getTail : op = 165
    · subst getTail
      exact OpcodeRuns.sites (op := 165) (LiftBitPositionSites.get_position_opcode true)
    by_cases getPosition : op = 167
    · subst getPosition
      exact OpcodeRuns.sites (op := 167) (LiftBitPositionSites.get_position_opcode false)
    by_cases setPosition : op = 168
    · subst setPosition
      exact LiftBitPositionSites.set_position_opcode.sites
    by_cases startMatch4 : op = 170
    · subst startMatch4
      exact LiftBitPositionSites.start_match4_opcode.sites
    exact bit_opcodes (by omega)

end BeamcProofs.Top.LiftFamilyWiring
