import BeamcProofs.Top.LiftTestOpcodes
import BeamcProofs.Top.LiftDataOpcodes
import BeamcProofs.Top.LiftArithOpcodes
import BeamcProofs.Top.LiftArithmeticSite
import BeamcProofs.Top.LiftBitFamilySites
import BeamcProofs.Top.LiftBitTests
import BeamcProofs.Top.LiftBitGetSites
import BeamcProofs.Top.LiftBitSkipSite
import BeamcProofs.Top.LiftBitStringSite
import BeamcProofs.Top.LiftBitPieceSites
import BeamcProofs.Top.LiftBitCreateSite
import BeamcProofs.Top.LiftBitPositionSites
import BeamcProofs.Top.LiftBitAllSite

/-! # What is left of the families `arith` and `binary` (G4)

The float instructions (F3), `set_tuple_element` (F4) and the bit instructions (F5) as `OpcodeSites`, and the
two families from the opcodes that have no such theorem yet:

* `arith_from_open`: `FamilySites .arith` from the opcodes `arithOpen`;
* `binary_from_open`: `FamilySites .binary` from the opcodes `binaryOpen`.

An opcode leaves its list when its `OpcodeSites` is proved. Neither family is proved here.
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

/-- **The float instructions** (F3): `fmove`, `fconv`, `fadd`, `fsub`, `fmul`, `fdiv`, `fnegate`. -/
theorem float_opcodes {op : Nat} (float : 96 ≤ op ∧ op ≤ 102) : OpcodeSites .arith op := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  have opcode := p.opcode
  have source : LiftFloatFamilySites.FloatSource instruction := by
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
  exact LiftFloatFamilySites.float_family_sites runtime core real lifted folded entry p.setting
    p.shape.toPlainBytecode p.clean s t s' events instruction p.reached p.fetched source p.agree moves

/-- **`set_tuple_element`** (F4, 67). -/
theorem tuple_set_opcode : OpcodeSites .arith 67 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  have opcode := p.opcode
  rcases arith_lowered p.lowered family with ⟨f, l, rfl, low, _, _⟩ | ⟨_, _, decoded, _⟩ | ⟨_, _, decoded, _⟩
  · have origin := lowered_origin low (first := f) rfl
    cases f with
    | exec prim a w fl =>
      cases prim
      all_goals first
        | exact LiftTupleSetFamily.tuple_set_sites runtime core real lifted folded entry p.setting
            p.shape.toPlainBytecode p.clean s t s' events p.reached p.fetched p.agree moves
        | (exfalso; cases family; done)
        | exact False.elim origin
        | (exfalso; simp only [InstrOrigin, Origin] at origin; omega)
    | _ => cases family
  · have := guard_opcode decoded
    omega
  · have := data_opcode decoded
    omega

/-- **`bs_init_writable`** (F5, 133): its source instruction is a `move`. -/
theorem init_writable_opcode : OpcodeSites .arith 133 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p _ _
  exact LiftBitFamilySites.init_writable_sites p.setting p.site p.found p.opcode p.agree.process

/-- **The UTF and float reads** (F5): 118 and 138–143. -/
theorem bit_opcodes {op : Nat} (bit : op = 118 ∨ (138 ≤ op ∧ op ≤ 143)) : OpcodeSites .binary op := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  have opcode := p.opcode
  have source : LiftBitFamilySites.BitSource instruction := by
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
  exact LiftBitFamilySites.bit_family_sites runtime core real lifted folded entry p.setting
    { toPlainBytecode := p.shape.toPlainBytecode, tries := p.shape.tries } p.clean s t s' events instruction
    p.reached p.fetched source p.agree moves

/-! ## What is left -/

/-- The opcodes of `arith` without a theorem: `gc_bif` arithmetic (11, 125; proved without a failure edge,
`LiftArithmeticSite.arithmetic_outcome`). -/
def arithOpen : List Nat := [11, 125]

/-- The opcodes of `binary` without a theorem: `bit_size` / `byte_size` (10, 124). -/
def binaryOpen : List Nat := [10, 124]

/-- **`FamilySites .arith` from the opcodes left.** -/
theorem arith_from_open (left : ∀ op ∈ arithOpen, OpcodeSites .arith op) : FamilySites .arith := by
  apply arith_of_opcodes
  intro op inside
  by_cases isOpen : op ∈ arithOpen
  · exact left op isOpen
  · simp only [arithOpcodes, arithReferenceOpcodes, arithOpen, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at inside isOpen
    by_cases compared : 39 ≤ op ∧ op ≤ 44
    · exact LiftTestOpcodes.comparison_opcodes compared
    by_cases float : 96 ≤ op ∧ op ≤ 102
    · exact float_opcodes float
    by_cases guards : op = 48 ∨ op = 52 ∨ op = 56 ∨ op = 57 ∨ op = 58
    · exact LiftTestOpcodes.type_guard_opcodes guards
    by_cases unary : op = 45 ∨ op = 47 ∨ op = 49 ∨ op = 50 ∨ op = 51 ∨ op = 53 ∨ op = 55 ∨ op = 77 ∨ op = 114 ∨
        op = 129 ∨ op = 186
    · exact LiftTestOpcodes.unary_test_opcodes unary
    by_cases float_test : op = 46
    · exact float_test ▸ LiftTestOpcodes.float_test_opcode
    by_cases entry : op = 182
    · exact entry ▸ LiftArithOpcodes.match_entry_opcode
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
    · exact LiftTestOpcodes.function_arity_opcode
    · exact init_writable_opcode
    · exact LiftTestOpcodes.tagged_tuple_opcode
    · exact LiftTestOpcodes.native_record_opcode
    · exact LiftTestOpcodes.record_accessible_opcode

/-- **`FamilySites .binary` from the opcodes left.** -/
theorem binary_from_open (left : ∀ op ∈ binaryOpen, OpcodeSites .binary op) : FamilySites .binary := by
  refine binary_of_opcodes (fun op inside => ?_) LiftBitPieceSites.match_pieces
  by_cases isOpen : op ∈ binaryOpen
  · exact left op isOpen
  · simp only [binaryOpcodes, binaryOpen, List.mem_cons, List.not_mem_nil, or_false] at inside isOpen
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
