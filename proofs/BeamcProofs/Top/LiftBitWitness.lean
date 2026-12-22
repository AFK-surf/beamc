import BeamcProofs.Top.LiftBitFamilySites

/-! # R10 witness for the F5 bit instructions

Three functions of OTP 29.1.2, as `beam::decode_module` returns them (atom and literal indices 0-based):
`rand:make_float/3` (stdlib) has `bs_get_float2`, `prim_tty:is_usascii/1` (kernel) `bs_get_utf8`, and
`uri_string:base10_decode/1` (stdlib) `bs_init_writable`. Every instruction meets the bytecode conditions
of `BitProgram` (`bits_bytecode`). The other UTF opcodes have the same conditions as 138, or none on
their operands (the skips).

This says that the bytecode conditions are satisfiable by real bit code. It does not build a `RealLift`,
and says nothing of `BitProgram.notTry` or of the shared rows `BitInputs`.
-/

namespace BeamcProofs.Top.LiftBitWitness

open Aeneas Aeneas.Std Result
open beamc_core.beam (BeamArg BeamInstr)
open BeamcProofs.Top.LiftBitFamilySites
open BeamcProofs.Top.LiftBitReadDecode
open BeamcProofs.Top.LiftCleanEntry
open BeamcProofs.Top.LayoutNarrow

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def vec (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs fits

@[simp] private theorem vec_val (xs : List α) (fits : xs.length ≤ Usize.max) : (vec xs fits).val = xs := by
  show (Slice.from xs fits).val = xs
  rw [Slice.from_val]

/-- `rand:make_float/3`. -/
def makeFloatCode : List BeamInstr := [
    ⟨1#u16, vec [.Unsigned 417#u64]⟩,
    ⟨153#u16, vec [.Unsigned 405#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 147#u32, .Unsigned 3#u64]⟩,
    ⟨1#u16, vec [.Unsigned 418#u64]⟩,
    ⟨153#u16, vec [.Unsigned 406#u64]⟩,
    ⟨177#u16, vec [.Label 0#u32, .Unsigned 0#u64, .Unsigned 3#u64, .Unsigned 64#u64, .XReg 0#u32,
      .List (vec [.Atom 29#u32, .Unsigned 1#u64, .Unsigned 1#u64, .Nil, .XReg 0#u32, .LiteralInt 1#i64,
      .Atom 29#u32, .Unsigned 2#u64, .Unsigned 1#u64, .Nil, .XReg 1#u32, .LiteralInt 11#i64, .Atom 29#u32,
      .Unsigned 3#u64, .Unsigned 1#u64, .Nil, .XReg 2#u32, .LiteralInt 52#i64])]⟩,
    ⟨170#u16, vec [.Atom 148#u32, .Unsigned 1#u64, .XReg 0#u32, .XReg 1#u32]⟩,
    ⟨118#u16, vec [.Label 419#u32, .TypedReg 1#u32 false 109#u32, .Unsigned 2#u64, .LiteralInt 64#i64,
      .Unsigned 1#u64, .Unsigned 0#u64, .XReg 2#u32]⟩,
    ⟨182#u16, vec [.Label 419#u32, .XReg 1#u32, .List (vec [.Atom 28#u32, .Unsigned 0#u64])]⟩,
    ⟨64#u16, vec [.XReg 2#u32, .XReg 0#u32]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 419#u64]⟩,
    ⟨72#u16, vec [.XReg 0#u32]⟩]

/-- `prim_tty:is_usascii/1`. -/
def usasciiCode : List BeamInstr := [
    ⟨1#u16, vec [.Unsigned 446#u64]⟩,
    ⟨153#u16, vec [.Unsigned 392#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 200#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 447#u64]⟩,
    ⟨166#u16, vec [.Label 449#u32, .XReg 0#u32, .Unsigned 1#u64, .XReg 0#u32]⟩,
    ⟨167#u16, vec [.XReg 0#u32, .XReg 1#u32, .Unsigned 1#u64]⟩,
    ⟨138#u16, vec [.Label 448#u32, .TypedReg 0#u32 false 17#u32, .Unsigned 2#u64, .Unsigned 0#u64, .XReg 2#u32]⟩,
    ⟨182#u16, vec [.Label 448#u32, .XReg 0#u32, .List (vec [.Atom 152#u32, .Unsigned 0#u64, .Unsigned 8#u64])]⟩,
    ⟨40#u16, vec [.Label 448#u32, .LiteralInt 127#i64, .TypedReg 2#u32 false 22#u32]⟩,
    ⟨6#u16, vec [.Unsigned 1#u64, .Label 447#u32]⟩,
    ⟨1#u16, vec [.Unsigned 448#u64]⟩,
    ⟨168#u16, vec [.XReg 0#u32, .XReg 1#u32]⟩,
    ⟨182#u16, vec [.Label 449#u32, .XReg 0#u32, .List (vec [.Atom 201#u32, .Unsigned 0#u64])]⟩,
    ⟨64#u16, vec [.Atom 17#u32, .XReg 0#u32]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 449#u64]⟩,
    ⟨64#u16, vec [.Atom 15#u32, .XReg 0#u32]⟩,
    ⟨19#u16, vec []⟩]

/-- `uri_string:base10_decode/1`. -/
def base10Code : List BeamInstr := [
    ⟨1#u16, vec [.Unsigned 694#u64]⟩,
    ⟨153#u16, vec [.Unsigned 509#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 208#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 695#u64]⟩,
    ⟨12#u16, vec [.Unsigned 1#u64, .Unsigned 1#u64]⟩,
    ⟨64#u16, vec [.XReg 0#u32, .YReg 0#u32]⟩,
    ⟨64#u16, vec [.LiteralInt 256#i64, .XReg 0#u32]⟩,
    ⟨133#u16, vec []⟩,
    ⟨64#u16, vec [.XReg 0#u32, .XReg 1#u32]⟩,
    ⟨64#u16, vec [.YReg 0#u32, .XReg 0#u32]⟩,
    ⟨5#u16, vec [.Unsigned 2#u64, .Label 697#u32, .Unsigned 1#u64]⟩]

/-- `utfOpcode` is one of six opcodes. -/
theorem utf_opcode_values (get : Bool) (kind : BeamcProofs.Sim.BeamToSsa.LiftLiteral.UtfBitKind) :
    138 ≤ utfOpcode get kind ∧ utfOpcode get kind ≤ 143 := by
  cases get <;> cases kind <;> decide

/-- One literal instruction. -/
local macro "bit_instr" : tactic => `(tactic|
  (refine ⟨⟨by simp [XBelow, XFlat], ?_, by simp [YBelow, YFlat], ?_⟩, ⟨?_, ?_, ?_⟩⟩
   · intro ix run
     simp [BeamcCore.Lift.ssa.lift.implicit_x, BeamcCore.Lift.ssa.lift.uval, alloc.vec.Vec.is_empty,
       alloc.vec.Vec.index_usize, alloc.vec.Vec.index_slice_index] at run
     first
       | (rw [← Result.ok_injective (show (ok 0#u32 : Result U32) = ok ix from run)]; decide)
       | (rw [← Result.ok_injective (show (ok 1#u32 : Result U32) = ok ix from run)]; decide)
       | (rw [← Result.ok_injective (show (ok (UScalar.cast .U32 1#u64) : Result U32) = ok ix from run)]; decide)
       | (rw [← Result.ok_injective (show (ok (UScalar.cast .U32 2#u64) : Result U32) = ok ix from run)]; decide)
       | (rw [← Result.ok_injective (show (ok (UScalar.cast .U32 3#u64) : Result U32) = ok ix from run)]; decide)
       | (split at run <;> first
           | (exfalso; rename_i h; revert h; decide)
           | (rw [← Result.ok_injective run]; decide)
           | (rw [← Result.ok_injective run]; simp; done)
           | (cases run; done)
           | (exfalso; simp_all; done))
   · first
       | (intro op
          simp [beamc_core.beam.opcodes.OP_ALLOCATE, beamc_core.beam.opcodes.OP_ALLOCATE_ZERO,
            beamc_core.beam.opcodes.OP_ALLOCATE_HEAP, beamc_core.beam.opcodes.OP_ALLOCATE_HEAP_ZERO] at op
          done)
       | (intro _ a found u run
          simp at found
          subst found
          rw [← Result.ok_injective (show (ok 1#u64 : Result U64) = ok u from run)]
          decide)
   · first
       | (rintro ⟨kind, op⟩
          have := utf_opcode_values true kind
          simp at op
          omega)
       | (intro _ dst at_ r isY ty; simp at at_; subst at_; simp; done)
   · first
       | (intro op; simp at op; done)
       | (intro _ dst at_ r isY ty; simp at at_; subst at_; simp; done)
   · first
       | (intro op; simp at op; done)
       | (intro _ unit at_; simp at at_; subst at_; scalar_tac)))

theorem makeFloat_ok : ∀ ins ∈ makeFloatCode, InstrInFiles ins ∧ BitShape ins := by
  intro ins mem
  simp only [makeFloatCode, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals bit_instr

theorem usascii_ok : ∀ ins ∈ usasciiCode, InstrInFiles ins ∧ BitShape ins := by
  intro ins mem
  simp only [usasciiCode, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals bit_instr

theorem base10_ok : ∀ ins ∈ base10Code, InstrInFiles ins ∧ BitShape ins := by
  intro ins mem
  simp only [base10Code, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals bit_instr

/-- **R10**: a program whose modules carry the three functions, and no native record literal, meets every
bytecode condition of `BitProgram`. -/
theorem bits_bytecode {prog : BeamcCore.Lift.beam.BeamProgram} (few : prog.modules.val.length ≤ 2 ^ 32 - 1)
    (code : ∀ m ∈ prog.modules.val, m.code.val = makeFloatCode ++ usasciiCode ++ base10Code)
    (recordFree : BeamcProofs.Sim.BeamToSsa.LiftLiteralValue.RecordFreeLiterals prog) :
    PlainBytecode prog ∧ ∀ m ∈ prog.modules.val, ∀ ins ∈ m.code.val, BitShape ins := by
  have each : ∀ m ∈ prog.modules.val, ∀ ins ∈ m.code.val, InstrInFiles ins ∧ BitShape ins := by
    intro m member ins found
    rw [code m member, List.mem_append, List.mem_append] at found
    rcases found with (found | found) | found
    · exact makeFloat_ok ins found
    · exact usascii_ok ins found
    · exact base10_ok ins found
  refine ⟨⟨few, fun m member => ?_, recordFree, fun m member ins found => (each m member ins found).1⟩,
    fun m member ins found => (each m member ins found).2⟩
  rw [code m member]
  simp only [makeFloatCode, usasciiCode, base10Code, List.length_append, List.length_cons, List.length_nil]
  scalar_tac

/-- The three instructions the witness is about. -/
theorem bits_present :
    (∃ ins ∈ makeFloatCode, ins.opcode.val = 118) ∧ (∃ ins ∈ usasciiCode, ins.opcode.val = 138) ∧
      ∃ ins ∈ base10Code, ins.opcode.val = 133 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [makeFloatCode, usasciiCode, base10Code]

end BeamcProofs.Top.LiftBitWitness
