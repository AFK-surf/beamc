import BeamcProofs.Top.LiftBitFamilySites

/-! # R10 witness for the F5 bit instructions

Three functions of OTP 29.1.2, as `beam::decode_module` returns them (atom and literal indices 0-based):
`rand:make_float/3` (stdlib) has `bs_get_float2`, `prim_tty:is_usascii/1` (kernel) `bs_get_utf8`, and
`uri_string:base10_decode/1` (stdlib) `bs_init_writable`. A program made of them meets
`PlainBytecode` (`bits_bytecode`). It does not build a `RealLift`, and says nothing of `BitProgram.notTry`.
-/

namespace BeamcProofs.Top.LiftBitWitness

open Aeneas Aeneas.Std Result
open beamc_core.beam (BeamArg BeamInstr)
open BeamcProofs.Top.LiftBitFamilySites
open BeamcProofs.Top.LiftBitReadDecode
open BeamcProofs.Top.LiftCleanEntry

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

/-- **R10**: a program whose modules carry the three functions, and no native record literal, meets
`PlainBytecode`. -/
theorem bits_bytecode {prog : BeamcCore.Lift.beam.BeamProgram} (few : prog.modules.val.length ≤ 2 ^ 32 - 1)
    (code : ∀ m ∈ prog.modules.val, m.code.val = makeFloatCode ++ usasciiCode ++ base10Code)
    (recordFree : BeamcProofs.Sim.BeamToSsa.LiftLiteralValue.RecordFreeLiterals prog) : PlainBytecode prog where
  modulesFit := few
  codeFits := fun m member => by
    rw [code m member]
    simp only [makeFloatCode, usasciiCode, base10Code, List.length_append, List.length_cons, List.length_nil]
    scalar_tac
  recordFree := recordFree

/-- The three instructions the witness is about. -/
theorem bits_present :
    (∃ ins ∈ makeFloatCode, ins.opcode.val = 118) ∧ (∃ ins ∈ usasciiCode, ins.opcode.val = 138) ∧
      ∃ ins ∈ base10Code, ins.opcode.val = 133 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [makeFloatCode, usasciiCode, base10Code]

end BeamcProofs.Top.LiftBitWitness
