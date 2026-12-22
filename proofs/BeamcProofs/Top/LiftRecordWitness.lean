import BeamcProofs.Top.LiftRecordProgram

/-! # R10 witness for the F4 instructions

The whole code of this module, compiled by OTP 29.1.2's `erlc` and decoded by `beam::decode_module` (atom
and literal indices 0-based, literal 0 is `{nr_a, pt}`, a record another module exports):

```
-module(nr_b).
-export([mk/1, get/1, upd/2]).
mk(X) -> #nr_a:pt{x = X}.
get(P) -> P#nr_a:pt.x.
upd(P, Y) -> P#nr_a:pt{y = Y}.
```

It has a `{M, N}` creation and an update (189) and a `{M, N}` field read (191). A program made of
it meets `PlainBytecode` (`records_bytecode`). The source is ours: the libraries of OTP 29.1.2 contain none of
67, 189 and 191, and that `erlc` was not seen to emit a 67, so 67 has no witness here.

It also meets `TryLabels` (`records_tries`): the code has no `try_case`.

It does not build a `RealLift`, and says nothing of `RecordProgram`'s `tabled`, which is about the module's
tables, not its code.
-/

namespace BeamcProofs.Top.LiftRecordWitness

open Aeneas Aeneas.Std Result
open beamc_core.beam (BeamArg BeamInstr)
open BeamcProofs.Top.LiftRecordProgram
open BeamcProofs.Top.LiftCleanEntry

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def vec (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs fits

@[simp] private theorem vec_val (xs : List α) (fits : xs.length ≤ Usize.max) : (vec xs fits).val = xs := by
  show (Slice.from xs fits).val = xs
  rw [Slice.from_val]

/-- The code of `nr_b`. -/
def recordCode : List BeamInstr := [
    ⟨1#u16, vec [.Unsigned 1#u64]⟩,
    ⟨153#u16, vec [.Unsigned 1#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 2#u64]⟩,
    ⟨189#u16, vec [.Label 0#u32, .LiteralRef 0#u32, .Nil, .XReg 0#u32, .Unsigned 1#u64,
      .List (vec [.Atom 2#u32, .XReg 0#u32])]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 3#u64]⟩,
    ⟨153#u16, vec [.Unsigned 2#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 3#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 4#u64]⟩,
    ⟨191#u16, vec [.Label 0#u32, .XReg 0#u32, .LiteralRef 0#u32, .Atom 2#u32, .XReg 0#u32]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 5#u64]⟩,
    ⟨153#u16, vec [.Unsigned 3#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 4#u32, .Unsigned 2#u64]⟩,
    ⟨1#u16, vec [.Unsigned 6#u64]⟩,
    ⟨186#u16, vec [.Label 7#u32, .XReg 0#u32]⟩,
    ⟨187#u16, vec [.Label 7#u32, .TypedReg 0#u32 false 1#u32, .Atom 5#u32, .Atom 6#u32]⟩,
    ⟨190#u16, vec [.Label 7#u32, .XReg 0#u32, .Atom 7#u32]⟩,
    ⟨189#u16, vec [.Label 0#u32, .LiteralRef 0#u32, .XReg 0#u32, .XReg 0#u32, .Unsigned 2#u64,
      .List (vec [.Atom 8#u32, .XReg 1#u32])]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 7#u64]⟩,
    ⟨180#u16, vec [.XReg 0#u32]⟩,
    ⟨1#u16, vec [.Unsigned 8#u64]⟩,
    ⟨153#u16, vec [.Unsigned 0#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 9#u32, .Unsigned 0#u64]⟩,
    ⟨1#u16, vec [.Unsigned 9#u64]⟩,
    ⟨64#u16, vec [.Atom 0#u32, .XReg 0#u32]⟩,
    ⟨78#u16, vec [.Unsigned 1#u64, .Unsigned 0#u64]⟩,
    ⟨1#u16, vec [.Unsigned 10#u64]⟩,
    ⟨153#u16, vec [.Unsigned 0#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 9#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 11#u64]⟩,
    ⟨64#u16, vec [.XReg 0#u32, .XReg 1#u32]⟩,
    ⟨64#u16, vec [.Atom 0#u32, .XReg 0#u32]⟩,
    ⟨78#u16, vec [.Unsigned 2#u64, .Unsigned 1#u64]⟩,
    ⟨3#u16, vec []⟩]

/-- **R10**: a program whose modules carry this code, and no native record literal, meets
`PlainBytecode`. -/
theorem records_bytecode {prog : BeamcCore.Lift.beam.BeamProgram} (few : prog.modules.val.length ≤ 2 ^ 32 - 1)
    (code : ∀ m ∈ prog.modules.val, m.code.val = recordCode)
    (recordFree : BeamcProofs.Sim.BeamToSsa.LiftLiteralValue.RecordFreeLiterals prog) : PlainBytecode prog where
  modulesFit := few
  codeFits := fun m member => by
    rw [code m member]
    simp only [recordCode, List.length_cons, List.length_nil]
    scalar_tac
  recordFree := recordFree

private theorem no_try_case {ins : BeamInstr} (member : ins ∈ recordCode) :
    ins.opcode ≠ beamc_core.beam.opcodes.OP_TRY_CASE := by
  have small : ∀ i ∈ recordCode, i.opcode.val ≠ 106 := by
    simp [recordCode]
  intro isTry
  apply small ins member
  rw [isTry]
  simp [beamc_core.beam.opcodes.OP_TRY_CASE]

/-- **R10**: a program whose modules carry this code meets `TryLabels`. -/
theorem records_tries {prog : BeamcCore.Lift.beam.BeamProgram}
    (code : ∀ m ∈ prog.modules.val, m.code.val = recordCode) : LabelNotTryBlock.TryLabels prog where
  landings := fun m member j tc found isTry =>
    absurd isTry (no_try_case (code m member ▸ List.mem_of_getElem? found))
  labels := fun m member _ _ _ _ _ _ landing => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, found, isTry⟩ := landing
    exact no_try_case (code m member ▸ List.mem_of_getElem? found) isTry

/-- The witness has both instructions with a literal id. -/
theorem records_present :
    (∃ ins ∈ recordCode, ins.opcode.val = 189 ∧ ins.args.val[1]? = some (.LiteralRef 0#u32)) ∧
      ∃ ins ∈ recordCode, ins.opcode.val = 191 ∧ ins.args.val[2]? = some (.LiteralRef 0#u32) := by
  constructor <;> simp [recordCode]

end BeamcProofs.Top.LiftRecordWitness
