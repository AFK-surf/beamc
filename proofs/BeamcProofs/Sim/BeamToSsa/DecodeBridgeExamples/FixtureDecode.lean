import BeamcProofs.Frontend
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval
import BeamcProofs.Opt.FullPassSound.All12.WitnessDecode

namespace BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures

open Aeneas Aeneas.Std Result beamc_core

/-- Build an expected instruction from the compact operands of a test fixture. -/
def instr (opcode : U16) (args : List beam.BeamArg)
    (fits : args.length ≤ Usize.max := by scalar_tac) : beam.BeamInstr :=
  ⟨opcode, alloc.vec.Vec.from args fits⟩

def fixtureSlice (bytes : Slice U8) (offset length : Nat) : Slice U8 :=
  Slice.from ((bytes.val.drop offset).take length) (by scalar_tac)

private theorem opcodeInfo {op : U32} (h : 0 < op.val ∧ op.val < 192) :
    beam.opcodes.op_info op = ok (some (beam.opcodes.OPCODES.val[op.val]'(by
      rw [beam.opcodes.OPCODES_length]; exact h.2))) := by
  obtain ⟨v, run, spec⟩ := (Ssa.spec_iff_ok _ _).mp (beam.opcodes.op_info.spec op)
  rw [run]
  cases v with
  | none => exact False.elim ((spec.1.mp rfl).elim (by omega) (by omega))
  | some info =>
    obtain ⟨_, eq, _⟩ := spec.2 info rfl
    rw [eq]

attribute [scoped cbv_opaque] beam.opcodes.op_info

open Lean Meta in
scoped cbv_simproc ↓ decodeOpcode (beam.opcodes.op_info _) := fun e => do
  let op := e.appArg!
  let val ← mkAppM ``UScalar.val #[op]
  let val ← withTransparency .all (whnf val)
  let some n ← getNatValue? val | return .rfl
  unless 0 < n && n < 192 do return .rfl
  let conditional := mkApp (mkConst ``opcodeInfo) op
  let .forallE _ hyp _ _ ← whnf (← inferType conditional) | return .rfl
  let proof := mkApp conditional (← mkDecideProof hyp)
  let some (_, _, rhs) := (← inferType proof).eq? | return .rfl
  let info ← withTransparency .all (whnf rhs.appArg!.appArg!)
  return .step (rhs.appFn!.app (rhs.appArg!.appFn!.app info)) proof

namespace ReadByte

/- Read a concrete byte using the bounded reader specification. The
   evaluator checks the cursor, then reduces only the selected list entry. -/
private def nextPos (r : beam.reader.Reader) (index : r.pos.val < r.data.val.length) : Usize :=
  UScalar.ofNatCore (r.pos.val + 1) (by
    have bound := r.data.property
    simp [Usize.max, Usize.numBits] at bound
    change r.pos.val + 1 < 2 ^ System.Platform.numBits
    omega)

private theorem readByteAt (r : beam.reader.Reader) (index : r.pos.val < r.data.val.length) :
    beam.reader.Reader.u8 r =
      ok (core.result.Result.Ok r.data.val[r.pos.val], { r with pos := nextPos r index }) := by
  obtain ⟨⟨res, r'⟩, run, data, ok | eof⟩ :=
    (Ssa.spec_iff_ok _ _).mp (beam.reader.Reader.u8.spec r)
  · obtain ⟨resEq, _, pos⟩ := ok
    have next : r'.pos = nextPos r index := by
      apply UScalar.eq_of_val_eq
      simpa [nextPos] using pos
    have readerEq : r' = { r with pos := nextPos r index } := by
      cases r'
      congr
    rw [run, readerEq, resEq, getElem!_pos r.data.val r.pos.val index]
  · obtain ⟨_, _, _, eof⟩ := eof
    change r.data.val.length ≤ r.pos.val at eof
    omega

attribute [scoped cbv_opaque] beam.reader.Reader.u8

@[scoped cbv_eval] private theorem evalReaderByte (r : beam.reader.Reader) :
    beam.reader.Reader.u8 r =
      if index : r.pos.val < r.data.val.length then
        ok (core.result.Result.Ok r.data.val[r.pos.val], { r with pos := nextPos r index })
      else (do
        let err ← beam.reader.rd_err (toStr "unexpected end of data") r.pos
        ok (core.result.Result.Err err, r)) := by
  by_cases index : r.pos.val < r.data.val.length
  · rw [dite_eq_left index, readByteAt r index]
  · rw [dite_eq_right index, beam.reader.Reader.u8]
    have endOfData : r.pos ≥ Slice.len r.data := by scalar_tac
    rw [ite_eq_left endOfData]

end ReadByte

end BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
