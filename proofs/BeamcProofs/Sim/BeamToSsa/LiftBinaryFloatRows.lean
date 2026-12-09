import BeamcProofs.Sim.BeamToSsa.LiftBinaryCreateRows

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Aeneas Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted

/-- An explicit size is scaled by the unit and both operands are consumed.
The same IEEE encoder handles the value for either byte order. -/
theorem emit_float_explicit (allAtom unit width : Nat) (endian : Endian)
    (value : FullVal) (size : Int) (rest : List FullVal)
    (resolved : segmentWidth (.int size) unit = some width) :
    BinSegment.emit allAtom (.float (.fromOperand unit) endian) (value :: .int size :: rest) =
      (BinaryFloat.encode width endian value).map (·, rest) := by
  change (do
    let (bits, tail) ← (segmentWidth (.int size) unit).map (fun n => (some n, rest))
    let encoded ← BinaryFloat.encode (bits.getD 64) endian value
    pure (encoded, tail)) = _
  rw [resolved]
  change (BinaryFloat.encode width endian value).bind (fun encoded => some (encoded, rest)) = _
  exact Option.map_eq_bind.symm

/-- The runtime's two default size atoms both select 64 bits. -/
theorem emit_float_default (allAtom unit atom : Nat) (endian : Endian)
    (value : FullVal) (rest : List FullVal) (defaultSize : atom = allAtom ∨ atom = atomUndefined) :
    BinSegment.emit allAtom (.float (.fromOperand unit) endian) (value :: .atom atom :: rest) =
      (BinaryFloat.encode 64 endian value).map (·, rest) := by
  have resolved :
      (if atom = allAtom || atom = atomUndefined then some (none, rest) else none :
        Option (Option Nat × List FullVal)) = some (none, rest) := by
    rcases defaultSize with h | h <;> simp [h]
  change (do
    let (bits, tail) ← (if atom = allAtom || atom = atomUndefined then some (none, rest) else none :
      Option (Option Nat × List FullVal))
    let encoded ← BinaryFloat.encode (bits.getD 64) endian value
    pure (encoded, tail)) = _
  rw [resolved]
  change (BinaryFloat.encode 64 endian value).bind (fun encoded => some (encoded, rest)) = _
  exact Option.map_eq_bind.symm

/-- A binary64 operand at any other explicit width fails the IEEE encoder. -/
theorem float_segment_rejects_width (allAtom unit width : Nat) (endian : Endian)
    (value : UInt64) (size : Int) (rest : List FullVal)
    (resolved : segmentWidth (.int size) unit = some width)
    (not16 : width ≠ 16) (not32 : width ≠ 32) (not64 : width ≠ 64) :
    BinSegment.emit allAtom (.float (.fromOperand unit) endian) (.floatBits value :: .int size :: rest) = none := by
  rw [emit_float_explicit allAtom unit width endian (.floatBits value) size rest resolved]
  have rejected : BinaryFloat.encode width endian (.floatBits value) = none := by
    unfold BinaryFloat.encode
    change (some value.toNat).bind _ = none
    simp only [Option.bind_some]
    rfl
  simp [rejected]

/-- Link a dynamic float followed by a dynamic binary. The source program's
four operand slots and the success and failure return slots stay symbolic. -/
theorem float_binary_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit floatUnit binUnit : U32) (little : Bool)
    (value width binary binWidth result onMiss : ssa.ValId) :
    let segments : alloc.vec.Vec ssa.BsSegment := alloc.vec.Vec.from
      [⟨.Float, floatUnit, if little then 2#u32 else 0#u32, alloc.vec.Vec.new _⟩,
       ⟨.Binary, binUnit, 0#u32, alloc.vec.Vec.new _⟩] (by scalar_tac)
    let args := alloc.vec.Vec.from [value, width, binary, binWidth] (by scalar_tac)
    let core := binaryCreateProgram p f b unit segments args result onMiss
    ∃ tables rows,
      LiftSsaExt.program core external = some (.extended tables rows) ∧ LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsCreateBin
          [.float (.fromOperand floatUnit.val) (if little then .little else .big),
           .bits (.fromOperand binUnit.val)],
          args.val.map (CoreToFullSsa.operand b.params.val), [CoreToFullSsa.slot b.params.val result],
          some 2⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val result]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val onMiss]))) := by
  intro segments args core
  let suffix : alloc.vec.Vec ssa.BsSegment := alloc.vec.Vec.from
    [⟨.Binary, binUnit, 0#u32, alloc.vec.Vec.new _⟩] (by scalar_tac)
  have translated : LiftSsaExt.prim p.atom_table.val (.BsCreateBin unit suffix) =
    some (.reference (.bsCreateBin [.bits (.fromOperand binUnit.val)])) := rfl
  exact binary_create_link p f b external unit segments args result onMiss
    (LiftSsaExt.prim_create_float_prefix little rfl translated)

end BeamcProofs.Sim.BeamToSsa.LiftVertical
