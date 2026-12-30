import BeamcProofs.Sim.BeamToSsa.LiftBinaryCreateRows

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Aeneas Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted

def utfBinaryDescriptors (utf16Little utf32Little : Bool) (binUnit : U32) :
    alloc.vec.Vec ssa.BsSegment :=
  alloc.vec.Vec.from
    [⟨.Utf8, 1#u32, 0#u32, alloc.vec.Vec.new _⟩,
     ⟨.Utf16, 1#u32, if utf16Little then 2#u32 else 0#u32, alloc.vec.Vec.new _⟩,
     ⟨.Utf32, 1#u32, if utf32Little then 2#u32 else 0#u32, alloc.vec.Vec.new _⟩,
     ⟨.Binary, binUnit, 0#u32, alloc.vec.Vec.new _⟩] (by scalar_tac)

/-- The character encoders receive the same value slots as the BEAM source
decoder. The final binary still receives both its value and its size. -/
theorem utf_binary_operand_layout {α : Type} (utf16Little utf32Little : Bool) (binUnit : U32)
    (utf8 size8 utf16 size16 utf32 size32 binary binSize : α) :
    LiftSsaExt.createBinWithUtf (utfBinaryDescriptors utf16Little utf32Little binUnit).val
      [utf8, size8, utf16, size16, utf32, size32, binary, binSize] =
      some ([.utf8, .utf16 (if utf16Little then .little else .big),
        .utf32 (if utf32Little then .little else .big), .bits (.fromOperand binUnit.val)],
        [utf8, utf16, utf32, binary, binSize]) := by
  cases utf16Little <;> cases utf32Little <;> rfl

/-- A UTF-8 descriptor still requires both native operand slots. -/
theorem utf8_missing_size {α : Type} (unit flags : U32) (value : α) :
    LiftSsaExt.createBinWithUtf [⟨.Utf8, unit, flags, alloc.vec.Vec.new _⟩] [value] = none :=
  rfl

/-- The extended linker installs the UTF constructor and both return paths
using arbitrary argument slots, units, and independent UTF-16/32 byte orders. -/
theorem utf_binary_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit binUnit : U32) (utf16Little utf32Little : Bool)
    (utf8 size8 utf16 size16 utf32 size32 binary binSize result onMiss : ssa.ValId) :
    let descriptors := utfBinaryDescriptors utf16Little utf32Little binUnit
    let args := alloc.vec.Vec.from [utf8, size8, utf16, size16, utf32, size32, binary, binSize] (by scalar_tac)
    let core := binaryCreateProgram p f b unit descriptors args result onMiss
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧ LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsCreateBin
          [.utf8, .utf16 (if utf16Little then .little else .big),
           .utf32 (if utf32Little then .little else .big), .bits (.fromOperand binUnit.val)],
          [utf8, utf16, utf32, binary, binSize].map (CoreToFullSsa.operand b.params.val),
          [CoreToFullSsa.slot b.params.val result], some 2⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val result]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val onMiss]))) := by
  intro descriptors args core
  have legacy : LiftSsaExt.prim (.ofProgram p) (.BsCreateBin unit descriptors) = none := rfl
  let operand := CoreToFullSsa.operand b.params.val
  have normalized := utf_binary_operand_layout utf16Little utf32Little binUnit
    (operand utf8) (operand size8) (operand utf16) (operand size16)
    (operand utf32) (operand size32) (operand binary) (operand binSize)
  exact binary_create_link_with_operands p f b external unit descriptors args result onMiss
    (by
      unfold LiftSsaExt.primitiveWithOperands
      rw [legacy]
      change ((LiftSsaExt.createBinWithUtf descriptors.val (args.val.map operand)).bind
        fun (segments, operands) => some (LiftSsaExt.Primitive.reference (.bsCreateBin segments), operands)) = _
      rw [show LiftSsaExt.createBinWithUtf descriptors.val (args.val.map operand) = _ from normalized]
      rfl)

end BeamcProofs.Sim.BeamToSsa.LiftVertical
