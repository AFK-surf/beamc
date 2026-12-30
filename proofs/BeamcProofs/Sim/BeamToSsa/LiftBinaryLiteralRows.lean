import BeamcProofs.Sim.BeamToSsa.LiftBinaryCreateRows

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Aeneas Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted

/-- Inline bytes leave the operand list for all subsequent descriptors
untouched, including when a subsequent segment fails. -/
theorem build_literal_prefix (allAtom : Nat) (bytes : List UInt8)
    (suffix : List BinSegment) (args : List FullVal) :
    BinSegment.build allAtom (.string bytes :: suffix) args =
      (BinSegment.build allAtom suffix args).map ((BitSlice.ofBytes bytes).bits ++ ·) := by
  cases built : BinSegment.build allAtom suffix args <;>
    simp [BinSegment.build, BinSegment.emit, built]

/-- Link inline bytes followed by a signed integer and a binary.
Both dynamic sizes and operands are symbolic. The inline descriptor
does not require an extra operand or change the ordinary failure PC. -/
theorem literal_integer_binary_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit strUnit strFlags intUnit binUnit : U32)
    (bytes : alloc.vec.Vec U8) (little : Bool)
    (integer intSize binary binSize result onMiss : ssa.ValId)
    (fits : bytes.val.length < 2 ^ 32) (aligned : (bytes.val.length * 8) % max 1 strUnit.val = 0) :
    let suffix : alloc.vec.Vec ssa.BsSegment := alloc.vec.Vec.from
      [⟨.Integer, intUnit, if little then 6#u32 else 4#u32, alloc.vec.Vec.new _⟩,
       ⟨.Binary, binUnit, 0#u32, alloc.vec.Vec.new _⟩] (by scalar_tac)
    let segments := alloc.vec.Vec.from (⟨.String, strUnit, strFlags, bytes⟩ :: suffix.val) (by
      change 3 ≤ Usize.max
      scalar_tac)
    let args := alloc.vec.Vec.from [integer, intSize, binary, binSize] (by scalar_tac)
    let core := binaryCreateProgram p f b unit segments args result onMiss
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧ LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsCreateBin
          [.string (bytes.val.map fun byte => UInt8.ofNat byte.val),
           .integer (.fromOperand intUnit.val) (if little then .little else .big),
           .bits (.fromOperand binUnit.val)],
          args.val.map (CoreToFullSsa.operand b.params.val), [CoreToFullSsa.slot b.params.val result],
          some 2⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val result]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val onMiss]))) := by
  intro suffix segments args core
  have translated : LiftSsaExt.prim (.ofProgram p) (.BsCreateBin unit suffix) =
      some (.reference (.bsCreateBin
        [.integer (.fromOperand intUnit.val) (if little then .little else .big),
         .bits (.fromOperand binUnit.val)])) := by
    cases little <;> rfl
  exact binary_create_link p f b external unit segments args result onMiss
    (LiftSsaExt.prim_create_literal_prefix rfl fits aligned translated)

end BeamcProofs.Sim.BeamToSsa.LiftVertical
