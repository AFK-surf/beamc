import BeamcProofs.Sim.BeamToSsa.LiftBinaryCreateRows

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Aeneas Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted

/-- Both append descriptors copy the entire bitstring if its length is
aligned, regardless of the value in the size slot. -/
theorem emit_append_whole (allAtom unit : Nat) (bits : BitSlice)
    (ignored : FullVal) (suffix : List FullVal) :
    BinSegment.emit allAtom (.bits (.wholeFromOperand unit)) (.bitstring bits :: ignored :: suffix) =
      (if bits.bits.length % max 1 unit = 0 then some (bits, suffix) else none) :=
  rfl

/-- The production source decoder uses a single value operand for append.
CoreSSA also carries the size slot, which must be present and is ignored. -/
theorem emit_append_matches_source (allAtom unit : Nat) (value ignored : FullVal)
    (suffix : List FullVal) :
    BinSegment.emit allAtom (.bits (.wholeFromOperand unit)) (value :: ignored :: suffix) =
      BinSegment.emit allAtom (.bits (.defaultSize unit)) (value :: suffix) := by
  cases value <;> rfl

theorem emit_append_missing_size (allAtom unit : Nat) (value : FullVal) :
    BinSegment.emit allAtom (.bits (.wholeFromOperand unit)) [value] = none := by
  cases value <;> rfl

/-- Removing the ignored slot gives the source append semantics for any
remaining descriptors, including failure in the prefix or the suffix. -/
theorem build_append_matches_source (allAtom unit : Nat) (value ignored : FullVal)
    (descriptors : List BinSegment) (args : List FullVal) :
    BinSegment.build allAtom (.bits (.wholeFromOperand unit) :: descriptors) (value :: ignored :: args) =
      BinSegment.build allAtom (.bits (.defaultSize unit) :: descriptors) (value :: args) := by
  simp only [BinSegment.build, emit_append_matches_source]

/-- Link either production append descriptor followed by a sized binary.
The ignored size stays in the instruction's four-operand calling convention,
and the two return rows are installed at the actual success and failure PCs. -/
theorem append_binary_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit appendUnit flags binUnit : U32) (privateAppend : Bool)
    (input ignored binary binSize result onMiss : ssa.ValId) :
    let segments : alloc.vec.Vec ssa.BsSegment := alloc.vec.Vec.from
      [⟨if privateAppend then .PrivateAppend else .Append, appendUnit, flags, alloc.vec.Vec.new _⟩,
       ⟨.Binary, binUnit, 0#u32, alloc.vec.Vec.new _⟩] (by scalar_tac)
    let args := alloc.vec.Vec.from [input, ignored, binary, binSize] (by scalar_tac)
    let core := binaryCreateProgram p f b unit segments args result onMiss
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧ LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsCreateBin
          [.bits (.wholeFromOperand appendUnit.val), .bits (.fromOperand binUnit.val)],
          args.val.map (CoreToFullSsa.operand b.params.val), [CoreToFullSsa.slot b.params.val result],
          some 2⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val result]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.retMany [CoreToFullSsa.operand b.params.val onMiss]))) := by
  intro segments args core
  let suffix : alloc.vec.Vec ssa.BsSegment := alloc.vec.Vec.from
    [⟨.Binary, binUnit, 0#u32, alloc.vec.Vec.new _⟩] (by scalar_tac)
  have translated : LiftSsaExt.prim (.ofProgram p) (.BsCreateBin unit suffix) =
    some (.reference (.bsCreateBin [.bits (.fromOperand binUnit.val)])) := rfl
  exact binary_create_link p f b external unit segments args result onMiss
    (LiftSsaExt.prim_create_append_prefix privateAppend rfl translated)

end BeamcProofs.Sim.BeamToSsa.LiftVertical
