import BeamcProofs.Top.LiftHop.BsMatchTail

/-!
G4-bsmatch: the target rows of the `integer` / `binary` / `skip` commands of a `bs_match` piece.
The reference projection has no row for `BsGet` / `BsSkip`; the extended projection lowers them to
the source's primitives (`LiftSsaExt.prim`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- A binary read row lowers to the reference `bsGetBinary` primitive. -/
theorem get_binary_lowered {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Binary unit flags) args none)
      (CoreToFullSsa.programLink core) = some body) :
    body = .reference (.prim ⟨.bsGetBinary unit.val, args.val.map (CoreToFullSsa.operand entry),
      dsts.val.map (CoreToFullSsa.slot entry), none⟩) := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

/-- An integer read row lowers to the reference `bsGetInteger` primitive with the flags' byte
order and signedness. -/
theorem get_integer_lowered {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Integer unit flags) args none)
      (CoreToFullSsa.programLink core) = some body) :
    body = .reference (.prim ⟨.bsGetInteger unit.val (CoreToFullSsa.flagEndian flags) (flags.val.testBit 2),
      args.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry), none⟩) := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

/-- An integer skip row lowers to the extended `bsSkipInteger` primitive. -/
theorem skip_integer_lowered {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry
      (.Prim (alloc.vec.Vec.new ssa.ValId) (.BsSkip .Integer unit flags) args none)
      (CoreToFullSsa.programLink core) = some body) :
    body = .primitive (.bsSkipInteger unit.val) (args.val.map (CoreToFullSsa.operand entry)) [] none := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

end BeamcProofs.Sim.BeamToSsa.LiftMixed
