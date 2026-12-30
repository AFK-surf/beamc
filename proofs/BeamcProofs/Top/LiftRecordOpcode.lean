import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftOpcodeOrigin

/-! # Which opcodes start with a record primitive (G4 `record` family)

`record_opcode`: a lowering that starts with a primitive of the `record` family comes from
`update_record` 181, `get_record_elements` 188, `put_record` 189 or `get_record_field` 191. So a
condition on those opcodes' operands is a condition on the bytecode, not on placements.
-/

namespace BeamcProofs.Top.LiftRecordOpcode

open Aeneas Aeneas.Std beamc_core Spec
open BeamcProofs.Spec.FullMachine hiding callExt callLocal
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs

set_option maxHeartbeats 2000000

/-- The primitives of the `record` family. -/
def RecordPrim : Prim → Prop
  | .putRecord .. | .updateRecord .. | .getRecordElements .. | .getRecordField .. | .updateNativeRecord ..
  | .createRecord .. | .createRecordPending .. => True
  | _ => False

/-- A reference instruction that runs a record primitive. -/
def RecordInstr : FullBeam.Instr → Prop
  | .exec op _ _ _ => RecordPrim op
  | _ => False

/-- **Only the opcodes 181, 188, 189 and 191 start with a record primitive**
(`LiftOpcodeOrigin.lowered_origin`). -/
theorem record_opcode {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (low : Frontend.lowerInstruction ctx pc ins = some l) {first : FullBeam.Instr} (head : l.head? = some first)
    (record : RecordInstr first) :
    ins.opcode.val = 181 ∨ ins.opcode.val = 188 ∨ ins.opcode.val = 189 ∨ ins.opcode.val = 191 := by
  have origin := LiftOpcodeOrigin.lowered_origin low head
  cases first with
  | exec op _ _ _ => cases op <;> first | exact False.elim record | exact origin
  | _ => exact False.elim record

/-- A record source instruction is the image of a lowered record instruction. -/
theorem image_record {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {point : Point} {f : FullBeam.Instr} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference f) instruction) (family : instrFamily instruction = .record) :
    RecordInstr f := by
  unfold SourceImage at image
  cases f with
  | exec op a w fl =>
    cases op
    case makeFun f =>
      exfalso
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      cases h : LiftSourceNames.canonicalPrimitive real.names (.makeFun f) with
      | none =>
        rw [h] at image
        subst image
        cases family
      | some mapped =>
        rw [h] at image
        subst image
        cases f <;> simp only [LiftSourceNames.canonicalPrimitive, Option.map_eq_some_iff,
          Option.some.injEq] at h
        all_goals first
          | (subst h; cases family; done)
          | (obtain ⟨_, _, rfl⟩ := h; cases family)
    all_goals first
      | exact trivial
      | (exfalso; subst image; cases family)
  | callFun fn args mode =>
    exfalso
    simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
    subst image
    unfold LiftIndirect.foldInstruction at family
    split at family
    · split at family <;> cases family
    · cases family
  | _ => exfalso; subst image; cases family

end BeamcProofs.Top.LiftRecordOpcode
