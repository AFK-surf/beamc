import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftGuard

/-! **`select_val` (59) and `select_tuple_arity` (60) lower only through the extended source** (tests family, F-B): the reference
front end has no branch for it, and of the extended decoders only `decodeSelect` takes it. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftSelectLower

open Aeneas Aeneas.Std BeamcProofs.Spec
open BeamcProofs.Sim.BeamToSsa
open private lowerSingle lowerComparison comparison lowerBits lowerStructured lowerFloat lowerBitsExtra
  lowerRecords lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions
open private decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-- `select_val` / `select_tuple_arity` have no reference lowering: only the extended source decodes it. -/
theorem lower_select_val_none {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {r f : U32} {entries : alloc.vec.Vec beamc_core.beam.BeamArg} (op : ins.opcode.val = 59 ∨ ins.opcode.val = 60)
    (args : ins.args.val = [.XReg r, .Label f, .List entries]) :
    Frontend.lowerInstruction ctx pc ins = none := by
  rcases op with op | op <;>
  simp [Frontend.lowerInstruction, op, args, lowerSingle, lowerComparison, comparison, lowerBits, lowerStructured,
    lowerFloat, lowerBitsExtra, lowerRecords, lowerFrameAndTypes]

/-- On `select_val` / `select_tuple_arity`, `lowerSource` succeeds only through `decodeSelect`, to one `.select`. -/
theorem lowered_select_val {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {l : List LiftGuard.SourceInstruction} {r f : U32} {entries : alloc.vec.Vec beamc_core.beam.BeamArg}
    (op : ins.opcode.val = 59 ∨ ins.opcode.val = 60) (args : ins.args.val = [.XReg r, .Label f, .List entries])
    (lowered : LiftGuard.lowerSource ctx pc ins = some l) :
    ∃ select, LiftGuard.decodeSelect ctx ins = some select ∧ l = [.select select] := by
  have g : LiftGuard.decodeTypeGuard ctx ins = none := by
    rcases op with op | op <;> simp [LiftGuard.decodeTypeGuard, decodeTypeGuardKind, op]
  have d : LiftGuard.decodeData ctx ins = none := by
    rcases op with op | op <;> simp [LiftGuard.decodeData, op]
  have rz : LiftGuard.decodeRaise ctx ins = none := by
    rcases op with op | op <;> simp [LiftGuard.decodeRaise, op]
  have t : LiftGuard.decodeTrim ins = none := by
    rcases op with op | op <;> simp [LiftGuard.decodeTrim, op]
  simp only [LiftGuard.lowerSource, lower_select_val_none op args, g, d] at lowered
  cases sel : LiftGuard.decodeSelect ctx ins with
  | none => simp [sel, rz, t] at lowered
  | some select =>
    simp only [sel, Option.some.injEq] at lowered
    exact ⟨select, rfl, lowered.symm⟩

end BeamcProofs.Sim.BeamToSsa.LiftSelectLower
