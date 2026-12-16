import BeamcProofs.Top.LiftAdmitPlaced
import BeamcProofs.Top.LiftB0Select

/-! **`select_val` (59) at a frame placement, for the admission table** (tests family, F-B).

`select_val` has no reference lowering: only the extended source decodes it
(`LiftGuard.decodeSelect`, `lowered_select_val`). On an x register with table keys
(`LiftB0Select.SwitchKeys`) the lifter closes the row with one `Switch`, and the placed pair is the
table dispatch site (`LiftB0Select.select_val_site`). The source select always jumps when it reads
its operands (`FullMachine.jump` never stops), so a placed `select_val` never stops: under
`SafeFrom` it continues. -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open private lowerSingle lowerComparison comparison lowerBits lowerStructured lowerFloat lowerBitsExtra lowerRecords
  lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions
open private decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard

variable {World : Type}

/-- `select_val` has no reference lowering: only the extended source decodes it. -/
theorem lower_select_val_none {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {r f : U32} {entries : alloc.vec.Vec beamc_core.beam.BeamArg} (op : ins.opcode.val = 59)
    (args : ins.args.val = [.XReg r, .Label f, .List entries]) :
    Frontend.lowerInstruction ctx pc ins = none := by
  simp [Frontend.lowerInstruction, op, args, lowerSingle, lowerComparison, comparison, lowerBits, lowerStructured,
    lowerFloat, lowerBitsExtra, lowerRecords, lowerFrameAndTypes]

/-- On `select_val`, `lowerSource` succeeds only through `decodeSelect`, to one `.select`. -/
theorem lowered_select_val {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {l : List LiftGuard.SourceInstruction} {r f : U32} {entries : alloc.vec.Vec beamc_core.beam.BeamArg}
    (op : ins.opcode.val = 59) (args : ins.args.val = [.XReg r, .Label f, .List entries])
    (lowered : LiftGuard.lowerSource ctx pc ins = some l) :
    ∃ select, LiftGuard.decodeSelect ctx ins = some select ∧ l = [.select select] := by
  have g : LiftGuard.decodeTypeGuard ctx ins = none := by
    simp [LiftGuard.decodeTypeGuard, decodeTypeGuardKind, op]
  have d : LiftGuard.decodeData ctx ins = none := by simp [LiftGuard.decodeData, op]
  have rz : LiftGuard.decodeRaise ctx ins = none := by simp [LiftGuard.decodeRaise, op]
  have t : LiftGuard.decodeTrim ins = none := by simp [LiftGuard.decodeTrim, op]
  simp only [LiftGuard.lowerSource, lower_select_val_none op args, g, d] at lowered
  cases sel : LiftGuard.decodeSelect ctx ins with
  | none => simp [sel, rz, t] at lowered
  | some select =>
    simp only [sel, Option.some.injEq] at lowered
    exact ⟨select, rfl, lowered.symm⟩

/-- The source image of a `.select` is the `.select` itself (records, closure names and the closure
tail fold touch only reference instructions). -/
theorem image_select {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core} {point : Point}
    {select : LiftGuard.SourceSelect} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.select select) instruction) : instruction = .select select := by
  rw [image]
  simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction, LiftSourceNames.resolveRecords]

/-- **A placed `select_val`** on an x register with table keys: a continuing site when the source
continues; it never stops (the select jumps whenever it reads its operands). -/
theorem placed_select_core (pi : PlacedInputs) {runtime : Runtime World} {core : ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {entry s t : State World}
    (setting : Setting runtime core real lifted folded) (_allowed : F0Only real)
    (tailBif : F0TailBif real)
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (reached : ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s)
    (site : FramePlacement core s.frame t.frame) {ins : beam.BeamInstr}
    {first : LiftGuard.SourceInstruction} {rest : List LiftGuard.SourceInstruction}
    {instruction : LiftGuard.SourceInstruction}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 59) {r f : U32} {entries : alloc.vec.Vec beam.BeamArg}
    (args : ins.args.val = [.XReg r, .Label f, .List entries]) (keys : LiftB0Select.SwitchKeys entries.val)
    (lowered : LiftGuard.lowerSource site.context s.frame.point.pc ins = some (first :: rest))
    (image : SourceImage real s.frame.point first instruction)
    (fetched : folded.fetch s.frame.point = some instruction) :
    PlacedOutcome runtime core lifted folded s t := by
  have notStuck := safe_not_stuck safe reached
  obtain ⟨select, decoded, pieces⟩ := lowered_select_val op args lowered
  simp only [List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  have isSelect := image_select image
  subst isSelect
  have opcode16 : ins.opcode = 59#u16 := UScalar.eq_of_val_eq (by simpa using op)
  have step := LiftGuard.source_fetch_select runtime folded s fetched
  refine ⟨fun events s' continues => ?_, fun noNext => ?_⟩
  · -- the source read its subject
    obtain ⟨_, _, operandIs, _, _⟩ := LiftB0Select.decode_select_val opcode16 args decoded
    rw [step] at continues
    unfold LiftGuard.SourceSelect.step at continues
    cases hv : select.operand.read s.frame.regs with
    | none => simp [hv] at continues
    | some value =>
      have read : s.frame.regs r.val = some value := by
        rw [operandIs] at hv; simpa [FullBeam.Src.read] using hv
      obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins
        found (by rw [opcode16]; with_unfolding_all decide)
      have regs := pi.inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
      have srcRange : r.val < site.state.lay.nx.val := regs (.XReg r) (by simp [args])
      exact LiftB0Select.select_val_site setting site (pi.inputs.uniqueIds core real)
        (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) stopAt within found
        opcode16 args keys srcRange decoded fetched read LiftHopGeneric.edgeArgsRead tailBif.codeFits
  · -- a select continues or is stuck
    exfalso
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [step] at hstep
      unfold LiftGuard.SourceSelect.step at hstep
      split at hstep
      · unfold FullMachine.jump at hstep
        split at hstep <;> cases hstep
      · cases hstep
    | blocked e s' =>
      rw [step] at hstep
      unfold LiftGuard.SourceSelect.step at hstep
      split at hstep
      · unfold FullMachine.jump at hstep
        split at hstep <;> cases hstep
      · cases hstep

end BeamcProofs.Top.LiftF0Sites
