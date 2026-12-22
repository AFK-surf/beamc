import BeamcProofs.Top.LiftTupleSetSite
import BeamcProofs.Top.LiftOpcodeOrigin
import BeamcProofs.Top.LiftFloatFamilySites
import BeamcProofs.Top.LiftHopF0Stops

/-! # `set_tuple_element` is a continuing site (`LIFT-COVER-NEW` / `LIFT-L4B`, F4: 67)

`tuple_set_sites`: from a clean entry of a `TupleSetProgram`, every state whose fetched source instruction
is a `tupleSet` and takes a continuing step is a continuing site. `tupleSet` is part of the family `arith`,
so this is not `FamilySites .arith`. `tuple_set_stops` is the stop case.
-/

namespace BeamcProofs.Top.LiftTupleSetFamily

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftCleanEntry
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

set_option maxHeartbeats 2000000

/-- The source image whose value is a `tupleSet` comes from that `tupleSet`. -/
theorem image_tuple_set {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {first : LiftGuard.SourceInstruction} {index : Nat} {a : List FullBeam.Src} {w : List Nat} {fl : Option Nat}
    (image : SourceImage real point first (.reference (.exec (.tupleSet index) a w fl))) :
    first = .reference (.exec (.tupleSet index) a w fl) := by
  unfold SourceImage at image
  cases first with
  | reference i =>
    cases i with
    | exec op a w fl =>
      cases op
      case makeFun f =>
        exfalso
        simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
        cases h : LiftSourceNames.canonicalPrimitive real.names (.makeFun f) with
        | none => rw [h] at image; cases image
        | some mapped =>
          rw [h] at image
          cases f <;> simp only [LiftSourceNames.canonicalPrimitive, Option.map_eq_some_iff,
            Option.some.injEq] at h
          all_goals first
            | (subst h; cases image; done)
            | (obtain ⟨_, _, rfl⟩ := h; cases image)
      all_goals first
        | exact image.symm
        | cases image
    | callFun fn args mode =>
      exfalso
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      unfold LiftIndirect.foldInstruction at image
      split at image
      · split at image <;> cases image
      · cases image
    | _ => cases image
  | _ => cases image

/-- What `tuple_set_sites` needs of the program: conditions on its bytecode alone. -/
structure TupleSetProgram (prog : BeamcCore.Lift.beam.BeamProgram) : Prop extends PlainBytecode prog where
  /-- `DST-PLAIN`: the tuple register is a plain X or Y register, not a typed one. -/
  plain : ∀ m ∈ prog.modules.val, ∀ ins ∈ m.code.val, ins.opcode.val = 67 →
    ∀ dst, ins.args.val[1]? = some dst → ∀ r isY ty, dst ≠ .TypedReg r isY ty
  /-- The index fits in 32 bits (`beam/validate.rs` `narrowed_positions`, position 2). -/
  indexFits : ∀ m ∈ prog.modules.val, ∀ ins ∈ m.code.val, ins.opcode.val = 67 →
    ∀ index : U64, ins.args.val[2]? = some (.Unsigned index) → index.val ≤ U32.max

/-- `set_tuple_element` that is not stuck continues. -/
theorem tuple_set_outcome {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World)
    (setting : Setting runtime core real lifted folded) (fits : TupleSetProgram real.beam)
    (clean : CleanEntry entry) (s t : State World) {index : Nat} {a : List FullBeam.Src}
    {w : List Nat} {fl : Option Nat}
    (reached : Reachable (LiftGuard.sourceStep runtime folded) entry s)
    (fetched : folded.fetch s.frame.point = some (.reference (.exec (.tupleSet index) a w fl)))
    (agree : StatesAgree core lifted s t)
    (moves : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    ExecOutcome runtime folded lifted core s t := by
  obtain ⟨-, active⟩ := placed_at_exec placementPieces setting (caughtInv_reachable setting clean reached) agree
    fetched (by simp [primFamily])
  rcases active with placed | label
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched
        (by simp [instrFamily, primFamily])
    have below := registersBelow runtime core real lifted folded s t ins setting site stop stopAt within found
    obtain ⟨inModule, xNarrow, -⟩ := placed_layout setting fits.toPlainBytecode site
    obtain rfl := image_tuple_set image
    obtain ⟨l, low, rfl⟩ := float_lowered lowered
    have op : ins.opcode.val = 67 := LiftOpcodeOrigin.lowered_origin low
      (first := .exec (.tupleSet index) a w fl) rfl
    have member := List.mem_of_getElem? found
    exact LiftTupleSetSite.set_tuple_element_decoded setting site (placed_immediates setting fits.recordFree site)
      stopAt within found op below xNarrow (fits.plain _ inModule ins member op)
      (fits.indexFits _ inModule ins member op) low fetched
      (fun single => inBlock runtime core real lifted folded s t ins (.reference (.exec (.tupleSet index) a w fl))
        setting site found (by subst single; simpa using lowered)) agree.process moves
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    cases jumpFamily

/-- **`set_tuple_element` is a continuing site** (C3). -/
theorem tuple_set_sites {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World)
    (setting : Setting runtime core real lifted folded) (fits : TupleSetProgram real.beam)
    (clean : CleanEntry entry) (s t s' : State World) (events : Trace) {index : Nat} {a : List FullBeam.Src}
    {w : List Nat} {fl : Option Nat}
    (reached : Reachable (LiftGuard.sourceStep runtime folded) entry s)
    (fetched : folded.fetch s.frame.point = some (.reference (.exec (.tupleSet index) a w fl)))
    (agree : StatesAgree core lifted s t)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, ContinuingSite runtime folded lifted core s t width :=
  (tuple_set_outcome runtime core real lifted folded entry setting fits clean s t reached fetched agree
    (ne_stuck_of_next moves)).continuing

/-- The `stops` clause of `LiftReverse.Coverage` at `set_tuple_element` (G5). -/
theorem tuple_set_stops {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World)
    (setting : Setting runtime core real lifted folded) (fits : TupleSetProgram real.beam)
    (clean : CleanEntry entry) (s t : State World) {index : Nat} {a : List FullBeam.Src}
    {w : List Nat} {fl : Option Nat}
    (reached : Reachable (LiftGuard.sourceStep runtime folded) entry s)
    (fetched : folded.fetch s.frame.point = some (.reference (.exec (.tupleSet index) a w fl)))
    (agree : StatesAgree core lifted s t)
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) :=
  (tuple_set_outcome runtime core real lifted folded entry setting fits clean s t reached fetched agree
    (LiftF0Sites.safe_not_stuck safe reached)).stop agree noNext

end BeamcProofs.Top.LiftTupleSetFamily
