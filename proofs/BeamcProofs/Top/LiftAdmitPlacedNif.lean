import BeamcProofs.Top.LiftAdmitPlaced
import BeamcProofs.Top.LiftNifStart

/-! **The `placed` field of `nif_start` (179, NIFSTART-PLACED (b)).** A `-nifs` stub's `nif_start`
lowers to one `nifStart` of the stub `M:F/A`. With no NIF loaded the source steps to the next
instruction with no event and the placement continues as `LiftNifStart.placed_unloaded`'s local
site; with one loaded the case is `PlacedInputs.nifStartLoaded` (NIFSTART-ADMIT, K2 #1773). An
unloaded `nif_start` never stops. -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric

/-- The source image of a `nifStart` is the `nifStart` itself: record resolution, closure-name
canonicalization and the closure tail fold leave it unchanged. -/
theorem image_nifStart {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {point : Point} {m f : Nat} {args : List FullBeam.Src} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.nifStart m f args)) instruction) :
    instruction = .reference (.nifStart m f args) := by
  rw [image]
  simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
    LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords]

/-- **`nif_start` (179)**: unloaded, the local site of `LiftNifStart.placed_unloaded`; loaded,
`PlacedInputs.nifStartLoaded`. -/
theorem placed_nifStart : PlacedOk LiftAdmit.specNifStart := by
  intro pi World runtime core _inst real lifted folded entry setting allowed noApply tailBif noHandlers uncaught
    empty safe s t reached agree site ins first rest instruction found op shape lowered image fetched
  simp only [LiftAdmit.specNifStart, LiftAdmit.nifStartShape] at op shape
  obtain ⟨is, ref, pieces⟩ := f0_lowered_reference (List.mem_map.mpr ⟨_, LiftAdmit.mem_nifStart, op.symm⟩)
    (by simp [LiftAdmit.dataOpcodes, op]) lowered
  obtain ⟨m, f, args, rfl⟩ := lowered_nif_start op shape ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  have isNif := image_nifStart image
  subst isNif
  cases loadedSrc : nifLoadedAt runtime s.process.world (.atom m) (.atom f) (.int args.length) with
  | true =>
    exact pi.nifStartLoaded runtime core real lifted folded entry setting allowed noApply tailBif noHandlers
      uncaught empty safe s t reached agree site ins m f args found op shape ref fetched loadedSrc
  | false =>
    have step : LiftGuard.sourceStep runtime folded s = .next [] s.advance := by
      rw [LiftGuard.source_fetch_reference runtime folded s fetched]
      simp [FullBeam.exec, loadedSrc]
    refine ⟨fun _ _ _ => ?_, fun noNext => (noNext _ _ step).elim⟩
    obtain ⟨mEq, fEq, lenEq, narrow, valsFit, rowsFit⟩ :=
      pi.nifStartSite runtime core real lifted folded s.frame t.frame ins m f args setting allowed tailBif site
        found op shape ref
    have opcode16 : ins.opcode = 179#u16 := UScalar.eq_of_val_eq (by simpa using op)
    obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
      (by rw [opcode16]; with_unfolding_all decide)
    have nextPc := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
    have sClear := (f0Unhandled runtime core real lifted folded entry setting allowed noHandlers empty s reached).1
    have sUncaught : s.frame.caught = none := f0_uncaught setting allowed noHandlers uncaught empty reached
    have noHandler : site.state.hstack.val = [] := by
      have rows := site.handlers.1
      rw [sUncaught, sClear] at rows
      simp only [Option.map_none, Option.toList_none, List.append_nil, List.forall₂_nil_left_iff,
        List.reverse_eq_nil_iff] at rows
      exact rows
    have world : s.process.world = t.process.world := by
      have := congrArg (·.world) agree.process
      simpa using this
    have unloaded : nifLoadedAt runtime t.process.world (.atom site.lifted.input.mc.mod_atom.val)
        (.atom site.state.fi.fun_atom.val) (.int (site.state.fi.arity.val : Int)) = false := by
      rw [← world, ← mEq, ← fEq, ← lenEq]
      exact loadedSrc
    have fits := pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site
    exact ⟨none, .placed site (LiftNifStart.placed_unloaded site setting.links (pi.inputs.uniqueIds core real)
      fits stopAt within found opcode16 narrow noHandler valsFit rowsFit step nextPc unloaded)⟩

end BeamcProofs.Top.LiftF0Sites
