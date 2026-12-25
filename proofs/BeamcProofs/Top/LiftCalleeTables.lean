import BeamcProofs.Top.LiftAdmitPlacedCall
import BeamcProofs.Top.LiftCalleeMatched
import BeamcProofs.Top.LiftClosureTables
import BeamcProofs.Top.LiftFamilySites
import BeamcProofs.Top.LiftHopF0Closed

/-! # An indirect call goes to paired outcomes on both sides of a real lift (G4 `call`)

`goes_transfer`: whatever the source's tables say an indirect call runs (`Goes`), the lifted program's tables say the
same, up to the entry of the code it goes to, and the two entries are a callee entry (`CalleeOutcomes`). It needs only
the shape of the program and the runtime's BIF names. -/

namespace BeamcProofs.Top.LiftCalleeTables

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}

/-- The closure and export tables of a program of the shape. -/
theorem tables_of_shape (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) : ClosureTables real lifted folded :=
  closureTables_of_tabled setting shape.tabled shape.modulesFit shape.ranges
    (exportsNotBuiltin_of_shape real shape bifs)

/-- `LocalEntry` for a program of the shape: a local fun is entered at its lambda on both sides. -/
theorem localEntry_of_shape (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (tables : ClosureTables real lifted folded) : LocalEntry core lifted folded := by
  intro m index spc tpc arity free args width srcHit tgtHit
  obtain ⟨_, linkFuns, _, sourceAt, inBounds, -⟩ := tables
  exact calleeEntry_local BootExportNarrow.labelsUniqueF0 funTDecodedF0 uniqueIds setting shape.codeFits shape.ranges
    inBounds (linkFuns _ _ _ tgtHit) (sourceAt _ _ _ _ _ srcHit) args width

/-- **Where an indirect call goes on the source, it goes on the target.** -/
theorem goes_transfer (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) {values : List FullVal}
    {callee : LiftIndirect.Callee} {outcome : LiftIndirect.Outcome}
    (goes : Goes runtime folded.tables.exports folded.tables.funs values callee outcome) :
    ∃ targetOutcome, CalleeOutcomes core lifted outcome targetOutcome ∧
      Goes runtime lifted.tables.exports lifted.tables.funs values callee targetOutcome := by
  have tables := tables_of_shape setting shape bifs
  have localEntry := localEntry_of_shape setting shape tables
  have exportEntry : ExportEntryF0 := exportEntryF0_of atomMapLinkedF0 BootExportNarrow.labelsUniqueF0
  have notBuiltin := exportsNotBuiltin_of_shape real shape bifs
  obtain ⟨signatures, _, classes, _, _, reverse⟩ := tables
  cases goes with
  | builtin target exported notApply =>
    exact ⟨_, .builtin _ _ _,
      (LiftB0Resolve.builtin_transfer (srcFuns := folded.tables.funs) target exported notApply classes).2⟩
  | resolved resolves =>
    cases outcome with
    | enter entry passed =>
      obtain ⟨targetEntry, _, targetResolves⟩ := LiftB0Resolve.resolution_transfer resolves signatures classes
      exact ⟨_, .enter (calleeEntry_of_resolutions exportEntry uniqueIds setting shape.codeFits notBuiltin localEntry
        resolves targetResolves), .resolved targetResolves⟩
    | fault exc =>
      exact ⟨_, .fault exc, .resolved (LiftB0Resolve.resolution_transfer_fault resolves classes reverse)⟩
    | builtin _ _ _ => cases resolves
    | unwrapped cost evs inner =>
      cases inner with
      | enter entry passed =>
        obtain ⟨targetEntry, _, targetResolves⟩ :=
          LiftB0Resolve.resolution_transfer_unwrapped_enter resolves signatures classes
        exact ⟨_, .unwrapped cost evs (.enter (calleeEntry_of_unwrapped exportEntry uniqueIds setting shape.codeFits
          notBuiltin localEntry resolves targetResolves)), .resolved targetResolves⟩
      | fault exc =>
        exact ⟨_, .unwrapped cost evs (.fault exc), .resolved (LiftB0Resolve.resolution_transfer_unwrapped_other
          (by intro _ _ h; cases h) resolves classes reverse)⟩
      | builtin m f args =>
        exact ⟨_, .unwrapped cost evs (.builtin m f args), .resolved
          (LiftB0Resolve.resolution_transfer_unwrapped_other (by intro _ _ h; cases h) resolves classes reverse)⟩
      | unwrapped _ _ _ =>
        cases resolves with
        | appliedUnwrap _ unwraps | closureUnwrap _ unwraps => cases unwraps

end BeamcProofs.Top.LiftCalleeTables
