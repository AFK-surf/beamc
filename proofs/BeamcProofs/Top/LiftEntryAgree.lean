import BeamcProofs.Top.LiftCalleeEntry
import BeamcProofs.Top.LiftCoverageRest
import BeamcProofs.Top.LiftHopF0Closed

/-! # The booted entry agrees (G2b, `EntryAgreeAll`)

A booted call and a call of the same export enter the same two frames. `calleeEntry_real` gives the landing of a called
export in any module of the program: the target runs the synthetic entry row, silently, into the block of the
function's entry label. Here the call has no caller, so nothing is saved. -/

namespace BeamcProofs.Top.LiftEntryAgree

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Opt.FullPassSound (ExportedCall)

/-- **G2b**, for every program of the shape. -/
theorem entry_agree_all : LiftCoverageRest.EntryAgreeAll := by
  intro World runtime core _ real lifted folded setting shape bifs input built call process start s boot entryAt _
  obtain ⟨spc, sourceExport, rfl⟩ := boot
  obtain ⟨tpc, targetExport, rfl⟩ : ∃ tpc, input.exports call.modAtom call.funAtom call.args.length =
      .function tpc ∧ s = ⟨call.modAtom, tpc⟩ := by
    unfold ExportedCall.entry at entryAt
    split at entryAt
    · cases found : input.exports call.modAtom call.funAtom call.args.length with
      | function tpc =>
        rw [found] at entryAt
        exact ⟨tpc, rfl, (Option.some.inj entryAt).symm⟩
      | builtin => rw [found] at entryAt; cases entryAt
      | undefined => rw [found] at entryAt; cases entryAt
    · cases entryAt
  obtain ⟨id, g, _, _, _, selected, calleeAt, _, _⟩ := LiftMixed.real_export_callee built targetExport
  obtain ⟨sourcePc, targetPc, resolves⟩ :=
    importResolvesExport_real uniqueIds setting (exportsNotBuiltin_of_shape real shape bifs) selected
  -- both tables name one PC each
  obtain rfl : sourcePc = spc := by
    have named := resolves.2.2.1
    rw [setting.fold] at named
    exact Export.function.inj (named.symm.trans sourceExport)
  obtain rfl : targetPc = tpc := by
    obtain ⟨_, linkedAt, -, -⟩ := resolves.2.1
    exact congrArg Prod.snd (Option.some.inj (linkedAt.symm.trans calleeAt))
  obtain ⟨body, count, path, paired, -⟩ := calleeEntry_real
    (exportEntryF0_of atomMapLinkedF0 BootExportNarrow.labelsUniqueF0) uniqueIds setting shape.codeFits resolves
    call.args rfl
  obtain ⟨events, landed, steps, quiet, frameEq, stackEq, processEq⟩ :=
    LiftMixed.LandingPrefix.run ⟨count, path⟩ runtime (State.initial ⟨call.modAtom, targetPc⟩ process call.args) rfl
  refine ⟨events, landed, steps, quiet, ⟨?_, ?_, ?_⟩⟩
  · rw [frameEq]
    rcases paired with site | pending
    · exact .inl site
    · exact .inr (.inr (.inl pending))
  · rw [stackEq]
    exact .nil
  · rw [processEq]
    rfl

end BeamcProofs.Top.LiftEntryAgree
