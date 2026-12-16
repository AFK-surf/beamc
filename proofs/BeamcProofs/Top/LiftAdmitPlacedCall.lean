import BeamcProofs.Top.FunTablesDecoded
import BeamcProofs.Top.LiftAdmitPlaced
import BeamcProofs.Top.LiftLocalClosureEntry
import BeamcProofs.Top.ExportOrigin

/-! **The continuing half of `placed` for `call_fun` (75) / `call_fun2` (178)**, its callee inputs:
a closure call the source enters is entered by the target too (`LiftB0Resolve.resolution_transfer`
on the tables of `PlacedInputs.closureTables`), and the two entered frames are a callee entry
(`calleeEntry_of_resolutions`: exported funs through `ExportEntryF0`, local closures through
`calleeEntry_local`). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

/-- Every FunT entry of a decoded module names the entry label of a `func_info` of its arity, at
most 255 (`EntryTable`). -/
theorem funTDecodedF0 : FunTDecodedF0 := by
  intro bytes m decoded fe mem
  obtain ⟨ea, table, _, entries⟩ := DecodeProj.funs_entry_of_decoded decoded
  exact Frontend.entry_func_info_of_is_entry_small table (entries fe mem)

/-- **`LocalEntry` on the narrow build**, from the closure tables. -/
theorem localEntry_of_tables {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (tablesOk : LiftF0Sites.ClosureTablesF0)
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) (tailBif : F0TailBif real) :
    LocalEntry core lifted folded := by
  intro m index spc tpc arity free args width srcHit tgtHit
  obtain ⟨_, linkFuns, _, sourceAt, tables⟩ := tablesOk runtime core real lifted folded setting allowed tailBif
  have ranges : ∀ m ∈ real.beam.modules.val, LiftFuncRows.FunctionRanges m :=
    fun m mem => ((Narrow.check_narrow_ok tailBif.narrow).2.2.2 m mem).1
  exact calleeEntry_local BootExportNarrow.labelsUniqueF0 funTDecodedF0 uniqueIds setting tailBif.codeFits ranges
    tables (linkFuns _ _ _ tgtHit) (sourceAt _ _ _ _ _ srcHit) args width

/-- **A closure call the source enters, the target enters too, as a callee entry.** -/
theorem closure_enter (pi : LiftF0Sites.PlacedInputs) {World : Type} {runtime : Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) (tailBif : F0TailBif real)
    {values : List FullVal} {fn : FullVal} {entry : Point} {passed : List FullVal}
    (sourceResolves : LiftIndirect.Resolution folded.tables.exports folded.tables.funs values (.closure fn)
      (.enter entry passed)) :
    ∃ targetEntry : Point,
      LiftIndirect.Resolution lifted.tables.exports lifted.tables.funs values (.closure fn)
        (.enter targetEntry passed) ∧
      LiftMixed.CalleeEntry core lifted ⟨entry, fun i => passed[i]?, [], none⟩
        ⟨targetEntry, fun i => passed[i]?, [], none⟩ := by
  obtain ⟨signatures, _, classes, _, _⟩ := pi.closureTables runtime core real lifted folded setting allowed tailBif
  obtain ⟨targetEntry, _, targetResolves⟩ := LiftB0Resolve.resolution_transfer sourceResolves signatures classes
  exact ⟨targetEntry, targetResolves,
    calleeEntry_of_resolutions pi.exportEntry uniqueIds setting tailBif.codeFits tailBif.exportsNotBuiltin
      (localEntry_of_tables pi.closureTables setting allowed tailBif) sourceResolves targetResolves⟩

end BeamcProofs.Top.LiftHopGeneric
