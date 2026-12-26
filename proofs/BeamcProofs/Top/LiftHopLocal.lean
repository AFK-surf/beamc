import BeamcProofs.Top.LiftCalleeTables
import BeamcProofs.Top.LiftHopGeneral

/-! # The lift hop from a local fun (`BOOT-CLOSURE`)

`LiftHopGeneral.liftHop_of_shape` starts at a booted export. A process may also start at a local fun
(`spawn(fun () -> ... end)`), which no export names. `liftHop_local_of_shape` is the same hop from the fun's entry:
the folded source enters the lambda's label, the full-form translation the lambda's block, both with the explicit
values followed by the captured ones. Nothing is asked of the arguments but their number.

`localFuns_of_shape` says that the source and the translation name the same local funs, with the same signatures. -/

namespace BeamcProofs.Top.LiftHopLocal

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites (ProgramShape)

/-- The full-form translation has the fun table of the linked lifter output. -/
theorem input_funs {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable} {lifted : LiftSsaExt.Program}
    {input : FullSsa.Program} (linked : LiftSsaExt.program core external funIndex = some lifted)
    (full : Opt.Extracted.CoreToFullSsa.programExt core external funIndex = some input) :
    input.funs = lifted.tables.funs := by
  rw [← LiftProjectExt.liftProject_ext linked full]
  cases lifted <;> rfl

section

variable {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) (shape : ProgramShape real.beam)
  (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
  {lifted : LiftSsaExt.Program} {input : FullSsa.Program}
  (linked : LiftSsaExt.program core (linkExternal real.link) real.funTable = some lifted)
  (full : Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input)

include shape bifs linked full in
/-- **The source and the translation name the same local funs**, with the same signatures. -/
theorem localFuns_of_shape {World : Type} (runtime : Runtime World) (atoms : RuntimeAtomsAgree real.link.names runtime)
    {modAtom index : Nat} {entry : LocalFunEntry} (found : input.funs modAtom index = some entry) :
    ∃ source, real.canonical.tables.funs modAtom index = some source ∧ source.signature = entry.signature := by
  letI : LiftMixed.ProgOf core := real.progOf
  have setting : Setting runtime core real lifted real.folded := ⟨linked, rfl, atoms, rfl⟩
  rw [input_funs linked full] at found
  exact (LiftCalleeTables.tables_of_shape setting shape bifs).2.2.2.2.2 _ _ _ found

include shape bifs linked full in
/-- **The lift hop from a local fun**: the full-form translation, started at the fun's entry, refines the canonical
source started at the fun's label, for any arguments of the fun's width. -/
theorem liftHop_local_of_shape {World : Type} (runtime : Runtime World)
    (atoms : RuntimeAtomsAgree real.link.names runtime) {modAtom index : Nat} {source entry : LocalFunEntry}
    (sourceAt : real.canonical.tables.funs modAtom index = some source)
    (entryAt : input.funs modAtom index = some entry) (process : Process World) (args : List FullVal)
    (width : args.length = entry.signature.arity + entry.signature.captures) :
    SafeHop (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
      (State.initial ⟨modAtom, entry.pc⟩ process args) (State.initial ⟨modAtom, source.pc⟩ process args) := by
  intro safe
  letI : LiftMixed.ProgOf core := real.progOf
  have setting : Setting runtime core real lifted real.folded := ⟨linked, rfl, atoms, rfl⟩
  have tables := LiftCalleeTables.tables_of_shape setting shape bifs
  have foldedAt : real.folded.tables.funs modAtom index = some source := sourceAt
  have liftedAt : lifted.tables.funs modAtom index = some entry := by rw [← input_funs linked full]; exact entryAt
  -- both tables give the fun one signature
  have same : source.signature = entry.signature := by
    obtain ⟨other, otherAt, sig⟩ := tables.1 _ _ _ foldedAt
    rw [liftedAt] at otherAt
    obtain rfl := Option.some.inj otherAt
    exact sig.symm
  obtain ⟨spc, sig⟩ := source
  obtain ⟨tpc, arity, free⟩ := entry
  subst same
  obtain ⟨foldedHop⟩ := foldedHopAll runtime real.tailSites real.canonical _ safe
  have entered := LiftCalleeTables.localEntry_of_shape setting shape tables modAtom index spc tpc arity free args width
    foldedAt liftedAt
  obtain ⟨events, landed, steps, quiet, agreement⟩ := LiftEntryAgree.agree_of_callee runtime process entered
  obtain ⟨rc, covered⟩ := LiftReceiveCoverage.coverage_of_open LiftCoverageFamilies.open_sites
    LiftCoverageFamilies.open_stops setting shape bifs (LiftCleanEntry.cleanEntry_initial _ _ _)
    (LiftCleanEntry.tabledEntry_local foldedAt) (foldedHop.safe safe) steps quiet agreement
  obtain ⟨projected⟩ := LiftProjectStep.projectHop runtime linked full ⟨modAtom, tpc⟩ process args
  exact ⟨(foldedHop.trans (rc.hop covered)).trans projected⟩

end

end BeamcProofs.Top.LiftHopLocal
