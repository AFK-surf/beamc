import BeamcProofs.Sim.BeamToSsa.LiftProjectStep
import BeamcProofs.Top.ExportOrigin
import BeamcProofs.Top.LiftCoverageFamilies
import BeamcProofs.Top.LiftHopF0Assembly
import BeamcProofs.Top.LiftHopF0EntryExists
import BeamcProofs.Top.LiftHopSharedFacts

/-! # The lift hop for every program of `ProgramShape`

`LiftHopGeneric.liftHop_generic` asks that every linked row has a standard form (`representable`), which
an extended row (a `receive`, a protected call) has not. `liftHop_of_shape` composes the same parts with
`LiftProjectStep.projectHop` in place of that equation, and `coverage_all` gives the coverage.

**Scope.** The claim is about a program that links (`LiftSsaExt.program` and `programExt` are defined on its
lift) and meets `ProgramShape`, on a runtime with the linkage's atoms and exactly its BIF-first names
(`R-RT-BIFTABLE`). `check_narrow` gives `ProgramShape` (`programShape_of_narrow`). What it leaves out:

* `sends`: a program with a `send` under a handler. The lifter emits a call of `erlang:'!'/2` there, whose
  event is not the source's, so the claim is false for it. An explicit remote call of `erlang:'!'/2` under a
  handler becomes the same instruction and is left out with it.
* `untyped`: a `bs_match` command list with a typed register (`BSM-CMD-UNTYPED`: none in the 1865 OTP
  functions with `bs_match`).

`Top/LiftHopReceiveWitness.lean` (outside this file's import closure) shows a compiled program with a protected
call and a `receive ... after` that meets every premise of `liftHop_of_shape` at once, and proves its source safe, so
the hop itself holds from `rt:f(v)` for every term `v`. That program has a `try_case` at its landing and four functions
cut by `ranges`. The other clauses hold there for want of what they are about, so they have no witness of their own:

* of `ProgramShape`: `bifImports`, `untyped`, `selectKeys`, `sends`; in `tabled` the lambdas, the records and that no
  two modules share a name (there is one module); `overrides` (no closed-world override is of a module named `rt`, so
  no override has to be shadowed);
* of `RealLift`: `tailExact` (no closure call); in `inFragment` every instruction group but `timeout` (22), and the
  uniqueness of records and lambdas; the literal table is empty.

For every program `check_narrow` accepts the clauses of `ProgramShape` are theorems. Opcode 67 (`set_tuple_element`) has
no witness either.

Two states after a suspension need not agree (`StatesAgree`): at a `wait_timeout` the target waits at its
`recvWait`, past the instructions that read and check the timeout. The coverage relates them by
`WaitsAll`.

`SafeHop` is about resumed runs: `resumeStep` takes a blocked step as a step that goes on, so the conclusion
does not say by itself that the source blocks where the target blocks. Between the folded source and the
full-form translation the two parts say it: the field `suspended` of `ResumableCoverage.simulation` and of the
simulation in `LiftProjectStep.projectHop_extended`. -/

namespace BeamcProofs.Top.LiftHopGeneral

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites (ProgramShape)

/-- **The lift hop**: the full-form translation of a real lifter output refines the canonical source
resumably from every booted export, for every program of `ProgramShape` that links, on a runtime with the
linkage's atoms and exactly its BIF-first names. -/
theorem liftHop_of_shape {World : Type} (runtime : Runtime World)
    {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) (shape : ProgramShape real.beam)
    (atoms : RuntimeAtomsAgree real.link.names runtime)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    {lifted : LiftSsaExt.Program} {input : FullSsa.Program}
    (linked : LiftSsaExt.program core (linkExternal real.link) real.funTable = some lifted)
    (full : Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input)
    {call : BeamcProofs.Opt.FullPassSound.ExportedCall} {process : Process World} {start : State World}
    {s : Point} (boot : SourceBoot real.canonical call process start) (entry : call.entry input = some s) :
    SafeHop (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
      (State.initial s process call.args) start := by
  intro safe
  letI : LiftMixed.ProgOf core := real.progOf
  have setting : Setting runtime core real lifted real.folded := ⟨linked, rfl, atoms, rfl⟩
  obtain ⟨foldedHop⟩ := foldedHopAll runtime real.tailSites real.canonical start safe
  obtain ⟨rc, covered⟩ := LiftCoverageFamilies.coverage_all runtime core real lifted real.folded setting shape
    bifs input full call process start s boot entry (foldedHop.safe safe)
  obtain ⟨projected⟩ := LiftProjectStep.projectHop runtime linked full s process call.args
  exact ⟨(foldedHop.trans (rc.hop covered)).trans projected⟩

/-- The lift hop with its entry: every booted export whose arguments are terms has an entry in the
full-form translation, and the hop holds from it. -/
theorem liftHop_entry_of_shape {World : Type} (runtime : Runtime World)
    {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) (shape : ProgramShape real.beam)
    (atoms : RuntimeAtomsAgree real.link.names runtime)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    {lifted : LiftSsaExt.Program} {input : FullSsa.Program}
    (linked : LiftSsaExt.program core (linkExternal real.link) real.funTable = some lifted)
    (full : Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input)
    {call : BeamcProofs.Opt.FullPassSound.ExportedCall} {process : Process World} {start : State World}
    (boot : SourceBoot real.canonical call process start)
    (terms : call.args.all (CallRep.accepts .term) = true) :
    ∃ s, call.entry input = some s ∧
      SafeHop (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
        (State.initial s process call.args) start := by
  obtain ⟨s, entry⟩ := entry_of_boot BootExportNarrow.labelsUniqueF0 uniqueIds real full boot terms
  exact ⟨s, entry, liftHop_of_shape runtime real shape atoms bifs linked full boot entry⟩

end BeamcProofs.Top.LiftHopGeneral
