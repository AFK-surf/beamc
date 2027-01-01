import BeamcProofs.Top.LiftRecordProgram
import BeamcProofs.Top.NarrowBifImports
import BeamcProofs.Top.NarrowSends

/-! # Site totality by opcode family (G4)

`FamilySites fam` is the obligation of one family of `LiftHopGeneric.Family`, and `continuing_of_families`
the `continuing` part of the coverage from all of them.

The entry is a booted call's or a local fun's (`CleanEntry`, `TabledEntry`). An agreeing entry pair may also stand at a
handler with an exception already caught (`CaughtLanding`); nothing is claimed from such an entry.

`ProgramShape` is what the sites proved so far need of the program: its size, its literals, its tables, its
labels, its BIF imports, the operands of `bs_match`, the keys of selects, the function extents, the exported
names and that no `send` is under a handler. Another family may need more of
what `check_narrow` checks without looking at an opcode (distinct atoms, refused functions, ...); it is added here
when that family's proof needs it.
`check_narrow` gives it (`programShape_of_narrow`), but it refuses no opcode itself: a family is not true just
because the certified build refuses its instructions today. `sends` is about an instruction in one place only, a
`send` (20) under a handler, where the family's claim is false (`NarrowSends`); a `send` elsewhere is claimed. It also
leaves out a remote call of `erlang:'!'/2` under a handler, which the lifter turns into the same instruction.

The runtime registers exactly the names the lifter reads BIF first (`BifFirstExactN`, TCB row `R-RT-BIFTABLE`; the
headline has it from `LoadsImage`). Both directions are needed. If such a name is no builtin, a BIF call inside a
`try` is no continuing site: the source calls the BIF, the linked target raises `undef`. If a name the program
exports is a builtin, the source's table reads the builtin and the target's the function
(`exportsNotBuiltin_of_shape` excludes it).
-/

namespace BeamcProofs.Top.LiftFamilySites

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftCleanEntry (CleanEntry TabledEntry PlainBytecode plain_of_narrow resumed_extend)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

/-- The size, literals, tables, labels, BIF imports, `bs_match` operands, select keys, function extents, exports and
sends of an accepted program. -/
structure ProgramShape (prog : BeamcCore.Lift.beam.BeamProgram) : Prop extends PlainBytecode prog where
  tabled : RecordTable.Tabled prog
  /-- The import of a BIF instruction is a BIF, and not `erlang:apply` (`BIF-IMPORT`). -/
  bifImports : NarrowBifImports.BifImports prog
  tries : LabelNotTryBlock.TryLabels prog
  /-- No `bs_match` (182) command list names a typed register (`registers_narrow`, scoreboard `BSM-CMD-UNTYPED`). -/
  untyped : ∀ m ∈ prog.modules.val, ∀ ins ∈ m.code.val, ins.opcode = 182#u16 →
    ∀ items : alloc.vec.Vec beamc_core.beam.BeamArg, .List items ∈ ins.args.val →
      ∀ b ∈ items.val, ∀ r isY ty, b ≠ .TypedReg r isY ty
  /-- The scan of a module cuts it into functions with a label in front and no gap between them. -/
  ranges : ∀ m ∈ prog.modules.val, LiftFuncRows.FunctionRanges m
  /-- Every key of a select is an atom or a small integer (`SELECT-SWITCH-KEYS`). -/
  selectKeys : NarrowLiterals.SwitchKeysOk prog
  /-- No module exports a closed-world override name, except the names the lifter shadows and those the OTP boot
  looks up as exports first (`override_unshadowed`). -/
  overrides : ∀ m ∈ prog.modules.val, ∀ e ∈ m.exports.val, ∀ (mn fn : String) (s1 s3 : Str),
    m.atoms.val[0]? = some mn → m.atoms.val[e.fun_atom.val]? = some fn →
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref mn = ok s1 →
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref fn = ok s3 →
    BeamcCore.Lift.ssa.program.override_unshadowed s1 s3 e.arity = ok false
  /-- The lifted program calls no `erlang:'!'/2` with an exception edge (`RECV-SEND-CAUGHT`). The lifter emits that
  call for a `send` under a handler; its event is not the source's. A remote call of that builtin there is left out
  too. -/
  sends : ∀ core, BeamcCore.Lift.ssa.program.lift_program_mode prog BeamcCore.Lift.build_mode.CERTIFIED_BUILD =
    ok (.Ok core) → NarrowSends.SendsUncaught core

/-- `check_narrow` gives the shape of an accepted program, `core` being its lift (`lifts`). -/
theorem programShape_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ()))
    (lifts : BeamcCore.Lift.ssa.program.lift_program_mode prog BeamcCore.Lift.build_mode.CERTIFIED_BUILD =
      ok (.Ok core)) : ProgramShape prog where
  toPlainBytecode := plain_of_narrow narrow
  tabled := RecordTable.tabled_of_narrow narrow
  bifImports := NarrowBifImports.bifImports_of_narrow narrow
  tries := LabelNotTryBlock.tryLabels_of_narrow narrow
  untyped := fun m member =>
    NarrowRegisters.bsMatchUntyped_of_registers (NarrowRegisters.registers_of_narrow narrow m member)
  ranges := fun m member => ((Narrow.check_narrow_ok narrow).2.2.2 m member).1
  selectKeys := NarrowLiterals.switchKeysOk_of_narrow narrow
  overrides := NarrowFacts.noOverrideExport_of_check narrow
  sends := fun other same => by
    rw [lifts] at same
    cases Result.ok_injective same
    exact NarrowSends.sendsUncaught_of_narrow narrow

/-- The lift of an accepted program calls no `erlang:'!'/2` with an exception edge. -/
theorem sendsUncaught_of_shape {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (shape : ProgramShape real.beam) : NarrowSends.SendsUncaught core :=
  shape.sends core real.lifts

/-- **A name the program exports is no builtin**, on a runtime with exactly the BIF-first names. -/
theorem exportsNotBuiltin_of_shape {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) :
    ∀ m n a id, (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id →
      real.link.builtin m n a = false :=
  exportsNotBuiltin_of_overrides real shape.overrides bifs

/-- **The G4 obligation of one family.** From a safe booted entry `entry`, every reachable state that agrees
with a target state, whose source instruction is in family `fam` and which takes a continuing step, is a
continuing site, of some target width (`LiftMixed.ContinuingSite` fixes it per constructor: `registers` 0,
`literalMove` 1, `jumpToLabel` count + 1, ...). A run may cross suspensions (`resumeStep`): the state in which a
`receive` waits stands inside a function, so it is no entry of its own. -/
def FamilySites (fam : Family) : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry linkedEntry : State World),
    Setting runtime core real lifted folded → ProgramShape real.beam →
    LiftVisibleExports.BifFirstExactN real.link real.link.names → CleanEntry entry → TabledEntry folded entry →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    LiftMixed.StatesAgree core lifted entry linkedEntry →
    ∀ (s t s' : State World) (events : Trace) (instruction : LiftGuard.SourceInstruction),
      Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s →
      Reachable (resumeStep (LiftSsaExt.step runtime lifted)) linkedEntry t →
      folded.fetch s.frame.point = some instruction →
      instrFamily instruction = fam →
      LiftMixed.StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width

/-- `FamilySites` generalized to `LiftCleanEntry.ReachableDrain` + `sourceStep s ≠ .stuck`
(works under both deterministic `Reachable` and `Sync`-closed `ReachableSync`). -/
def FamilySitesDrain (fam : Family) : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry linkedEntry : State World),
    Setting runtime core real lifted folded → ProgramShape real.beam →
    LiftVisibleExports.BifFirstExactN real.link real.link.names → CleanEntry entry → TabledEntry folded entry →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    LiftMixed.StatesAgree core lifted entry linkedEntry →
    ∀ (s t s' : State World) (events : Trace) (instruction : LiftGuard.SourceInstruction),
      LiftCleanEntry.ReachableDrain (resumeStep (LiftGuard.sourceStep runtime folded)) entry s →
      LiftCleanEntry.ReachableDrain (resumeStep (LiftSsaExt.step runtime lifted)) linkedEntry t →
      LiftGuard.sourceStep runtime folded s ≠ .stuck →
      folded.fetch s.frame.point = some instruction →
      instrFamily instruction = fam →
      LiftMixed.StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width

/-- **G4 from its families**: the `continuing` field of `LiftReverse.CoupledCoverage … e l`, for any pair `e`, `l`
that the two programs reach from the booted entries, across suspensions too. -/
theorem continuing_of_families (families : ∀ fam, FamilySites fam) {World : Type}
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry linkedEntry e l : State World}
    (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) (clean : CleanEntry entry)
    (exported : TabledEntry folded entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (entryAgree : LiftMixed.StatesAgree core lifted entry linkedEntry)
    (sourceFrom : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry e)
    (targetFrom : Reachable (resumeStep (LiftSsaExt.step runtime lifted)) linkedEntry l) :
    ∀ s t s' events,
      Reachable (LiftGuard.sourceStep runtime folded) e s →
      Reachable (LiftSsaExt.step runtime lifted) l t →
      LiftMixed.StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width := by
  intro s t s' events reached targetReached agree moves
  obtain ⟨instruction, fetched⟩ := fetch_of_next moves
  exact families (instrFamily instruction) runtime core real lifted folded entry linkedEntry setting shape bifs
    clean exported safe entryAgree s t s' events instruction (resumed_extend sourceFrom reached)
    (resumed_extend targetFrom targetReached) fetched rfl agree moves

/-- **G4 for the `record` family.** -/
theorem recordFamilySites : FamilySites .record := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape _ clean _ _ _ s t s' events
    instruction reached _ fetched family agree moves
  exact LiftRecordProgram.record_family_sites runtime core real lifted folded entry setting
    { toPlainBytecode := shape.toPlainBytecode, tabled := shape.tabled, tries := shape.tries } clean s t s' events
    instruction reached fetched family agree moves

/-- **G4 for the `record` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem recordFamilySites_drain : FamilySitesDrain .record := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape _ clean _ _ _ s t s' events
    instruction reached _ _ fetched family agree moves
  exact LiftRecordProgram.record_family_sites_inv runtime core real lifted folded setting
    { toPlainBytecode := shape.toPlainBytecode, tabled := shape.tabled, tries := shape.tries } s t s' events
    instruction (LiftCleanEntry.caughtInv_reachableDrain setting clean reached) fetched family agree moves

/-! ### G2b–G6 over every real lifter output of a program meeting `ProgramShape` -/

/-- G2b–G6 (Front C; G4 by family): for every real lifter output of a program meeting `ProgramShape`
(`continuing_of_families` needs it), under the runtime's BIF table (`BifFirstExactN`), from a booted entry whose
folded source is safe, a resumable coverage of the folded source by the linked lifted program covers the pair
(source entry, entry of the same call in the full-form translation). -/
def CoverageAll : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program)
    (folded : LiftGuard.SourceProgram),
    Setting runtime core real lifted folded → ProgramShape real.beam →
    LiftVisibleExports.BifFirstExactN real.link real.link.names →
    ∀ input, Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input →
    ∀ call (process : Process World) start s,
      SourceBoot real.canonical call process start →
      call.entry input = some s →
      SafeFrom (LiftGuard.sourceStep runtime folded) start →
      ∃ rc : LiftResumable.ResumableCoverage core runtime folded lifted,
        rc.Entry start (State.initial s process call.args)

end BeamcProofs.Top.LiftFamilySites
