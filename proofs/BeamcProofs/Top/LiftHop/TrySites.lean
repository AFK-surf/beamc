import BeamcProofs.Top.LiftHopGeneric
import BeamcProofs.Sim.BeamToSsa.LiftTryDecodeSites
import BeamcProofs.Sim.BeamToSsa.LiftTryPushSites
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
import BeamcProofs.Sim.BeamToSsa.LiftTryLandingSites
import BeamcProofs.Sim.BeamToSsa.LiftTryRaiseSites
import BeamcProofs.Sim.BeamToSsa.LiftTryRuntimeSites
import BeamcProofs.Top.LiftHopF0
import BeamcProofs.Sim.BeamToSsa.LiftFuncInfo

/-!
# G4, `try` family: site coverage

`try_sites` closes `FamilySites .try` (`Top/LiftHopGeneric.lean`): every continuing source step at a
`try` / `catch` / raise instruction from a reachable agreeing pair is a `ContinuingSite`.

**Draft.** The statement is taken under `TryOpen`, the named inputs that are not on `main` yet:

* `inside` — G3b `placement_inside` (Front C, C3 ruling 12-11 16:00);
* `inBlock` — G3b `FramePlacement.inBlock` (Front C);
* `validated` — G3b `FramePlacement.validated` (Front C, from `Setting`'s `decode_module` field);
* `placedUncaught` — `G4-TRY-PLACED-UNCAUGHT` (Front C: `StatesAgree.active.inl` carries
  `caught = none`);
* `pendingLanding` — `G4-TRY-PENDING-LANDING` (Front C `PendingLanding.placement` split by handler
  kind, `pendingLanding_label_family`; E1 `InFragment.handlerHeads`);
* `successor` — G3b `production_try_case_successor`, generalized (Front C, 12-11 18:37);
* `uniqueIds`, `placementFits` — G3b `RealLift.uniqueIds`, `Setting.placementFits` (Front C);
* `reads` — F-A `read_prefix`'s program-level inputs at a placed dispatch (`READ-IMM-LINK`,
  `READ-WIDTH`, `READ-REG-RANGE`, final value types; `LiftTryRaise.DispatchReads`);
* `caughtKind` — G3b `FramePlacement.caughtKind` (Front C): a caught edge of a placed dispatch lands
  on a handler of the active handler's kind;
* `extraTryClause` — E1: the lifter's interned `try_clause` extra atom (`XA_TRY_CLAUSE`) is the id
  of `try_clause` in the linked table;
* `namesUnique` — E1: the linked atom table names each atom once;
* `layoutWide` — G3b `LayoutWide` (Front C): at least three X registers.
* `piecesNotTry` — `G4-TRY-PIECES` (C2 `PIECES-RECV`, G4-bsmatch `PIECES-MATCH`): a frame inside a
  multi-piece lowering (`PendingPieces`, G0b #1296) fetches no `try`-family instruction.

The fixed raises (`badmatch`, `if_end`, `case_end`, `badrecord`), with or without a handler, are
proved from the production dispatch: `LiftTryRaise.tagged_fixed_uncaught` / `tagged_fixed_caught`,
`LiftTryRaise.atom_fixed_uncaught` / `atom_fixed_caught`; so is `raise` (re-raise, opcode 108):
`LiftTryRaise.re_raise_uncaught` / `re_raise_caught`.
So is `try_case_end` (opcode 107), with or without a handler: its tag is the runtime's
`try_clause` atom by G0 `Setting.atoms` (`RuntimeAtomsAgree`) and `extraTryClause` / `namesUnique`.
So is `func_info` (opcode 2), which only occurs with no handler (E1's
`FramePlacement.func_info_no_handler`, #1286):
`LiftTryRaise.func_info_uncaught`. So is `build_stacktrace` (opcode 160), a returning primitive:
`LiftTryRaise.build_stacktrace_site`. So is `raw_raise` (opcode 161), with or without a handler: a
valid class raises, any other returns `badarg` (`LiftTryRaise.raw_raise_site`, through
`LocalStepSite.fallibleValues` / `caughtValues`).

The landings (`try_case` / `catch_end` reading a caught exception) are proved from these:
`try_landing_site`, `catch_landing_site` (`Sim/BeamToSsa/LiftTryLandingSites.lean`).
-/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)
open LiftTryDecode (tryReference tryPrim Decoded)

/-! ## The try-family instruction as decoded -/

theorem tryReference_of_family {i : FullBeam.Instr} (family : instrFamily (.reference i) = .try) :
    tryReference i = true := by
  cases i with
  | exec op _ _ _ => cases op <;> simp_all [instrFamily, primFamily, tryReference, tryPrim]
  | _ => simp_all [instrFamily, tryReference]

private theorem fold_try {source : LiftGuard.SourceProgram} {selected : Point → Bool} {point : Point}
    {x : LiftGuard.SourceInstruction}
    (family : instrFamily (LiftIndirect.foldInstruction source selected point x) = .try) :
    LiftIndirect.foldInstruction source selected point x = x := by
  revert family
  unfold LiftIndirect.foldInstruction
  split
  · split <;> simp [instrFamily]
  · intro _
    rfl

private theorem canonical_try {names : LiftSourceNames.ModuleNames} {x : LiftGuard.SourceInstruction}
    (family : instrFamily (LiftSourceNames.canonicalInstruction names x) = .try) :
    LiftSourceNames.canonicalInstruction names x = x := by
  revert family
  unfold LiftSourceNames.canonicalInstruction
  split
  · rename_i op _ _ _
    cases op
    all_goals first
      | (simp [LiftSourceNames.canonicalPrimitive]; done)
      | skip
    rename_i funRef
    cases funRef
    all_goals first
      | (simp [LiftSourceNames.canonicalPrimitive]; done)
      | skip
    rename_i m index arity
    cases lookup : (names m).lookup index <;>
      simp [lookup, LiftSourceNames.canonicalPrimitive, instrFamily, primFamily]
  · intro _
    rfl

private theorem resolve_try {table : Nat → Nat → Option RecordLayout} {x : LiftGuard.SourceInstruction}
    (family : instrFamily (LiftSourceNames.resolveRecords table x) = .try) :
    LiftSourceNames.resolveRecords table x = x := by
  revert family
  unfold LiftSourceNames.resolveRecords
  split
  · simp [instrFamily, primFamily]
  · intro _
    rfl

/-- Record resolution, canonical closure names and the tail fold leave a try-family instruction
unchanged. -/
theorem image_try {core : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift core}
    {point : Point} {first instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point first instruction)
    (family : instrFamily instruction = .try) : first = instruction := by
  subst image
  have folded := fold_try family
  rw [folded] at family ⊢
  have canonical := canonical_try family
  rw [canonical] at family ⊢
  exact (resolve_try family).symm

/-! ## Named inputs not on `main` yet

The G3b statements (`PlacementInsideAll`, `InBlock`, `PlacementValidated`, `UniqueIds`,
`PlacementFits`, `PlacementCaughtKind`, `LayoutWide`) are Front C's, in `Top/LiftHopShared.lean`. -/

/-- `G4-TRY-PLACED-UNCAUGHT`: a placed pair has no pending exception. -/
def PlacedUncaught : Prop :=
  ∀ {World : Type} (core : BeamcCore.Opt.ssa.SsaProgram) (lifted : LiftSsaExt.Program)
    (s t : State World),
    LiftMixed.StatesAgree core lifted s t → LiftMixed.FrameSite core s.frame t.frame →
    s.frame.caught = none

/-- `G4-TRY-PENDING-LANDING` (Front C `PendingLanding.placement` and `pendingLanding_label_family`,
split by handler kind, ruling 12-11 18:23): at a pending landing the source is at the handler label
(a `jump` family instruction) or just past it. There a `try` landing path reaches a placement at the
handler's `try_case`; a `catch` landing path reaches the linked catch reader, whose trampoline jump
resumes at a placement of `catch_end` for the caught value. -/
def PendingLandingFacts : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram)
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World)
    (s t : State World) (instruction : LiftGuard.SourceInstruction) (beam : Handler) (exc : Exception),
    Setting runtime core real lifted folded →
    Reachable (LiftGuard.sourceStep runtime folded) entry s →
    LiftMixed.PendingLanding s.frame t.frame → s.frame.caught = some (beam, exc) →
    folded.fetch s.frame.point = some instruction →
    (s.frame.point.pc = beam.target → instrFamily instruction = .jump) ∧
    (s.frame.point.pc = beam.target + 1 → beam.kind = .tryHandler →
      ∃ (landing : Frame) (count : Nat), LiftMixed.LandingPrefixAt lifted t.frame landing count ∧
        ∃ (site : LiftMixed.FramePlacement core s.frame landing) (ins : beamc_core.beam.BeamInstr),
          site.lifted.input.m.code.val[site.bytecode.val]? = some ins ∧ ins.opcode = 106#u16) ∧
    (s.frame.point.pc = beam.target + 1 → beam.kind = .catchHandler →
      ∃ (landing resumed : Frame) (count dst : Nat) (edge : FullSsa.Edge) (writes : List (Nat × FullVal)),
        LiftMixed.LandingPrefixAt lifted t.frame landing count ∧
        lifted.fetch landing.point = some (.landing .catchHandler [dst]) ∧
        lifted.fetch { landing.point with pc := landing.point.pc + 1 } =
          some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) ∧
        (∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
          edge.arguments.mapM (fun (slot, operand) =>
            (operand.read (landing.regs.write dst value)).map (slot, ·)) = some writes) ∧
        (∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
          LiftMixed.LandingPrefix lifted
            { landing with
              point := { landing.point with pc := edge.target }
              regs := writes.foldl (fun rs (slot, value) => rs.write slot value) (landing.regs.write dst value)
              caught := none } resumed) ∧
        resumed.caught = none ∧
        ∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
          ∃ (site : LiftMixed.FramePlacement core { s.frame with regs := s.frame.regs.write 0 value } resumed)
            (ins : beamc_core.beam.BeamInstr),
            site.lifted.input.m.code.val[site.bytecode.val]? = some ins ∧ ins.opcode = 63#u16)

/-- `read_prefix`'s program-level inputs at every placed dispatch (`LiftTryRaise.DispatchReads`:
gaps `READ-IMM-LINK`, `READ-WIDTH`, `READ-REG-RANGE`, and the typing of the final emission). -/
def PlacementReads : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s t) →
    ∀ {skip : Usize} {after : BeamcCore.Lift.ssa.lift.FnLift},
      BeamcCore.Lift.ssa.lift.FnLift.lift_instr site.state site.lifted.input site.bytecode site.block =
        ok (.Ok skip, after) →
      LiftTryRaise.DispatchReads site after

/-- E1: at every placement, the lifter's `try_clause` extra atom (`XA_TRY_CLAUSE`) is an id at which
the linked table holds `try_clause`. -/
def ExtraTryClause : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s t) →
    ∀ tag, LiftLiteral.raiseTag site.lifted.input.extra .tryCaseEnd = ok tag →
      real.link.names[tag.val]? = some "try_clause"

/-- E1: the linked atom table of a real lifter output names each atom once. -/
def NamesUnique : Prop :=
  ∀ (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core), real.link.names.Nodup

/-- `G4-TRY-PIECES` (C2 receive family `PIECES-RECV`, G4-bsmatch `PIECES-MATCH`; G0b #1296): a
source frame strictly inside a multi-piece lowering (`PendingPieces`) fetches no `try`-family
instruction: the second piece of `loop_rec_end` is `jump L`, and a `bs_match` command is a match
piece. -/
def PiecesNotTry : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (instruction : LiftGuard.SourceInstruction),
    Setting runtime core real lifted folded → LiftMixed.PendingPieces core s.frame t.frame →
    folded.fetch s.frame.point = some instruction → instrFamily instruction ≠ .try

/-- The named inputs of this draft. -/
structure TryOpen : Prop where
  inside : PlacementInsideAll
  inBlock : InBlock
  validated : PlacementValidated
  placedUncaught : PlacedUncaught
  pendingLanding : PendingLandingFacts
  successor : LiftTryLandingSites.TryCaseSuccessor
  uniqueIds : UniqueIds
  placementFits : PlacementFits
  reads : PlacementReads
  caughtKind : PlacementCaughtKind
  extraTryClause : ExtraTryClause
  namesUnique : NamesUnique
  layoutWide : LayoutWide
  piecesNotTry : PiecesNotTry

/-! ## The placed pair -/

private theorem opcode_of {ins : beamc_core.beam.BeamInstr} {n : Nat} {k : U16} (h : ins.opcode.val = n)
    (hk : k.val = n) : ins.opcode = k :=
  UScalar.eq_of_val_eq (h.trans hk.symm)

/-- An id at which a table without repeats holds `atom` is the id the runtime agrees on for it. -/
theorem atomId_of_agrees {table : List String} {id tag : Nat} {atom : String}
    (agrees : FullSsa.AtomIdAgrees table id atom) (at_ : table[tag]? = some atom) (nodup : table.Nodup) :
    tag = id := by
  rcases agrees with here | ⟨absent, _⟩
  · obtain ⟨hTag, eTag⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨hId, eId⟩ := List.getElem?_eq_some_iff.mp here
    exact (nodup.getElem_inj_iff (hi := hTag) (hj := hId)).mp (eTag.trans eId.symm)
  · exact absent.elim (List.mem_of_getElem? at_)

/-- **An uncaught `try_case_end` at a placed pair**, given that the lifter's `try_clause` atom is
the runtime's. -/
theorem try_case_end_uncaught {World : Type} {runtime : Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} {lifted : LiftSsaExt.Program} {external : Exports}
    {folded : LiftGuard.SourceProgram} {s t : State World}
    (site : LiftMixed.FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external = some lifted)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < BeamcCore.Opt.ssa.verify.NONE.val)
    {ins : beamc_core.beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    {a : beamc_core.beam.BeamArg} {src : FullBeam.Src}
    (opcode : ins.opcode.val = 107) (args : ins.args.val = [a]) (srcOf : site.context.src a = some src)
    {skip : Usize} {after : BeamcCore.Lift.ssa.lift.FnLift}
    (dispatch : BeamcCore.Lift.ssa.lift.FnLift.lift_instr site.state site.lifted.input site.bytecode site.block =
      ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : LiftTryRaise.DispatchReads site after)
    (clear : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    (fetched : folded.fetch s.frame.point = some (.reference (.tryCaseEnd src)))
    {x : FullVal} (value : src.read s.frame.regs = some x)
    (atom : ∀ tag, LiftLiteral.raiseTag site.lifted.input.extra .tryCaseEnd = ok tag →
      tag.val = runtime.tryClauseAtom) :
    LiftMixed.ContinuingSite runtime folded lifted core s t := by
  obtain ⟨tag, tagAt, target⟩ := LiftTryRaise.tagged_fixed_uncaught (runtime := runtime) site projected
    unique fits bytecode (kind := .tryCaseEnd) (UScalar.eq_of_val_eq (opcode.trans rfl)) (by intro h; cases h)
    dispatch stopAt within reads clear uncaught (by rw [args]; rfl) srcOf value
  rw [atom tag tagAt] at target
  exact .raiseSite (.tryClause fetched value) target

/-! ## `func_info` alone (narrow first closure) -/

/-- The source instruction `func_info` (opcode 2) lowers to. -/
def funcInfoRaise : LiftGuard.SourceInstruction :=
  .reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil))

/-- The named inputs a placed `func_info` uses: a subset of `TryOpen`. -/
structure FuncInfoOpen : Prop where
  inside : PlacementInsideAll
  uniqueIds : UniqueIds
  placementFits : PlacementFits
  reads : PlacementReads

def TryOpen.funcInfo (inputs : TryOpen) : FuncInfoOpen :=
  ⟨inputs.inside, inputs.uniqueIds, inputs.placementFits, inputs.reads⟩

/-- **A placed `func_info`** raises `function_clause` on both sides, from the production dispatch. -/
theorem func_info_placed (bridge : PlacementDecodes) (inputs : FuncInfoOpen) {World : Type}
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {s t : State World} {instruction : LiftGuard.SourceInstruction}
    (fetched : folded.fetch s.frame.point = some instruction) (isFuncInfo : instruction = funcInfoRaise)
    (site : LiftMixed.FramePlacement core s.frame t.frame) :
    LiftMixed.ContinuingSite runtime folded lifted core s t := by
  have family : instrFamily instruction = .try := by rw [isFuncInfo]; rfl
  have projected := setting.links
  have unique := inputs.uniqueIds core real
  have fits := inputs.placementFits runtime core real lifted folded _ _ setting site
  obtain ⟨ins, first, rest, bytecode, lowered, image⟩ :=
    bridge runtime core real lifted folded s t instruction setting site fetched
  have same := image_try image family
  subst same
  obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t first setting site fetched
    (by rw [family]; decide)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  cases first with
  | reference i =>
    have tagged := tryReference_of_family family
    obtain ⟨decoded, rfl⟩ := LiftTryDecode.lowerSource_decoded lowered tagged
    generalize hop : ins.opcode.val = op at decoded
    generalize hargs : ins.args.val = args at decoded
    cases decoded <;> simp [funcInfoRaise] at isFuncInfo
    have reads := inputs.reads runtime core real lifted folded _ _ setting site dispatch
    have opcode := opcode_of (k := 2#u16) hop rfl
    have empty := site.func_info_no_handler stopAt within bytecode opcode
    have source := LiftBranchTrace.RaiseSource.reference (runtime := runtime) fetched
      (r := .atom atomFunctionClause) (st := .nil) rfl rfl
    have target := LiftTryRaise.func_info_uncaught (runtime := runtime) site projected unique fits bytecode
      opcode dispatch stopAt within reads empty
    rw [← value_atoms_exc_match_abi.2.2.2.2.2.1] at target
    exact .raiseSite source target
  | _ => cases isFuncInfo

/-- A placed, uncaught pair at a `try` / `catch` / handler end / `try_case`. -/
theorem placed_sites (bridge : PlacementDecodes) (inputs : TryOpen) {World : Type}
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift core}
    {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {entry linkedEntry : State World}
    (setting : Setting runtime core real lifted folded)
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    {s t s' : State World} {events : Trace} {instruction : LiftGuard.SourceInstruction}
    (reached : Reachable (LiftGuard.sourceStep runtime folded) entry s)
    (targetReached : Reachable (LiftSsaExt.step runtime lifted) linkedEntry t)
    (fetched : folded.fetch s.frame.point = some instruction) (family : instrFamily instruction = .try)
    (agree : LiftMixed.StatesAgree core lifted s t) (site : LiftMixed.FramePlacement core s.frame t.frame)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    LiftMixed.ContinuingSite runtime folded lifted core s t := by
  have uncaught := inputs.placedUncaught core lifted s t agree ⟨site⟩
  have projected := setting.links
  have unique := inputs.uniqueIds core real
  have fits := inputs.placementFits runtime core real lifted folded _ _ setting site
  obtain ⟨ins, first, rest, bytecode, lowered, image⟩ :=
    bridge runtime core real lifted folded s t instruction setting site fetched
  have same := image_try image family
  subst same
  obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t first setting site fetched
    (by rw [family]; decide)
  obtain ⟨dv, validated⟩ := inputs.validated runtime core real lifted folded s t setting site
  have checked := validated ins (List.mem_of_getElem? bytecode)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  cases first with
  | reference i =>
    have tagged := tryReference_of_family family
    obtain ⟨decoded, rfl⟩ := LiftTryDecode.lowerSource_decoded lowered tagged
    have offset := inputs.inBlock runtime core real lifted folded s t ins (.reference i) setting site bytecode
      lowered
    generalize hop : ins.opcode.val = op at decoded
    generalize hargs : ins.args.val = args at decoded
    cases decoded with
    | @tryEnter a b slot target slotOf targetOf =>
      have isY := LiftTryOperand.handler_operand_y checked (by omega) (by rw [hargs]; rfl)
      exact .placed site (.handlerPush (isCatch := false) fetched
        (LiftMixed.LiftTryPush.production_handler_push_site site bytecode (isCatch := false)
          (opcode_of hop rfl) hargs isY slotOf targetOf dispatch stopAt within offset uncaught))
    | @catchEnter a b slot target slotOf targetOf =>
      have isY := LiftTryOperand.handler_operand_y checked (by omega) (by rw [hargs]; rfl)
      exact .placed site (.handlerPush (isCatch := true) fetched
        (LiftMixed.LiftTryPush.production_handler_push_site site bytecode (isCatch := true)
          (opcode_of hop rfl) hargs isY slotOf targetOf dispatch stopAt within offset uncaught))
    | @tryEnd a slot slotOf =>
      exact .placed site (.handlerEnd (isCatch := false) bytecode (opcode_of hop rfl) dispatch fetched
        uncaught stopAt within offset)
    | @catchEnd a slot slotOf =>
      exact .placed site (.handlerEnd (isCatch := true) bytecode (opcode_of hop rfl) dispatch fetched
        uncaught stopAt within offset)
    | @tryCase a slot slotOf =>
      exfalso
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at moves
      simp [FullBeam.exec, tryCase, uncaught] at moves
    | @tryCaseEnd a src srcOf =>
      cases value : src.read s.frame.regs with
      | none =>
        exfalso
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at moves
        simp [FullBeam.exec, value] at moves
      | some x =>
      have reads := inputs.reads runtime core real lifted folded _ _ setting site dispatch
      have atom : ∀ tag, LiftLiteral.raiseTag site.lifted.input.extra .tryCaseEnd = ok tag →
          tag.val = runtime.tryClauseAtom := fun tag tagAt =>
        atomId_of_agrees setting.atoms.tryClause
          (inputs.extraTryClause runtime core real lifted folded _ _ setting site tag tagAt)
          (inputs.namesUnique core real)
      cases stack : s.frame.handlers with
      | nil =>
        exact try_case_end_uncaught site projected unique fits bytecode hop hargs srcOf dispatch stopAt within
          reads stack uncaught fetched value atom
      | cons handler outer =>
        obtain ⟨tag, tagAt, target⟩ := LiftTryRaise.tagged_fixed_caught (runtime := runtime) site projected
          unique fits bytecode (kind := .tryCaseEnd) (opcode_of hop rfl) (by intro h; cases h) dispatch stopAt
          within reads (inputs.caughtKind runtime core real lifted folded _ _ setting site dispatch) stack
          uncaught (by rw [hargs]; rfl) srcOf value
        rw [atom tag tagAt] at target
        exact .raiseSite (.tryClause fetched value) target
    | @reRaise a b x y decodedA decodedB =>
      have stuck : ∀ {v : FullBeam.Src}, v ∈ [x, y] → v.read s.frame.regs = none → False := by
        intro v member none_
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at moves
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> simp [FullBeam.exec, none_] at moves
      cases valueA : x.read s.frame.regs with
      | none => exact (stuck (by simp) valueA).elim
      | some vx =>
      cases valueB : y.read s.frame.regs with
      | none => exact (stuck (by simp) valueB).elim
      | some vy =>
      have source := LiftBranchTrace.RaiseSource.runtimeRaise (runtime := runtime) (kind := .raise)
        (args := [x, y]) (values := [vx, vy]) (exc := LiftTryRaise.reRaised vx vy) fetched
        (by simp [valueA, valueB]) rfl
      have reads := inputs.reads runtime core real lifted folded _ _ setting site dispatch
      cases stack : s.frame.handlers with
      | nil =>
        exact .raiseSite source (LiftTryRaise.re_raise_uncaught site projected unique fits bytecode
          (opcode_of hop rfl) dispatch stopAt within reads stack uncaught hargs decodedA decodedB valueA valueB)
      | cons handler outer =>
        exact .raiseSite source (LiftTryRaise.re_raise_caught site projected unique fits bytecode
          (opcode_of hop rfl) dispatch stopAt within reads
          (inputs.caughtKind runtime core real lifted folded _ _ setting site dispatch) stack uncaught hargs
          decodedA decodedB valueA valueB)
    | buildStacktrace =>
      cases value : s.frame.regs 0 with
      | none =>
        exfalso
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at moves
        simp [FullBeam.exec, FullBeam.Src.read, value] at moves
      | some raw =>
      exact .placed site (LiftTryRaise.build_stacktrace_site site projected unique fits bytecode
        (opcode_of hop rfl) dispatch stopAt within (inputs.reads runtime core real lifted folded _ _ setting site dispatch)
        (inputs.layoutWide runtime core real lifted folded _ _ setting site) offset agree.process fetched value)
    | rawRaise =>
      have stuck : ∀ {i : Nat}, (i = 0 ∨ i = 1 ∨ i = 2) → s.frame.regs i = none → False := by
        intro i which none_
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at moves
        rcases which with rfl | rfl | rfl <;> simp [FullBeam.exec, FullBeam.Src.read, none_] at moves
      cases v0 : s.frame.regs 0 with
      | none => exact (stuck (.inl rfl) v0).elim
      | some vc =>
      cases v1 : s.frame.regs 1 with
      | none => exact (stuck (.inr (.inl rfl)) v1).elim
      | some vr =>
      cases v2 : s.frame.regs 2 with
      | none => exact (stuck (.inr (.inr rfl)) v2).elim
      | some vt =>
      exact LiftTryRaise.raw_raise_site site projected unique fits bytecode (opcode_of hop rfl) dispatch stopAt
        within (inputs.reads runtime core real lifted folded _ _ setting site dispatch)
        (inputs.caughtKind runtime core real lifted folded _ _ setting site dispatch)
        (inputs.layoutWide runtime core real lifted folded _ _ setting site) offset agree.process uncaught fetched
        v0 v1 v2
    | funcInfo => exact func_info_placed bridge inputs.funcInfo setting fetched rfl site
  | raise r =>
    obtain ⟨reason, reasonAt⟩ : ∃ reason, r.reason s.frame.regs = some reason := by
      cases h : r.reason s.frame.regs with
      | some reason => exact ⟨reason, rfl⟩
      | none =>
        exfalso
        rw [LiftGuard.source_fetch_raise runtime folded s fetched] at moves
        simp [LiftGuard.SourceRaise.step, h] at moves
    have sourceSite := LiftBranchTrace.RaiseSource.fixed (runtime := runtime) fetched reasonAt
    have reads := inputs.reads runtime core real lifted folded _ _ setting site dispatch
    have caughtKind := inputs.caughtKind runtime core real lifted folded _ _ setting site dispatch
    rcases LiftTryRaise.decodeRaise_cases (LiftTryRaise.lowerSource_raise_decoded lowered) with
      ⟨opIf, rfl⟩ | ⟨kind, arg, src, tag, notIf, opKind, argAt, srcOf, tagOk, rfl⟩
    · simp only [LiftGuard.SourceRaise.reason, Option.some.injEq] at reasonAt
      subst reasonAt
      cases stack : s.frame.handlers with
      | nil =>
        exact .raiseSite sourceSite (LiftTryRaise.atom_fixed_uncaught site projected unique fits bytecode opIf
          dispatch stopAt within reads stack uncaught)
      | cons handler outer =>
        exact .raiseSite sourceSite (LiftTryRaise.atom_fixed_caught site projected unique fits bytecode opIf
          dispatch stopAt within reads caughtKind stack uncaught)
    · cases value : src.read s.frame.regs with
      | none => simp [LiftGuard.SourceRaise.reason, value] at reasonAt
      | some x =>
        simp only [LiftGuard.SourceRaise.reason, value, Option.map_some, Option.some.injEq] at reasonAt
        subst reasonAt
        cases stack : s.frame.handlers with
        | nil =>
          obtain ⟨tag', tagAt', target⟩ := LiftTryRaise.tagged_fixed_uncaught (runtime := runtime) site projected
            unique fits bytecode opKind notIf dispatch stopAt within reads stack uncaught argAt srcOf value
          obtain rfl : tag' = tag := Result.ok_injective (tagAt'.symm.trans (tagOk _))
          exact .raiseSite sourceSite target
        | cons handler outer =>
          obtain ⟨tag', tagAt', target⟩ := LiftTryRaise.tagged_fixed_caught (runtime := runtime) site projected
            unique fits bytecode opKind notIf dispatch stopAt within reads caughtKind stack uncaught argAt srcOf
            value
          obtain rfl : tag' = tag := Result.ok_injective (tagAt'.symm.trans (tagOk _))
          exact .raiseSite sourceSite target
  | _ => simp [instrFamily] at family

/-! ## The landing pair -/

/-- At a placement of the fetched source row, a try-family instruction from a `try_case` (106) or
`catch_end` (63) bytecode is the decoded reference instruction. -/
private theorem landing_decode (bridge : PlacementDecodes) {World : Type} {runtime : Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : State World} {instruction : LiftGuard.SourceInstruction}
    {target : Frame} (setting : Setting runtime core real lifted folded)
    (site : LiftMixed.FramePlacement core s.frame target)
    (fetched : folded.fetch s.frame.point = some instruction) (family : instrFamily instruction = .try)
    {ins : beamc_core.beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode.val = 106 ∨ ins.opcode.val = 63) :
    ∃ i, instruction = .reference i ∧ Decoded site.context ins.opcode.val ins.args.val i ∧
      LiftGuard.lowerSource site.context s.frame.point.pc ins = some [.reference i] := by
  obtain ⟨other, first, rest, atCode, lowered, image⟩ :=
    bridge runtime core real lifted folded s { t with frame := target } instruction setting site fetched
  rw [bytecode] at atCode
  obtain rfl := Option.some.inj atCode
  have same := image_try image family
  subst same
  cases first with
  | reference i =>
    obtain ⟨decoded, rfl⟩ := LiftTryDecode.lowerSource_decoded lowered (tryReference_of_family family)
    exact ⟨i, rfl, decoded, lowered⟩
  | raise r =>
    rcases LiftTryDecode.lowerSource_raise_opcode lowered with h | h | h | h <;> omega
  | _ => simp [instrFamily] at family

/-- `try_case` at a pending `try` landing. -/
theorem try_landing_site (bridge : PlacementDecodes) (inputs : TryOpen) {World : Type}
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {s t s' : State World} {events : Trace} {instruction : LiftGuard.SourceInstruction}
    (fetched : folded.fetch s.frame.point = some instruction) (family : instrFamily instruction = .try)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s')
    {beam ssaHandler : Handler} {exc : Exception}
    (caught : s.frame.caught = some (beam, exc)) (targetCaught : t.frame.caught = some (ssaHandler, exc))
    (sameKind : beam.kind = ssaHandler.kind) (tryKind : beam.kind = .tryHandler)
    {landing : Frame} {count : Nat} (path : LiftMixed.LandingPrefixAt lifted t.frame landing count)
    (site : LiftMixed.FramePlacement core s.frame landing) {ins : beamc_core.beam.BeamInstr}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 106#u16) :
    LiftMixed.ContinuingSite runtime folded lifted core s t := by
  have op : ins.opcode.val = 106 := by rw [opcode]; rfl
  obtain ⟨i, rfl, decoded, lowered⟩ := landing_decode bridge (t := t) setting site fetched family bytecode (.inl op)
  let target : State World := { t with frame := landing }
  obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s target (.reference i) setting
    site fetched (by rw [family]; decide)
  have offset := inputs.inBlock runtime core real lifted folded s target ins (.reference i) setting site bytecode
    lowered
  obtain ⟨dv, validated⟩ := inputs.validated runtime core real lifted folded s target setting site
  have checked := validated ins (List.mem_of_getElem? bytecode)
  generalize hargs : ins.args.val = args at decoded
  rw [op] at decoded
  cases decoded with
  | @tryCase a slot slotOf =>
    have at0 : ins.args.val[0]? = some a := by rw [hargs]; rfl
    have isY := LiftTryOperand.handler_operand_y checked (.inr (.inr (.inr (.inr op)))) at0
    obtain ⟨y, isY'⟩ : ∃ y, a = .YReg y ∨ ∃ tt, a = .TypedReg y true tt := by
      cases a with
      | YReg y => exact ⟨y, .inl rfl⟩
      | TypedReg r isy tt =>
        cases isy
        · simp [LiftTryOperand.IsY] at isY
        · exact ⟨r, .inr ⟨tt, rfl⟩⟩
      | _ => simp [LiftTryOperand.IsY] at isY
    have slotEq : beam.slot = slot := by
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at moves
      simp only [FullBeam.exec, tryCase, caught] at moves
      split at moves
      · rename_i cond
        simp at cond
        exact cond.1
      · cases moves
    exact LiftTryLandingSites.production_try_landing inputs.successor setting.links (inputs.uniqueIds core real)
      site (inputs.placementFits runtime core real lifted folded _ _ setting site) bytecode opcode at0 isY'
      stopAt within offset ⟨count, path⟩ caught targetCaught sameKind slotEq tryKind fetched

/-- `catch_end` at a pending `catch` landing. -/
theorem catch_landing_site (bridge : PlacementDecodes) (inputs : TryOpen) {World : Type}
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {s t s' : State World} {events : Trace} {instruction : LiftGuard.SourceInstruction}
    (fetched : folded.fetch s.frame.point = some instruction) (family : instrFamily instruction = .try)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s')
    {beam ssaHandler : Handler} {exc : Exception}
    (caught : s.frame.caught = some (beam, exc)) (targetCaught : t.frame.caught = some (ssaHandler, exc))
    (sameKind : beam.kind = ssaHandler.kind) (catchKind : beam.kind = .catchHandler)
    {landing resumed : Frame} {count dst : Nat} {edge : FullSsa.Edge} {writes : List (Nat × FullVal)}
    (path : LiftMixed.LandingPrefixAt lifted t.frame landing count)
    (reader : lifted.fetch landing.point = some (.landing .catchHandler [dst]))
    (jumpAt : lifted.fetch { landing.point with pc := landing.point.pc + 1 } =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (arguments : ∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
      edge.arguments.mapM (fun (slot, operand) =>
        (operand.read (landing.regs.write dst value)).map (slot, ·)) = some writes)
    (tail : ∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
      LiftMixed.LandingPrefix lifted
        { landing with
          point := { landing.point with pc := edge.target }
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) (landing.regs.write dst value)
          caught := none } resumed)
    (resumedClear : resumed.caught = none)
    (placed : ∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
      ∃ (site : LiftMixed.FramePlacement core { s.frame with regs := s.frame.regs.write 0 value } resumed)
        (ins : beamc_core.beam.BeamInstr),
        site.lifted.input.m.code.val[site.bytecode.val]? = some ins ∧ ins.opcode = 63#u16) :
    LiftMixed.ContinuingSite runtime folded lifted core s t := by
  obtain ⟨v, single⟩ : ∃ v, LiftSsaExt.landingValues runtime .catchHandler exc = [v] := ⟨_, rfl⟩
  obtain ⟨site, ins, bytecode, opcode⟩ := placed v single
  have op : ins.opcode.val = 63 := by rw [opcode]; rfl
  let written : State World := { s with frame := { s.frame with regs := s.frame.regs.write 0 v } }
  obtain ⟨i, rfl, decoded, _⟩ := landing_decode bridge (s := written) (t := t) setting site fetched family
    bytecode (.inr op)
  generalize ins.args.val = args at decoded
  rw [op] at decoded
  cases decoded with
  | @catchEnd a slot slotOf =>
    have slotEq : beam.slot = slot := by
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at moves
      simp only [FullBeam.exec, catchEnd, caught] at moves
      split at moves
      · rename_i cond
        simp at cond
        exact cond.1
      · cases moves
    refine LiftTryLandingSites.production_catch_landing ⟨count, path⟩ caught targetCaught sameKind slotEq catchKind
      fetched reader jumpAt arguments tail resumedClear ?_
    intro value hv
    obtain ⟨site', ins', bytecode', opcode'⟩ := placed value hv
    let source' : State World := { s with frame := { s.frame with regs := s.frame.regs.write 0 value } }
    let target' : State World := { t with frame := resumed }
    obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded source' target' _ setting
      site' fetched (by rw [family]; decide)
    have op' : ins'.opcode.val = 63 := by rw [opcode']; rfl
    obtain ⟨i', _, _, lowered'⟩ := landing_decode bridge (s := source') (t := t) setting site' fetched family
      bytecode' (.inr op')
    have offset := inputs.inBlock runtime core real lifted folded source' target' ins' (.reference i') setting
      site' bytecode' lowered'
    obtain ⟨skip, after, dispatch⟩ := site'.lifted.emitsIn_dispatch site'.emission site'.active stopAt within
    exact ⟨site', ins', stop, skip, after, bytecode', opcode', dispatch, stopAt, within, offset⟩

/-! ## The family -/

/-- **G4 `try` (draft, under the named inputs `TryOpen`).** -/
theorem try_sites_of (inputs : TryOpen) : FamilySites .try := by
  intro bridge pendingDecodes World runtime core real lifted folded entry linkedEntry setting safe
    _entryAgree
    s t s' events instruction reached targetReached fetched family agree moves
  refine ⟨none, ?_⟩
  rcases agree.active with placed | landing | label
  · obtain ⟨site⟩ := placed
    exact placed_sites bridge inputs setting safe reached targetReached fetched family agree site moves
  · have pending := landing
    obtain ⟨beam, ssaHandler, exc, caught, targetCaught, sameKind, position, _, _⟩ := landing
    have facts := inputs.pendingLanding runtime core real lifted folded entry s t instruction beam exc setting reached
      pending caught fetched
    rcases position with atLabel | pastLabel
    · have jumpFamily := facts.1 atLabel
      rw [family] at jumpFamily
      cases jumpFamily
    · cases kind : beam.kind with
      | tryHandler =>
        obtain ⟨landingFrame, count, path, landingSite, ins, bytecode, opcode⟩ := facts.2.1 pastLabel kind
        exact try_landing_site bridge inputs setting fetched family moves caught targetCaught sameKind kind path
          landingSite bytecode opcode
      | catchHandler =>
        obtain ⟨landingFrame, resumed, count, dst, edge, writes, path, reader, jumpAt, arguments, tail, clear,
          placedAt⟩ := facts.2.2 pastLabel kind
        exact catch_landing_site bridge inputs setting fetched family moves caught targetCaught sameKind kind path
          reader jumpAt arguments tail clear placedAt
  · rcases label with label | pieces
    · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
      rw [family] at jumpFamily
      cases jumpFamily
    · exact absurd family (inputs.piecesNotTry runtime core real lifted folded s t instruction setting pieces fetched)

/-! ### The narrow statement: Front C's `FamilySitesF0` (`Top/LiftHopF0.lean`) -/

/-- The narrow inputs: `FuncInfoOpen` and Front C's `F0Placed` / `F0PlacedOrLabel`. -/
structure FuncInfoF0Open : Prop where
  funcInfo : FuncInfoOpen
  f0Placed : F0Placed
  placedOrLabel : F0PlacedOrLabel

/-- On an F0-only program the only `try`-family instruction a placement fetches is `func_info`. -/
theorem f0_try_is_func_info (bridge : PlacementDecodes) (f0Placed : F0Placed) {World : Type}
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (f0 : F0Only real)
    {s t : State World} {instruction : LiftGuard.SourceInstruction}
    (fetched : folded.fetch s.frame.point = some instruction) (family : instrFamily instruction = .try)
    (site : LiftMixed.FramePlacement core s.frame t.frame) :
    instruction = funcInfoRaise := by
  obtain ⟨ins, first, rest, bytecode, lowered, image⟩ :=
    bridge runtime core real lifted folded s t instruction setting site fetched
  have same := image_try image family
  subst same
  have allowed := (f0Placed runtime core real lifted folded _ _ ins setting f0 site bytecode).1
  simp only [LiftF0Rows.F0Opcodes, List.mem_cons, List.not_mem_nil, or_false] at allowed
  cases first with
  | raise r =>
    exfalso
    rcases LiftTryRaise.decodeRaise_cases (LiftTryRaise.lowerSource_raise_decoded lowered) with
      ⟨opIf, _⟩ | ⟨kind, _, _, _, _, opKind, _⟩
    · rw [opIf] at allowed
      simp [LiftLiteral.raiseOpcode] at allowed
    · rw [opKind] at allowed
      cases kind <;> simp [LiftLiteral.raiseOpcode] at allowed
  | reference i =>
    have tagged := tryReference_of_family family
    obtain ⟨decoded, rfl⟩ := LiftTryDecode.lowerSource_decoded lowered tagged
    generalize hop : ins.opcode.val = op at decoded allowed
    generalize ins.args.val = args at decoded
    cases decoded <;> first | rfl | (exfalso; omega)
  | _ => simp [instrFamily] at family

/-- **The `try` family on the narrow first closure** (`FamilySitesF0 .try`): on an F0-only program
its only member is `func_info`, which raises `function_clause` on both sides. -/
theorem func_info_sites_f0 (inputs : FuncInfoF0Open) : FamilySitesF0 .try := by
  intro bridge pendingDecodes World runtime core real lifted folded entry linkedEntry setting f0 _noApply
    entryClear entryUncaught entryEmpty _safe entryAgree
    s t s' events instruction reached _targetReached fetched family agree _moves
  refine ⟨none, ?_⟩
  rcases inputs.placedOrLabel runtime core real lifted folded entry linkedEntry setting f0 entryClear entryUncaught
    entryEmpty entryAgree s t reached agree with placed | label
  · obtain ⟨site⟩ := placed
    exact func_info_placed bridge inputs.funcInfo setting fetched
      (f0_try_is_func_info bridge inputs.f0Placed setting f0 fetched family site) site
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily

end BeamcProofs.Top.LiftHopGeneric
