/-
**`LIFT-HOP` for any program (workstream D, G0).** The statement of the generic lift hop and its
proof from named parts. Each field of `LiftHopParts` is one open sub-item (G1–G8); once every field
is a theorem over all programs inside the fragment, `liftHop_generic` holds with no per-program
premise. The proof below only composes the fields with proved theorems:

* `LiftResumable.ResumableCoverage.hop`: a resumable coverage of the folded source by the linked
  lifted program gives a `ResumableHop` from the covered entry pair;
* `ResumableHop.trans` with the folded-to-canonical hop (`foldedHop`);
* `LiftVertical.step_project`: on representable rows, the lifted program's step is the step of
  its `FullSsa` projection, which is `input` (`projects`).

The hop is stated on `input = programExt core (linkExternal link)` from the entry of the call in
`input`, not on a witness `linkedStart`, and it needs no native model: only `SourceBoot`.
`ExportedCall.entry` needs the arguments to be terms, which `SourceBoot` does not say, so G2a and
the hop take it as the premise `call.args.all (CallRep.accepts .term) = true` (a booted process's
arguments are external entry values, `BootsAtExports.boot_valid`, discharged at the top).
-/
import BeamcProofs.Top.Obligations
import BeamcProofs.Sim.BeamToSsa.LiftResumable
import BeamcProofs.Spec.RuntimeAtoms

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

namespace LiftHopGeneric

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- The open parts of the generic lift hop, for one lifter output `core` under linkage `link`,
with canonical source `canonicalModules names raw` and full-form translation `input`. Owners and
dates: the workstream D table. -/
structure LiftHopParts {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (link : Frontend.Linkage) (raw : LiftGuard.SourceProgram) (names : LiftSourceNames.ModuleNames)
    (input : FullSsa.Program) (funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable) where
  /-- The linked lifted program. -/
  lifted : LiftSsaExt.Program
  /-- G8a `LIFT-LINK` (Front C): the lifter output links. -/
  links : LiftSsaExt.program core (linkExternal link) funIndex = some lifted
  /-- G1 (Front C): every linked row lowers to a `FullSsa` row. -/
  representable : LiftVertical.Representable lifted
  /-- G8b `LIFT-PROJECT` / L1 (C3): the projection is the full-form translation. -/
  projects : LiftVertical.project lifted = input
  /-- G2a (Front C): an export of the source is an export of `input` with an entry. -/
  entry : ∀ call (process : Process World) start,
    SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
    call.args.all (CallRep.accepts .term) = true →
    ∃ s, call.entry input = some s
  /-- The folded source the coverage is stated against (`LiftIndirect.foldClosureTails`). -/
  folded : LiftGuard.SourceProgram
  /-- G7 (Front C): the folded source refines the canonical source resumably from every safe
  state. -/
  foldedHop : ∀ start : State World,
    SafeFrom (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw)) start →
    Nonempty (ResumableHop (LiftGuard.sourceStep runtime folded)
      (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw)) start start)
  /-- G2b–G6 (Front C, G4 split across D by opcode family): from a booted entry whose folded
  source is safe, a resumable coverage covers the pair (source entry, linked entry). Built from
  entry agreement (G2b), site totality (G4), stop totality (G5) and resumption (G6); a fallback
  `apply`'s dispatch marker is unobservable (`eraseInternalEvents`), so G3 has no premise left by `CoupledCoverage.ofContinuingSites`. -/
  coverage : ∀ call (process : Process World) start s,
    SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
    call.entry input = some s →
    SafeFrom (LiftGuard.sourceStep runtime folded) start →
    ∃ rc : LiftResumable.ResumableCoverage core runtime folded lifted,
      rc.Entry start (State.initial s process call.args)

/-- **The generic lift hop** from its parts: the lifter output links, its projection is `input`,
and from every booted export the full-form translation refines the canonical BEAM source
resumably, from the entry of the same call in `input`. -/
theorem liftHop_generic {World : Type} {runtime : Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {link : Frontend.Linkage} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames} {input : FullSsa.Program}
    (parts : LiftHopParts runtime core link raw names input funIndex) :
    ∃ lifted, LiftSsaExt.program core (linkExternal link) funIndex = some lifted ∧
      LiftVertical.project lifted = input ∧
      ∀ call (process : Process World) start,
        SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
        call.args.all (CallRep.accepts .term) = true →
        ∃ s, call.entry input = some s ∧
          SafeHop (FullSsa.step runtime input)
            (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
            (State.initial s process call.args) start := by
  refine ⟨parts.lifted, parts.links, parts.projects, ?_⟩
  intro call process start boot terms
  obtain ⟨s, entry⟩ := parts.entry call process start boot terms
  refine ⟨s, entry, fun safe => ?_⟩
  obtain ⟨foldedHop⟩ := parts.foldedHop start safe
  obtain ⟨rc, covered⟩ := parts.coverage call process start s boot entry (foldedHop.safe safe)
  have same : LiftSsaExt.step runtime parts.lifted = FullSsa.step runtime input := by
    funext t
    rw [LiftVertical.step_project parts.representable runtime t, parts.projects]
  rw [← same]
  exact ⟨foldedHop.trans (rc.hop covered)⟩

/-! ## G4: site totality, by opcode family

The `continuing` part of the coverage (`LiftReverse.Coverage.continuing`): every continuing source
step from a reachable pair of agreeing states is a `LiftMixed.ContinuingSite`. It splits by the
family of the source instruction (`instrFamily`, a total classification), one obligation
`FamilySites fam` per family, each owned by one member of workstream D:

| family | instructions | owner |
|---|---|---|
| `jump` | `jump` | Front C |
| `arith` | moves, integer / float arithmetic, tuple and cons data, type tests, `SourceGuard`, `SourceData` | Front C |
| `call` | local / external / fun calls, `apply`, `ret`, `makeFun`, closures | Front C |
| `frame` | `redsCheck`, `gcSafepoint`, `nilFill`, `SourceTrim` | Front C |
| `try` | try / catch enter, end, case, `raise`, `reRaise`, `rawRaise`, `buildStacktrace`, `SourceRaise` | G4-try |
| `receive` | `waitTimeout`, `send`, the receive markers, `loopRec`, `recvNext`, `removeMessage`, `recvTimeout` | C2 |
| `binary` | `bs*`, `callBitstringSize` | C3 |
| `map` | `putMapAssoc`, `putMapExact`, `getMapElements`, `hasMapFields` | F-A |
| `select` | `SourceSelect` (`select_val`, `select_tuple_arity`) | F-A |
| `record` | native records (`putRecord`, `updateRecord`, `getRecordElements`, `getRecordField`, …) | F-B |
| `bif` | `callBif` | F-B |

`nif_start` (#1248) becomes its own family `nif` (F-B) when #1248 lands.

Each owner proves `FamilySites fam` over **all** programs: the only premises are `Setting` (the
program is a real lifter output inside the fragment, linked), the safety of the source entry and
the facts of the step itself. The usual proof: case on the instruction; use `Setting` and the
per-row lemmas of `LiftLinkedSites` (`LinkedLift.jump_site`, `.arithmetic_site`, `.frame_site`,
`linked_callee_entry`, …) to find the linked target rows at `t`; close with a constructor of
`ContinuingSite` (most often `.placed site local`) or an existing builder
(`PlacedDirectCall.continuing`, `ContinuingSite.indirectFault`, the try / catch landing
builders). -/

/-- The opcode families of G4. -/
inductive Family where
  | jump | arith | call | frame | try | receive | binary | map | select | record | bif
  deriving DecidableEq, Repr

/-- The family of a primitive. -/
def primFamily : Prim → Family
  | .move => .arith
  | .discard => .arith
  | .add => .arith
  | .sub => .arith
  | .mul => .arith
  | .intDiv .. => .arith
  | .intRem .. => .arith
  | .makeTuple => .arith
  | .tupleGet .. => .arith
  | .consHead => .arith
  | .consTail => .arith
  | .isFloat .. => .arith
  | .requireExact => .arith
  | .requireComparison .. => .arith
  | .boxI64 => .arith
  | .unboxI64 => .arith
  | .floatBox => .arith
  | .floatUnbox => .arith
  | .floatFromTerm => .arith
  | .checkedI64 .. => .arith
  | .wrapI64 .. => .arith
  | .cmpI64Lt => .arith
  | .cmpI64Eq => .arith
  | .cmpI64LtTerm => .arith
  | .cmpI64EqTerm => .arith
  | .reRaise => .try
  | .rawRaise => .try
  | .buildStacktrace => .try
  | .bsStartMatch => .binary
  | .bsEnsure .. => .binary
  | .bsEnsureAtLeast .. => .binary
  | .bsTestTail .. => .binary
  | .bsGetInteger .. => .binary
  | .bsGetBinary .. => .binary
  | .bsGetPosition => .binary
  | .bsGetTail => .binary
  | .bsMatchBits .. => .binary
  | .bsSetPosition => .binary
  | .bsSkip .. => .binary
  | .bsCreateBin .. => .binary
  | .putMapAssoc => .map
  | .putMapExact => .map
  | .getMapElements => .map
  | .hasMapFields => .map
  | .putRecord .. => .record
  | .updateRecord .. => .record
  | .getRecordElements .. => .record
  | .makeFun .. => .call
  | .callBif .. => .bif
  | .callBitstringSize .. => .binary
  | .send => .receive
  | .recvMarkerReserve => .receive
  | .recvMarkerBind => .receive
  | .recvMarkerUse => .receive
  | .recvMarkerClear => .receive
  | .loopRec => .receive
  | .recvNext => .receive
  | .removeMessage => .receive
  | .gcSafepoint .. => .frame
  | .typeTest .. => .arith
  | .nilFill .. => .frame
  | .recvTimeout => .receive
  | .floatLoad => .arith
  | .floatArith .. => .arith
  | .floatNegate => .arith
  | .bsGetUtf .. => .binary
  | .bsGetFloat .. => .binary
  | .bsGetBinaryAll .. => .binary
  | .tupleSet .. => .arith
  | .getRecordField .. => .record
  | .updateNativeRecord .. => .record
  | .createRecord .. => .record
  | .createRecordPending .. => .record
  | .fixnumChecked .. => .arith

/-- The family of a source instruction. Total: every instruction has exactly one family. -/
def instrFamily : LiftGuard.SourceInstruction → Family
  | .reference (.exec op _ _ _) => primFamily op
  | .reference (.jump _) => .jump
  | .reference (.tryEnter _ _) | .reference (.tryEnd _) | .reference (.tryCase _)
  | .reference (.tryCaseEnd _) | .reference (.catchEnter _ _) | .reference (.catchEnd _)
  | .reference (.raise _ _ _) => .try
  | .reference (.callLocal _ _ _) | .reference (.callExt _ _ _ _) | .reference (.callFun _ _ _)
  | .reference (.apply _ _ _ _) | .reference (.ret _) => .call
  | .reference (.nifStart _ _ _) => .call
  | .reference (.waitTimeout _ _) | .reference (.wait _) => .receive
  | .reference (.redsCheck _) => .frame
  | .guard _ | .data _ => .arith
  | .select _ => .select
  | .raise _ => .try
  | .missingClosure | .tailClosure _ _ => .call
  | .trim _ => .frame

/-- **The lifter's closure tail-call decision.** `selected` marks exactly the source points where
the lifter emits a closure tail call: at every source point lowered from bytecode index `index`
of a linked function (`offsets[index] ≤ pc < offsets[index + 1]`) whose instruction is a
`call_fun` / `call_fun2` (opcodes 75 / 178, the only instructions whose lowering reads it; C3
ruling 12-13), `selected` holds iff
`FnLift.tail_after` (`ssa/lift.rs`, `call_fun`/`call_fun2`: the next instructions are
`[deallocate N] return` in the same block and the handler stack is empty) is positive at the
emission state of `index`. Only `callFun _ _ (.keep 0)` reads it (`LiftIndirect.foldInstruction`). -/
def TailSitesExact (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] (selected : Point → Bool) : Prop :=
  ∀ (f : BeamcCore.Opt.ssa.SsaFunction) (lifted : LiftMixed.LinkedLift core f)
    (context : Frontend.Context) (block index : Usize) (state : BeamcCore.Lift.ssa.lift.FnLift)
    (n : Usize) (lo hi pc : Nat),
    context.module = lifted.input.m →
    context.modAtom = f.mod_atom.val →
    (∃ ins, lifted.input.m.code.val[index.val]? = some ins ∧
      (ins.opcode = 75#u16 ∨ ins.opcode = 178#u16)) →
    lifted.emitsIn block index state →
    BeamcCore.Lift.ssa.lift.FnLift.tail_after state lifted.input index block = ok n →
    context.offsets[index.val]? = some lo →
    context.offsets[index.val + 1]? = some hi →
    lo ≤ pc → pc < hi →
    (selected ⟨context.modAtom, pc⟩ = true ↔ 0 < n.val)

/-- **A real lifter output, with its names.** `core` is the lifter output of a real `.beam`
program `beam`, each module decoded and validated by `decode_module` (`CompileSpec.decoded`;
`Frontend.decode_module_operands` inverts the operand checks) and inside the fragment, and
`canonicalModules names raw` is its canonical source under `link`, projected from the plan
`plan`; `tailSites` is the lifter's own closure tail-call decision (`TailSitesExact`). The
linkage, plan, names, record table and tail sites are fields, so every G4 family sees the same
ones (`Setting`, `SourceImage`). -/
structure RealLift (core : BeamcCore.Opt.ssa.SsaProgram) where
  link : Frontend.Linkage
  beam : BeamcCore.Lift.beam.BeamProgram
  plan : BeamcCore.Lift.ssa.program.LiftPlan
  raw : LiftGuard.SourceProgram
  names : LiftSourceNames.ModuleNames
  decoded : ∀ m ∈ beam.modules.val, ∃ bytes decoded,
    beamc_core.beam.decode_module bytes = ok (.Ok decoded) ∧ m = stripReflection decoded
  lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core)
  prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan)
  inFragment : ∀ i m, beam.modules.val[i]? = some m →
    Fragment.InFragment link m (moduleLiterals link beam.modules.val i)
  projects : LiftSourceNames.projectModules link plan (moduleLiterals link beam.modules.val) =
    some (raw, names)
  /-- `LINK-NAMES`: the linkage's names are the lifter's atom table. A real output is one the
  certified run links under the compiler's atom table (`Stmt.realLift`'s premise
  `link.names = st.core.atom_table.val`, from the headline's loader clause and `imageAtoms`). -/
  linkNames : link.names = core.atom_table.val
  /-- The source points where the lifter emits a closure tail call. -/
  tailSites : Point → Bool
  /-- Exact for every linked lift of `core` attributed to this source (`ProgOf.prog core` names
  `⟨beam, link, moduleLiterals link beam.modules.val⟩`, the instance `Setting.prog` uses). -/
  tailExact : ∀ inst : LiftMixed.ProgOf core,
    inst.prog = some ⟨beam, link, moduleLiterals link beam.modules.val⟩ →
    @TailSitesExact core inst tailSites

namespace RealLift

variable {core : BeamcCore.Opt.ssa.SsaProgram}

/-- The record table the projection resolves pending record creations with
(`LiftSourceNames.projectModules`). -/
noncomputable def records (real : RealLift core) : Nat → Nat → Option RecordLayout :=
  LiftSourceNames.programRecords real.link real.plan (moduleLiterals real.link real.beam.modules.val)

/-- The FunT index table of this lifter output (`LiftFunIndex.funIndexOf` of its plan): the table
`Stages.funIndex` names at a certified run whose beam program is `real.beam`. -/
def funTable (real : RealLift core) : Option Opt.Extracted.CoreToFullSsa.FunIndexTable :=
  some (LiftFunIndex.funIndexOf real.plan)

/-- The canonical source. -/
def canonical (real : RealLift core) : LiftGuard.SourceProgram :=
  LiftSourceNames.canonicalModules real.names real.raw

/-- The canonical source with the closure tails the lifter tail-calls folded. -/
def folded (real : RealLift core) : LiftGuard.SourceProgram :=
  LiftIndirect.foldClosureTails real.tailSites real.canonical

/-- The program a real lifter output is relative to (`LIFT-PLACEMENT-ORIGIN`): its BEAM program,
its linkage and each module's literal table. -/
noncomputable def source (real : RealLift core) : LiftMixed.ProgSource :=
  ⟨real.beam, real.link, moduleLiterals real.link real.beam.modules.val⟩

/-- The `ProgOf` instance of a real lifter output: it names `real.source`. -/
@[reducible] noncomputable def progOf (real : RealLift core) : LiftMixed.ProgOf core :=
  ⟨some real.source⟩

end RealLift

/-- `core` is a real lifter output whose canonical source is `canonicalModules names raw` under
`link`: the `RealLift` fields with those three fixed. -/
def RealOutput (core : BeamcCore.Opt.ssa.SsaProgram) (link : Frontend.Linkage)
    (raw : LiftGuard.SourceProgram) (names : LiftSourceNames.ModuleNames) : Prop :=
  ∃ real : RealLift core, real.link = link ∧ real.raw = raw ∧ real.names = names

/-- What a G4 lemma may assume about the program: `core` is the real lifter output `real`,
`lifted` its linked lifted program, and `folded` its canonical source with the lifter's closure
tail calls folded (`real.tailSites`). Nothing per program beyond this; `real` is a parameter, so
the names, record table and tail sites a family uses are those of `SourceImage`. `atoms` relates
`runtime` to the program only through the linked atom table: the runtime's well-known atom fields
agree with it (`RuntimeAtomsAgree`, the same clause as the native model's `InternedAtomsAgree`),
so a family whose source raises or matches a runtime atom (`try_clause`, `EXIT`, ...) can name the
table entry the lifter emits. -/
structure Setting {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program)
    (folded : LiftGuard.SourceProgram) : Prop where
  links : LiftSsaExt.program core (linkExternal real.link) real.funTable = some lifted
  fold : folded = real.folded
  atoms : RuntimeAtomsAgree real.link.names runtime
  /-- The `ProgOf` instance in scope names this program (`LIFT-PLACEMENT-ORIGIN`): every placement's
  `LinkedLift.origin` and `FramePlacement.contextOrigin` are about `real`. -/
  prog : LiftMixed.ProgOf.prog core = some real.source

/-! ### The parts as named statements over every real lifter output

One row each in V5's `General.stages.tsv`; each is proved by a theorem of exactly this type. -/

/-- G8a `LIFT-LINK` (Front C): every real lifter output links. -/
def LinksAll : Prop :=
  ∀ (funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable) core link raw names, RealOutput core link raw names →
    ∃ lifted, LiftSsaExt.program core (linkExternal link) funIndex = some lifted

/-- G1 (Front C): the linked rows of every real lifter output lower to `FullSsa` rows. -/
def RepresentableAll : Prop :=
  ∀ (funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable) core link raw names lifted, RealOutput core link raw names →
    LiftSsaExt.program core (linkExternal link) funIndex = some lifted → LiftVertical.Representable lifted

/-- G8b `LIFT-PROJECT` / L1 (C3): the projection of the linked lifted program is the full-form
translation. -/
def ProjectsAll : Prop :=
  ∀ (funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable) core link raw names lifted, RealOutput core link raw names →
    LiftSsaExt.program core (linkExternal link) funIndex = some lifted →
    Opt.Extracted.CoreToFullSsa.programExt core (linkExternal link) funIndex = some (LiftVertical.project lifted)

/-- G2a (Front C): an exported call the canonical source boots has an entry in the full-form
translation. -/
def EntryAll : Prop :=
  ∀ (funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable) core link raw names input, RealOutput core link raw names →
    Opt.Extracted.CoreToFullSsa.programExt core (linkExternal link) funIndex = some input →
    ∀ {World : Type} call (process : Process World) start,
      SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
      call.args.all (CallRep.accepts .term) = true →
      ∃ s, call.entry input = some s

/-- G7: closure-tail folding refines any source resumably from every safe state. -/
def FoldedHopAll : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (selected : Point → Bool)
    (source : LiftGuard.SourceProgram) (start : State World),
    SafeFrom (LiftGuard.sourceStep runtime source) start →
    Nonempty (ResumableHop (LiftGuard.sourceStep runtime (LiftIndirect.foldClosureTails selected source))
      (LiftGuard.sourceStep runtime source) start start)

/-- The folded source instruction `instruction` at `point` is the image of the lowered piece
`first`: record resolution with the program's table (`resolveRecords real.records`), canonical
closure names (`canonicalInstruction real.names`) and the lifter's closure-tail fold
(`foldInstruction real.canonical real.tailSites point`). Each is the identity outside its own
opcodes (`createRecordPending`, `makeFun`, `callFun` in tail position). -/
def SourceImage {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] (real : RealLift core)
    (point : Point) (first instruction : LiftGuard.SourceInstruction) : Prop :=
  instruction = LiftIndirect.foldInstruction real.canonical real.tailSites point
    (LiftSourceNames.canonicalInstruction real.names (LiftSourceNames.resolveRecords real.records first))

/-- **The shared G4 bridge (Front C, G3b): a placed frame decodes its source instruction.** At
any frame placement (no reachability premise: the placement fixes the function, the bytecode
index and its source PC), the folded source instruction at `s` is the image
of the first piece that the reference front end lowers from the bytecode instruction at the
placement's index. Every family uses it to turn `folded.fetch` into the bytecode instruction the
lifter emitted from. Families take it as a premise (`FamilySites`) until it is proved. -/
def PlacementDecodes : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (instruction : LiftGuard.SourceInstruction),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    folded.fetch s.frame.point = some instruction →
    ∃ ins first rest, site.lifted.input.m.code.val[site.bytecode.val]? = some ins ∧
      LiftGuard.lowerSource site.context s.frame.point.pc ins = some (first :: rest) ∧
      SourceImage real s.frame.point first instruction

/-- **The shared G4 bridge for a pending block label (Front C, G3b).** A source frame one row
before a placed block label (`PendingBlockLabel`: the bytecode `label`, opcode 1) fetches the
label's lowering, the jump to the next row. -/
def PendingDecodes : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World),
    Setting runtime core real lifted folded →
    LiftMixed.PendingBlockLabel core s.frame t.frame →
    folded.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1)))

/-- At a pending block label the source instruction is in the `jump` family: every other family
rules out the `PendingBlockLabel` branch of `StatesAgree.active` with this. -/
theorem pendingBlockLabel_family (pending : PendingDecodes) {World : Type} {runtime : Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : State World} {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded)
    (label : LiftMixed.PendingBlockLabel core s.frame t.frame)
    (fetched : folded.fetch s.frame.point = some instruction) :
    instrFamily instruction = .jump := by
  rw [pending runtime core real lifted folded s t setting label] at fetched
  cases fetched
  rfl

/-- **The G4 obligation of one family.** From a safe source entry `entry` agreeing with the
linked entry `linkedEntry`, every reachable pair of agreeing states whose source instruction is
in family `fam` and takes a continuing step is a continuing site, of some target width (`LiftMixed.ContinuingSite` fixes it per constructor: `registers` 0, `literalMove` 1, `jumpToLabel` count + 1, ...). -/
def FamilySites (fam : Family) : Prop :=
  PlacementDecodes → PendingDecodes →
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry linkedEntry : State World),
    Setting runtime core real lifted folded →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    LiftMixed.StatesAgree core lifted entry linkedEntry →
    ∀ (s t s' : State World) (events : Trace) (instruction : LiftGuard.SourceInstruction),
      Reachable (LiftGuard.sourceStep runtime folded) entry s →
      Reachable (LiftSsaExt.step runtime lifted) linkedEntry t →
      folded.fetch s.frame.point = some instruction →
      instrFamily instruction = fam →
      LiftMixed.StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width

/-- A continuing source step fetched an instruction. -/
theorem fetch_of_next {World : Type} {runtime : Runtime World} {p : LiftGuard.SourceProgram}
    {s s' : State World} {events : Trace}
    (moves : LiftGuard.sourceStep runtime p s = .next events s') :
    ∃ instruction, p.fetch s.frame.point = some instruction := by
  cases p with
  | reference old =>
    cases fetched : (old.code s.frame.point.modAtom)[s.frame.point.pc]? with
    | none =>
      simp [LiftGuard.sourceStep, FullBeam.step, State.currentModule, fetched] at moves
    | some ins => exact ⟨.reference ins, by simp [LiftGuard.SourceProgram.fetch, fetched]⟩
  | extended tables code =>
    cases fetched : (code s.frame.point.modAtom)[s.frame.point.pc]? with
    | none => simp [LiftGuard.sourceStep, State.currentModule, fetched] at moves
    | some ins => exact ⟨ins, by simp [LiftGuard.SourceProgram.fetch, fetched]⟩

/-- **G4 from its families**: the `continuing` field of a coverage scoped to the linked entry
(`LiftReverse.Coverage … entry (some linkedEntry)`). -/
theorem continuing_of_families (bridge : PlacementDecodes) (pending : PendingDecodes) (families : ∀ fam, FamilySites fam)
    {World : Type}
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {entry linkedEntry : State World}
    (setting : Setting runtime core real lifted folded)
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (entryAgree : LiftMixed.StatesAgree core lifted entry linkedEntry) :
    ∀ s t s' events,
      Reachable (LiftGuard.sourceStep runtime folded) entry s →
      LiftReverse.CoverageTarget runtime lifted (some linkedEntry) t →
      LiftMixed.StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width := by
  intro s t s' events reached targetReached agree moves
  obtain ⟨instruction, fetched⟩ := fetch_of_next moves
  exact families (instrFamily instruction) bridge pending runtime core real lifted folded entry
    linkedEntry setting safe entryAgree s t s' events instruction reached targetReached fetched rfl agree
    moves

/-! ### G2b–G6 over every real lifter output, and the assembly -/

/-- G2b–G6 (Front C; G4 by family): for every real lifter output, from a booted entry whose
folded source is safe, a resumable coverage of the folded source by the linked lifted program
covers the pair (source entry, entry of the same call in the full-form translation). -/
def CoverageAll : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program)
    (folded : LiftGuard.SourceProgram),
    Setting runtime core real lifted folded →
    ∀ input, Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input →
    ∀ call (process : Process World) start s,
      SourceBoot real.canonical call process start →
      call.entry input = some s →
      SafeFrom (LiftGuard.sourceStep runtime folded) start →
      ∃ rc : LiftResumable.ResumableCoverage core runtime folded lifted,
        rc.Entry start (State.initial s process call.args)

/-- **The assembly.** The named parts over every real lifter output give `LiftHopParts` for each
real lifter output, with `input` its full-form translation. -/
theorem liftHopParts_of_all (links : LinksAll) (representable : RepresentableAll)
    (projects : ProjectsAll) (entries : EntryAll) (foldedHop : FoldedHopAll) (coverage : CoverageAll)
    {World : Type} (runtime : Runtime World) {core : BeamcCore.Opt.ssa.SsaProgram}
    (real : RealLift core) (atoms : RuntimeAtomsAgree real.link.names runtime) :
    ∃ input, Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input ∧
      letI : LiftMixed.ProgOf core := real.progOf
      Nonempty (LiftHopParts runtime core real.link real.raw real.names input real.funTable) := by
  have output : RealOutput core real.link real.raw real.names := ⟨real, rfl, rfl, rfl⟩
  obtain ⟨lifted, linked⟩ := links real.funTable core real.link real.raw real.names output
  have projected := projects real.funTable core real.link real.raw real.names lifted output linked
  letI : LiftMixed.ProgOf core := real.progOf
  have setting : Setting runtime core real lifted real.folded := ⟨linked, rfl, atoms, rfl⟩
  refine ⟨LiftVertical.project lifted, projected, ⟨{
    lifted := lifted
    links := linked
    representable := representable real.funTable core real.link real.raw real.names lifted output linked
    projects := rfl
    entry := fun call process start boot terms =>
      entries real.funTable core real.link real.raw real.names _ output projected call process start boot terms
    folded := real.folded
    foldedHop := fun start safe => foldedHop runtime real.tailSites real.canonical start safe
    coverage := fun call process start s boot entry safe =>
      coverage runtime core real lifted real.folded setting _ projected call process
        start s boot entry safe
  }⟩⟩

/-- **The generic lift hop from the named parts**, for every real lifter output. -/
theorem liftHop_of_all (links : LinksAll) (representable : RepresentableAll)
    (projects : ProjectsAll) (entries : EntryAll) (foldedHop : FoldedHopAll) (coverage : CoverageAll)
    {World : Type} (runtime : Runtime World) {core : BeamcCore.Opt.ssa.SsaProgram}
    (real : RealLift core) (atoms : RuntimeAtomsAgree real.link.names runtime) :
    ∃ input, Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input ∧
      ∃ lifted, LiftSsaExt.program core (linkExternal real.link) real.funTable = some lifted ∧
        LiftVertical.project lifted = input ∧
        ∀ call (process : Process World) start,
          SourceBoot real.canonical call process start →
          call.args.all (CallRep.accepts .term) = true →
          ∃ s, call.entry input = some s ∧
            SafeHop (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
              (State.initial s process call.args) start := by
  letI : LiftMixed.ProgOf core := real.progOf
  obtain ⟨input, projected, ⟨parts⟩⟩ :=
    liftHopParts_of_all links representable projects entries foldedHop coverage runtime real atoms
  exact ⟨input, projected, liftHop_generic parts⟩

end LiftHopGeneric

end BeamcProofs.Top
