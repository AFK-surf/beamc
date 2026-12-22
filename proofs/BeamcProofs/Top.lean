/-
# The end-to-end correctness statement of `compile_program`

`compile_program_sound_x86_64` and `compile_program_sound_aarch64` state what the whole proof
effort is for: if the compiler turns the raw `.beam` bytes into an image, then running the
final bytes of that image on the target ISA, with the trusted runtime model (BIF calls, sends,
receives and copying GC at safepoints, `NativeModel`), only does what the BEAM source program
may do, as long as the source program has defined behavior.

In one sentence: a native execution either refines the source program, or, after some prefix of
the events it has emitted (each also a source event), the whole instance ends because the runtime
ran out of resources or found one of its invariants violated, or the program called `erlang:halt/2`
(fail-stop, `EventABI.failStopAt`).

**Scope.** The conclusion covers one process over its **whole life**, across every blocking
`receive` and wake-up: the source is observed through `resumeStep` (`Top/Resumable.lean`), in
which a blocked step (`Spec/FullMachine.lean:303`) is resumed by re-stepping the suspended state,
which re-polls the runtime as the scheduler does. Processes are started at exported functions
(`NativeModel.boot`); one spawned with a closure is not covered (`BOOT-CLOSURE`). Everything
outside the process (other processes, message arrival, links, ETS) is the trusted oracle
`Runtime` (TCB item `TCB-ORACLE`), and the native model's message events must agree with it
(`NativeModel.Coherent`, an explicit premise).

**The certified build.** The conclusion covers one build mode only, the certified build:
* every translation validator and checker the proof relies on runs (`verify_selection`,
  `verify_encoded`, the lowering checks);
* no build cache is read or written: the `--cache-dir` content-addressed store and everything
  keyed through it (IRC register-allocation witnesses, `incremental.rs`; whole-program and
  pre-tree-shake objects; the link cache, `link_cache_key`, whose hit supplies the final artifact),
  `v3_cache`, `backend_cache`, and the Wasm module store (`wasm.rs`);
* the optimizer does not run: the lifter output goes to `lower_rt` unchanged (`OptimizeStep`,
  `compile_program_with`); a pass comes back into the certified build only with a hop stated on
  `programExt`.

The default production build is outside the conclusion until it coincides with the certified
build; each switch the default build does not set is a scope row (`SCOPE-VERIFY-*`,
`SCOPE-NOCACHE`, `SCOPE-PROOFMODE`, printed by `top-obligations.sh`).

**Today the certified build is a parameter only the optimizer step reads.** The per-stage
switches behind the three switches above (Front K's `pass_enabled`, C2's lowering checks, V2's
`linear_check`, B2's encoding route) are not on `main` yet; the top theorems name the mode
(`certifiedMode`), the other stages do not read it. What exists: omitting `--cache-dir` turns every cache above off (they all
go through `cas::Cas`); `BEAMC_VERIFY_SELECTION=strict` and `BEAMC_VERIFY_ENCODED=1` turn the two
validators on. The orchestration is a definition (`Production.compileProgram` is the extracted
`compile_program_with`, ORCH) and takes the build mode (`build_mode`, `mode : u64`); the top
theorems are stated at `certifiedMode` (`build_mode::CERTIFIED_BUILD`, as extracted), so the
certified build is one value of that parameter, not a claim about the build outside Lean. The
optimizer bypass reads the mode (`OptimizeStep`: in the certified build only the read-only
`wf::check_program` runs and the optimizer step is the identity, so the optimizer fields of
`OpenObligations` are owed only by the default build); the per-stage switches (Front K's
`stage_proven`, C2) read it when they land.

Progress is measured on two axes next to `OPEN TOTAL`: coverage (the share of functions and
modules of the OTP corpus the certified build accepts) and cost (the certified build's compile
time against the default build's).

**The modelled fragment.** The conclusion is non-vacuous only for programs inside the fragment
the reference semantics models; for any other program the source side does not exist or gets
stuck at once and the statement says nothing. Today the fragment is: (1) every instruction's
opcode has a branch in the reference front end (`Frontend/DecodeInstructions.lean` and
`LiftGuard`): about 95 of the 137 opcodes the lifter accepts, so of the 98 `stdlib` modules of
OTP 29.1.2 only 5 lie entirely inside (`SCOPE-FRAGMENT` rows; E1's measurement at `624f00da`);
(2) every literal decodes to a value under `model.link` (`DECODE-LIT-TOTAL`); (3) the module's
FunT index / label, export keys and record names are unique, which the decoder checks
(`validate_module`'s `check_conformance`; the rows go once that check is proved to imply them),
and its atom names are unique, which neither the decoder nor OTP requires (a repeated name is
harmless; the reference front end is to stop requiring it) (`SCOPE-FRAGMENT`); and (4)
`model.link` is the compiler's atom table, an explicit premise (`LinkAgrees`). Condition (3),
and condition (1) for the opcode groups `Top/Fragment.lean`
lists, are `Fragment.InFragment`. The certified build decides part of it itself and fails closed
outside (`CompileSpec.inFragment_decided`, `Top/FragmentDecide.lean`: `F1`, `F2`, `F6`, `S1`,
`U2`–`U5` and the handler heads); the rest is the explicit premise `InFragmentAll`
(`InFragmentRest`, one field per remaining `SCOPE-FRAGMENT` row); an opcode in no listed group
stays under `DECODE-PROJ`.

* **Compiler**: the hypothesis is that the production driver turned the raw module bytes into the
  loaded image `obj` (`Production.driver … = some obj`). The driver compiles the modules in its
  canonical order (sorted by name, on_load modules in input order: `Production.canonicalOrder`),
  so the source program is that of the reordered list. The unextracted production functions
  are explicit parameters (`Production`); obligations `ORCH` and `DRIVER` say how they decompose:
  the driver's sections agree with `compile_program`'s image (`DriverAgrees`), and
  `compile_program` is `CompileSpec` — the extracted `decode_module`, `lift_program`,
  `optimize_program`, `lower_program` and `select_and_validate_mode` (no jump tables in the certified build), chained exactly
  as `crates/beamc-core/src/lib.rs:41` does — followed by `encode_program` / `attach`.
* **Source**: `SourceOfModules raw`, the decoded modules under the reference `FullBeam` semantics
  (`LiftGuard.sourceStep`), started at the exported function the native process was started at.
  Its local closures are numbered as the lifter numbers them (`LiftSourceNames.canonicalModules`,
  FunT index ↦ lifter `FuncId`); since `fn` values are observable, the refined program is the
  renumbered one (interface mismatch M3, Front C).
* **Condition**: `SafeFrom` — no source run gets stuck, across blocks and wake-ups (the resumed
  form of `SourceSafe`; see its docstring: the theorem gives no guarantee for a `.beam` file whose
  behavior the BEAM semantics leaves undefined).
* **Conclusion**: `NativeRefinesObs`, `NativeRefines` against the resumed source with the stack
  trace of every exit dropped on both sides (`SCOPE-STACKTRACE`, `Refine/Strip.lean`: beamrt
  records the real frames, the source the raise operand; class and reason are still compared),
  quantified over **every** native
  execution of the final bytes (`EventPath` of the ISA + runtime event semantics): its
  language-level events (world interactions and results: `eraseInternalEvents` drops yields, GC
  checks and the `evApply` / `evFunCall` call-path markers) are a prefix of a source run's; a native exit or return is a source exit
  or return with the same events; the native machine never gets stuck (each reachable state
  steps, ends, is a runtime fail-stop state, at which the instance ends after the events
  emitted so far, or is a stack exhaustion at a grow call, at which the runtime ends that process
  with `system_limit` and the instance runs on); and an infinite native
  run is matched by an infinite source run with the same language-level events — a process
  waiting forever is a source that re-polls forever. The proof is one composition
  (`resumable_refines`): each hop is an instance of the resumable refinement interface — lift and
  the optimizer / `lower_rt` stages `ResumableHop`s, the backend a `NativeSimulation`, which
  covers every native edge, so no vacuous group selection can make it hold.
* **Open steps**: `EndToEndObligations` / `OpenObligations` (`Top/Obligations.lean`), one field
  per step that is not proved on `main`, with its owner. `proofs/scripts/top-obligations.sh` counts them.

Default build: the closure of `BeamcProofs.Top` is 905 modules since the boot premise states G1
(#1210: `Sim.MachEv`, `FullRepr`, `Sim.MachToIsa.BootEntered` / `AbiReal`; 900 before).

Targets: `beamc_core::Target` has three constructors (Linux x86-64, Linux AArch64, macOS AArch64),
all covered; the OpenBSD and Wasm targets of `AGENTS.md` are outside `compile_program`'s `Target`.

`META` obligations (no Lean object to state them against, listed by `top-obligations.sh`):
removable by extraction — each `Production` function is the Rust function it stands for
(`compile_program`, `encode_program` + `attach`, `reflected_fun_ids_for_low`), `Image` is how a
`CompiledProgram` is loaded, `stripReflection` is `from_module`'s effect; assertions about the
driver code, which is not extracted (`ASSUMED-DRIVER`: argued and tested, not proved, not counted
in `OPEN TOTAL`); and the trusted base (TCB): the system linker and loader, the `NativeModel`,
the Lean ISA models, the reference semantics itself (its faithfulness to OTP is the premise the
whole statement rests on; the evidence is a `Prim.eval`-level differential, `SPEC-OTP`), the
Aeneas extraction and the Lean kernel.

**Degenerate trusted models.** The theorem's content is relative to `NativeModel`, which is not
checked against `beamrt`. These choices would make it say less than it seems to:
* `boot` is empty: the statement is vacuous. The premise `BootsAtExports` (`Top/Boot.lean`)
  ties `boot` to the image's export table: a process starts only at an entry of it, with the
  target's pc there, and every entry can be started with arguments that are values of the
  program (the conclusion's first clause). An empty table still boots nothing; that every export
  of the source has an entry is the open obligation `BOOT-ENTRY`;
* `funs` (`BootsAtExports`) is not the program's signature table: the arguments a process starts
  with are then checked against other functions; hence the premise `FunsAgree`;
* `literals` (`BootsAtExports`'s G1, `BootEnteredX86` / `BootEnteredA64 abiReal literals`) is a
  universally quantified binder: what the premise says depends on the value chosen, and a value
  other than the object's constant area makes G1 describe another heap. `Image` does not carry the
  constant area yet; once it does, the theorems pass it instead (`BOOT-LITERALS`, with
  `IMAGE-DATA`). The `ProcessCtx` layout is fixed: `abiReal` (`Sim/MachToIsa/AbiReal.lean`);
* `bootRet` lies inside the object's text: a return from the entry would land in compiled code.
  `BootsAtExports` requires `text.length < bootRet` (`R-RT-BOOT-RET`);
* `boot` misses real start states (a `beamrt` spawn path it does not model): those processes are
  not covered (`META-LOAD`; closure starts are `BOOT-CLOSURE`);
* `abi` declares arbitrary states final (`EventFinal`): `progress` holds trivially there, and
  `terminal` then claims those ends are source ends.
* `abi` declares runtime events (`bifAt`, `gcAt`, `otherEvent`) at ordinary instructions: an
  event edge is then always available there, so a state on which the ISA is stuck still makes
  progress and `progress` no longer rules out stuck ISA states. The premise `MarksRuntime`
  (`Top/MarksRuntime.lean`, Q1 `CodeQuiet`) excludes it: inside the text no runtime event is
  marked;
* `abi` declares fail-stop states (`failStopAt`) where the runtime does not end the instance:
  `progress` holds trivially there and the run is cut off silently. `META-RT` therefore lists
  the runtime's fail-stop exits; that the instance really ends there (rather than hangs) still
  has two corner cases in writing the fail-stop line to stderr (`FAILSTOP-HANG`), and nothing yet bounds when compiled code
  reaches a fail-stop state (`FAILSTOP-SCOPE`). `MarksRuntime` (Q4 `FailStopScope`) confines
  fail-stop marks to relocated runtime thunks, and (Q5 `EnvEndScope`) process-end marks (`envEndAt`, where
  `progress` likewise holds trivially and nothing bounds when) to relocated calls to the grow
  thunk (stack exhaustion) or to a thunk whose row may exit while the runtime holds a pending
  exit for the process (a kill by a fetched exit signal, ENV-END), and (Q2 `ReturnLanding`) makes `bootRet` mark
  exactly the process's result or exit;
* `link` is not the compiler's atom table: the source program's atoms mean something else (an
  empty `link` makes every atom unresolvable); hence the premise `LinkAgrees`;
* the runtime's ids of its well-known atoms name other atoms of the program: caller-sensitive
  dispatch (`erlang` / `load_nif`) would then see the wrong call, and the terms the runtime builds
  (`try_clause`, `EXIT`, `timeout_value`, `badfield`, `novalue` tags, `infinity`, `all`) the wrong
  atom; hence the premise `InternedAtomsAgree` (`Spec.RuntimeAtomsAgree` at `link.names`).
`META-LOAD` therefore requires `ExportBoot.entered` to be the state every spawn of `beamrt` at an
export builds, and `META-RT`
requires `abi` to mark exactly the runtime's exits, returns and runtime-call sites, and nothing
else, inside the called row's domain at runtime-call states (`RowSem.pre`, a premise of
`THUNK-RETURN`; `PreHere` proves that a certified run's calls meet it). The theorem does not promise
that a certified program never stops: its progress accepts a fail-stop at any thunk entry, and that
beamrt stops only at the registered places is `META-RT`'s, trusted.
-/
import BeamcProofs.Top.Obligations
import BeamcProofs.Top.LiftHopGeneric
import BeamcProofs.Top.LiftHopShared
import BeamcProofs.Top.LiftHopReads
import BeamcProofs.Top.LiftHopF0
import BeamcProofs.Top.LiftHopF0Lowered
import BeamcProofs.Top.LiftHopF0Jump
import BeamcProofs.Top.LiftHopF0Assembly
import BeamcProofs.Top.LiftHopF0Fetch
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftHopF0Layout
import BeamcProofs.Top.LayoutXOperand
import BeamcProofs.Top.LiftHopF0Decodes
import BeamcProofs.Top.LiftHopF0Stops
import BeamcProofs.Top.LiftHopF0FuncInfo
import BeamcProofs.Top.LiftHopF0PlacedOrLabel
import BeamcProofs.Top.LiftHopF0Closed
import BeamcProofs.Top.LiftHopF0Entry
import BeamcProofs.Top.LiftHopF0EntryRow
import BeamcProofs.Top.Orch
import BeamcProofs.Top.Boot
import BeamcProofs.Sim.MachToIsa.BootEntered
import BeamcProofs.Sim.MachToIsa.AbiReal
import BeamcProofs.Top.MarksRuntime
import BeamcProofs.Top.FragmentDecide

namespace BeamcProofs.Top

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.EndToEnd
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents ExportedCall)

/-- The conclusion about one source program and the final bytes `obj`: every process the loader
starts at an exported function corresponds to a source entry, and from every source entry with
defined behavior across every block and wake-up (`SafeFrom`) every native execution refines the
source **with scheduler resumption** (`resumeStep`): the whole life of the process is covered. -/
def EndToEndRefines {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (obj : Image) (source : LiftGuard.SourceProgram) : Prop :=
  ∀ call process native, model.boot obj call process native →
    (∃ start, SourceBoot source call process start) ∧
    ∀ start, SourceBoot source call process start →
      SafeFrom (LiftGuard.sourceStep model.runtime source) start →
      NativeRefinesObs (NativeEdge isa reds model obj) model.abi native
        (LiftGuard.sourceStep model.runtime source) start

/-- **The runtime's atom table is the compiler's.** The reference front end resolves the module's
atoms through `link` (`Frontend.atomId`), and the compiled program through its own atom table; the
two meanings agree only if they are the same table. `model.link` is a parameter of the theorem,
so this is an explicit premise (like `NativeModel.Coherent`), guaranteed by the loader /
runtime model, not an open obligation; `top-obligations.sh` lists it with the other premises.
It is satisfiable for every `extra` at once: `st.core` is `lift_program` of the decoded
modules (`CompileSpec.decoded` / `.program` / `.lifted`, all deterministic), which `extra` does not
enter, so every `CompileSpec` of one raw input has the same atom table. The proof does not use it
yet: it restricts the theorem to models in which the source's atoms mean what the compiler's do,
and the derivation of `BOOT-EXPORT` (E1) will use it. -/
def LinkAgrees (link : Frontend.Linkage) (raw : List (Slice Std.U8)) (target : Target)
    (witness : witness.ProgramWitness) : Prop :=
  ∀ mode extra st, CompileSpec mode raw target witness extra st → link.names = st.core.atom_table.val

/-- **The runtime's function signatures are the compiled program's** (explicit premise, like
`LinkAgrees`): `funs`, the table `BootsAtExports` checks a booted process's arguments against
(`ExportBoot.entered_valid`), is `funSignatures` of the lifter output in full form, the program a
booted call is valid for (`OpenObligations.entries`, `ExportedCall.ValidFor`). Satisfiable for
every `extra` at once as `LinkAgrees` is: `st.core` does not depend on `extra`; and for every `mode`
at once, since `programExt st.core` depends only on the lifter output (`CompileSpec.lifted`,
`Top/Pipeline.lean:95`), which `mode` does not enter. The proof does not use it yet; `OPT-ENTRY`
(E1) will. -/
def FunsAgree (link : Frontend.Linkage) (funs : FunSignatures) (raw : List (Slice Std.U8))
    (target : Target) (witness : witness.ProgramWitness) : Prop :=
  ∀ mode extra st, CompileSpec mode raw target witness extra st → ∀ input,
    Opt.Extracted.CoreToFullSsa.programExt (funIndex := none) st.core (linkExternal link) = some input → funSignatures input.funs = funs

/-- **The program lies in the modelled fragment**, as far as the certified build does not decide
it. Every module a certified-build run decodes satisfies `InFragmentRest`: the `Fragment.InFragment`
fields the compiler does not check yet. With the fields it does check
(`CompileSpec.inFragment_of_rest`) this is `Fragment.InFragment`: its instructions lower under the
reference front end and its tables are unique. An explicit premise: outside the fragment the
source program does not exist and the statement would be vacuous; `SCOPE-FRAGMENT` counts what
remains to widen it to all of OTP 29 (the fields of `InFragmentRest`). -/
def InFragmentAll (link : Frontend.Linkage) (raw : List (Slice Std.U8)) (target : Target)
    (witness : witness.ProgramWitness) : Prop :=
  ∀ extra st, CompileSpec certifiedMode raw target witness extra st → ∀ i m,
    st.beam.modules.val[i]? = some m →
    InFragmentRest link m (moduleLiterals link st.beam.modules.val i)

/-- One compilation: the extracted stages `st`, the image `img` encoded from them and the loaded
driver output `obj` that agrees with it. -/
theorem compilation_sound {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop)
    {raw : List (Slice Std.U8)} {target : Target} {witness : witness.ProgramWitness}
    {extra : Slice ssa.FuncId} {st : Stages} {img obj : Image}
    (compiled : CompileSpec certifiedMode raw target witness extra st) (agrees : DriverAgrees obj img)
    (coherent : model.Coherent)
    (inFragment : ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i))
    (interned : model.InternedAtomsAgree)
    (linkTable : model.link.names = st.core.atom_table.val)
    (obligations : OpenObligations isa reds model block certifiedMode st witness img obj) :
    ∃ source, SourceProgramOf model.link st.beam source ∧ EndToEndRefines isa reds model obj source := by
  obtain ⟨plan, prepared, _, _⟩ := LiftProgram.lift_program_tables compiled.lifted
  obtain ⟨rawSource, names, projected⟩ := obligations.sourceProjects plan prepared inFragment
  have sourceOf : SourceProgramOf model.link st.beam (LiftSourceNames.canonicalModules names rawSource) :=
    ⟨plan, rawSource, names, prepared, projected, rfl⟩
  refine ⟨_, sourceOf, fun call process native booted => ⟨obligations.bootExported _ sourceOf call process
    native booted, fun start entry safe => ?_⟩⟩
  have sim := obligations.compose agrees coherent
  obtain ⟨point, lowEntry, chain⟩ := obligations.chain compiled.optimized interned linkTable booted
  have lift := obligations.liftHop plan rawSource names prepared projected call process native start
    booted entry
  obtain ⟨hop⟩ := SafeHop.trans lift chain safe
  exact resumable_refines_safe_obs hop safe
    (sim.simulates call process native booted point lowEntry)
    (sim.progress call process native booted point lowEntry)

/-- The architecture-independent statement: the driver turned the raw modules into `obj`. `isa`
and `reds` are the ISA semantics and the reduction-counter view of the final bytes `obj.text`;
`block` names the byte-level meaning of a straight-line op
on that ISA. -/
theorem compile_program_sound {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    {raw : List (Slice Std.U8)} {target : Target} {witness : witness.ProgramWitness} {obj : Image}
    (ran : prod.driver raw target witness = some obj) (coherent : model.Coherent)
    (linked : LinkAgrees model.link (prod.canonicalOrder raw) target witness)
    (fragment : InFragmentAll model.link (prod.canonicalOrder raw) target witness)
    (interned : model.InternedAtomsAgree)
    (obligations : EndToEndObligations isa reds model block prod raw target witness obj) :
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      EndToEndRefines isa reds model obj source := by
  obtain ⟨img, compiledImg, agrees⟩ := obligations.driver ran
  obtain ⟨st, eR, extra, e1, spec, hextra, hfinish⟩ :=
    Orch.compileProgram_spec prod certifiedMode (prod.canonicalOrder raw) target witness img compiledImg
  have open_ := obligations.compilation st img ⟨eR, extra, e1, spec, hextra, hfinish⟩ agrees
    (linked _ _ st spec)
  have inFragment := spec.inFragment_of_rest (linked _ _ st spec) open_.literalsTotal
    (fragment _ st spec)
  obtain ⟨source, sourceOf, refines⟩ := compilation_sound isa reds model block spec agrees coherent
    inFragment interned (linked _ _ st spec) open_
  exact ⟨source, ⟨st.beam, spec.program ▸ spec.decoded, sourceOf⟩, refines⟩

/-- The bytes at `pc` implement the straight-line effect of `op` on x86-64. -/
def x86Block (code : List Std.U8) (pc : Nat) (op : beamc_core.mach.MachOp) : Prop :=
  ∃ bs, X86BytesAt code pc bs ∧ BlockX86 bs (effOp op) (EffPre op)

/-- The words at `pc` implement the straight-line effect of `op` on AArch64. -/
def a64Block (code : List Std.U8) (pc : Nat) (op : beamc_core.mach.MachOp) : Prop :=
  ∃ ws, CodeAt code pc ws ∧ BlockA64 ws (effOp op) (EffPre op)

/-- **End-to-end correctness for Linux x86-64.** If the production driver turns the raw `.beam`
bytes into the loaded image `obj` for target `LinuxX86_64` and the open obligations hold, then
for the BEAM program the raw modules denote, every process the loader starts runs an exported
function, and every execution of `obj.text` on the x86-64 semantics over the object's relocations
(`x86LTSR`: branches to external symbols go to the runtime's `externPc`, other relocated
instructions are stuck; reduction checks by `x86RedsBackend`) under the runtime model refines the source from the same entry, whenever the
source has defined behavior there. -/
theorem compile_program_sound_x86_64 {World : Type} {obj : Image} {funs : FunSignatures}
    {bootRet : BitVec 64} {literals : ConstArea}
    (model : NativeModel (X86StOf obj.text obj.relocs) World) (prod : Production)
    {raw : List (Slice Std.U8)} {witness : witness.ProgramWitness}
    (ran : prod.driver raw .LinuxX86_64 witness = some obj) (coherent : model.Coherent)
    (linked : LinkAgrees model.link (prod.canonicalOrder raw) .LinuxX86_64 witness)
    (fragment : InFragmentAll model.link (prod.canonicalOrder raw) .LinuxX86_64 witness)
    (interned : model.InternedAtomsAgree)
    (agreesFuns : FunsAgree model.link funs (prod.canonicalOrder raw) .LinuxX86_64 witness)
    (booting : model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet funs bootRet
      (fun _ args process s => BootEntered.BootEnteredX86 F0.AbiWitness.abiReal literals args process s) obj.text.length)
    (_marks : model.MarksRuntime x86View (RelocAtX86 obj.relocs) .x86 F0.AbiWitness.abiReal literals
      obj.text.length bootRet.toNat)
    (obligations : EndToEndObligations (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block
      prod raw .LinuxX86_64 witness obj) :
    (∀ call process entry, BootArgs funs call.args process →
      obj.entries call.modAtom call.funAtom call.args.length = some entry →
      ∃ native, model.boot obj call process native) ∧
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      ∀ call process native, model.boot obj call process native →
        (∃ start, SourceBoot source call process start) ∧
        ∀ start, SourceBoot source call process start →
          SafeFrom (LiftGuard.sourceStep model.runtime source) start →
          NativeRefinesObs (NativeEdge (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj) model.abi
            native (LiftGuard.sourceStep model.runtime source) start :=
  ⟨fun _ process _ covered found => by
      obtain ⟨⟨b, booted⟩, _⟩ := booting
      rw [booted]
      exact b.boot_nonempty covered found,
    compile_program_sound (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block prod ran
      coherent linked fragment interned obligations⟩

/-- **End-to-end correctness for AArch64** (Linux and macOS): the same statement on the AArch64
semantics over the object's relocations (`a64LTSR`, reduction checks by `a64RedsBackend`). -/
theorem compile_program_sound_aarch64 {World : Type} {obj : Image} {funs : FunSignatures}
    {bootRet : BitVec 64} {literals : ConstArea}
    (model : NativeModel (a64LTSR obj.text obj.relocs).St World) (prod : Production)
    {raw : List (Slice Std.U8)} {target : {t : Target // t = .LinuxAArch64 ∨ t = .MacOSAArch64}}
    {witness : witness.ProgramWitness}
    (ran : prod.driver raw target.1 witness = some obj) (coherent : model.Coherent)
    (linked : LinkAgrees model.link (prod.canonicalOrder raw) target.1 witness)
    (fragment : InFragmentAll model.link (prod.canonicalOrder raw) target.1 witness)
    (interned : model.InternedAtomsAgree)
    (agreesFuns : FunsAgree model.link funs (prod.canonicalOrder raw) target.1 witness)
    (booting : model.BootsAtExports (a64RedsBackend obj.text).pc a64BootRet funs bootRet
      (fun _ args process s => BootEntered.BootEnteredA64 F0.AbiWitness.abiReal literals args process s) obj.text.length)
    (_marks : model.MarksRuntime a64View (RelocAtA64 obj.relocs) .a64 F0.AbiWitness.abiReal literals
      obj.text.length bootRet.toNat)
    (obligations : EndToEndObligations (a64LTSR obj.text obj.relocs) (a64RedsBackend obj.text) model a64Block
      prod raw target.1 witness obj) :
    (∀ call process entry, BootArgs funs call.args process →
      obj.entries call.modAtom call.funAtom call.args.length = some entry →
      ∃ native, model.boot obj call process native) ∧
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      ∀ call process native, model.boot obj call process native →
        (∃ start, SourceBoot source call process start) ∧
        ∀ start, SourceBoot source call process start →
          SafeFrom (LiftGuard.sourceStep model.runtime source) start →
          NativeRefinesObs (NativeEdge (a64LTSR obj.text obj.relocs) (a64RedsBackend obj.text) model obj) model.abi
            native (LiftGuard.sourceStep model.runtime source) start :=
  ⟨fun _ process _ covered found => by
      obtain ⟨⟨b, booted⟩, _⟩ := booting
      rw [booted]
      exact b.boot_nonempty covered found,
    compile_program_sound (a64LTSR obj.text obj.relocs) (a64RedsBackend obj.text) model a64Block prod ran
      coherent linked fragment interned obligations⟩

end BeamcProofs.Top
