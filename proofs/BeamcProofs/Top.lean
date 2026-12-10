/-
# The end-to-end correctness statement of `compile_program`

`compile_program_sound_x86_64` and `compile_program_sound_aarch64` state what the whole proof
effort is for: if the compiler turns the raw `.beam` bytes into an image, then running the
final bytes of that image on the target ISA, with the trusted runtime model (BIF calls, sends,
receives and copying GC at safepoints, `NativeModel`), only does what the BEAM source program
may do, as long as the source program has defined behavior.

**Scope.** The conclusion covers one process **from its start up to its first blocking
`receive`**: the source semantics observes a run through `TracedStep.run`, which stops at
`.blocked` (`Spec/EventTrace.lean:141-150`; a receive with no message and no timeout blocks at
`Spec/FullMachine.lean:303`). What the process does after the scheduler resumes it — for a server
process, most of its life — is not covered yet (open items `RESUME-SCOPE`). Processes are
started at exported functions (`NativeModel.boot`); one spawned with a closure is not covered.
Everything outside the process (other processes, message arrival, links, ETS) is the trusted
oracle `Runtime` (TCB item `TCB-ORACLE`).

* **Compiler**: the hypothesis is that the production driver turned the raw module bytes into the
  loaded image `obj` (`Production.driver … = some obj`). The unextracted production functions
  are explicit parameters (`Production`); obligations `ORCH` and `DRIVER` say how they decompose:
  the driver's sections agree with `compile_program`'s image (`DriverAgrees`), and
  `compile_program` is `CompileSpec` — the extracted `decode_module`, `lift_program`,
  `optimize_program`, `lower_program` and `select_and_validate_with_external`, chained exactly
  as `crates/beamc-core/src/lib.rs:41` does — followed by `encode_program` / `attach`.
* **Source**: `SourceOfModules raw`, the decoded modules under the reference `FullBeam` semantics
  (`LiftGuard.sourceStep`), started at the exported function the native process was started at.
  Its local closures are numbered as the lifter numbers them (`LiftSourceNames.canonicalModules`,
  FunT index ↦ lifter `FuncId`); since `fn` values are observable, the refined program is the
  renumbered one (interface mismatch M3, Front C).
* **Condition**: `SourceSafe` — no source run gets stuck. See its docstring: the theorem gives no
  guarantee for a `.beam` file whose behavior the BEAM semantics leaves undefined.
* **Conclusion**: `NativeRefines`, quantified over **every** native execution of the final bytes
  (`EventPath` of the ISA + runtime event semantics): its language-level events are a prefix of a
  source run's; a native exit or return is a source exit or return with the same events; the
  native machine never gets stuck; and an infinite native run is matched by an infinite source
  run with the same language-level events, or by a source run that blocks after exactly those
  events (`diverges`, `DivergeMatch`). Terminating, diverging and blocking source runs are all
  compatible with these clauses together (`Top/Witness.lean` checks the blocking case); stuck ones
  are excluded by `SourceSafe`. Not claimed: what happens after the scheduler resumes a blocked
  process (see **Scope**).
  The conclusion does not mention the instruction groups of `TraceSelection`, so an instance
  with `group := False` cannot make it hold vacuously; completeness is an obligation
  (`BackendSim.complete`, `BackendSim.terminal`).
* **Open steps**: `EndToEndObligations` / `OpenObligations` (`Top/Obligations.lean`), one field
  per step that is not proved on `main`, with its owner. `proofs/scripts/top-obligations.sh` counts them.

Targets: `beamc_core::Target` has three constructors (Linux x86-64, Linux AArch64, macOS AArch64),
all covered; the OpenBSD and Wasm targets of `AGENTS.md` are outside `compile_program`'s `Target`.

`META` obligations (no Lean object to state them against, listed by `top-obligations.sh`):
removable by extraction — each `Production` function is the Rust function it stands for
(`compile_program`, `encode_program` + `attach`, `reflected_fun_ids_for_low`), `Image` is how a
`CompiledProgram` is loaded, `stripReflection` is `from_module`'s effect — and the trusted base
(TCB): the driver after linking and loading, and the `NativeModel`.

**Degenerate trusted models.** The theorem's content is relative to `NativeModel`, which is not
checked against `beamrt`. Three choices would make it say less than it seems to:
* `boot` is empty: the statement is vacuous;
* `boot` misses real start states (a `beamrt` spawn path it does not model): those processes are
  not covered;
* `abi` declares arbitrary states final (`EventFinal`): `progress` holds trivially there, and
  `terminal` then claims those ends are source ends.
`META-LOAD` therefore requires `boot` to cover every spawn of `beamrt` exactly, and `META-RT`
requires `abi` to mark exactly the runtime's exits and returns.
-/
import BeamcProofs.Top.Obligations

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.EndToEnd
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents ExportedCall)

private theorem erase_prefix {a b : Trace} (h : a <+: b) :
    eraseRuntimeEvents a <+: eraseRuntimeEvents b := by
  unfold eraseRuntimeEvents
  exact h.filter _

/-- The conclusion about one source program and the final bytes `obj`: every process the loader
starts at an exported function corresponds to a source entry, and from every safe source entry
every native execution refines the source. -/
def EndToEndRefines {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (obj : Image) (source : LiftGuard.SourceProgram) : Prop :=
  ∀ call process native, model.boot obj call process native →
    (∃ start, SourceBoot source call process start) ∧
    ∀ start, SourceBoot source call process start → SourceSafe model.runtime source start →
      NativeRefines (NativeEdge isa reds model obj) model.abi native
        (LiftGuard.sourceStep model.runtime source) start

/-- One compilation: the extracted stages `st`, the image `img` encoded from them and the loaded
driver output `obj` that agrees with it. -/
theorem compilation_sound {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop)
    {raw : List (Slice Std.U8)} {target : Target} {witness : witness.ProgramWitness}
    {extra : Slice ssa.FuncId} {st : Stages} {img obj : Image}
    (compiled : CompileSpec raw target witness extra st) (agrees : DriverAgrees obj img)
    (coherent : model.Coherent)
    (obligations : OpenObligations isa reds model block st witness img obj) :
    ∃ source, SourceProgramOf model.link st.beam source ∧ EndToEndRefines isa reds model obj source := by
  obtain ⟨plan, prepared, _, _⟩ := LiftProgram.lift_program_tables compiled.lifted
  obtain ⟨rawSource, names, projected⟩ := obligations.sourceProjects plan prepared
  have sourceOf : SourceProgramOf model.link st.beam (LiftSourceNames.canonicalModules names rawSource) :=
    ⟨plan, rawSource, names, prepared, projected, rfl⟩
  refine ⟨_, sourceOf, fun call process native booted => ⟨obligations.bootExported _ sourceOf call process
    native booted, fun start entry safe => ?_⟩⟩
  have sim := obligations.compose obligations.backend obligations.backend.gcCovered agrees coherent
  obtain ⟨point, lowEntry, lowered, loweredInfinite, loweredBlocks⟩ :=
    obligations.lowRefines compiled.optimized booted
  have verified := selected_lift_refines obligations.liftLinks obligations.liftRepresentable
    lowered sim.selection (sim.entry call process native booted point lowEntry)
  have canonical := verified.canonical obligations.liftRepresentable projected
    (obligations.liftAgrees plan rawSource names prepared projected call process native start booted entry)
    (obligations.liftCoverage plan rawSource names prepared projected call process native start booted
      entry safe)
  refine ⟨fun trace reached path => ?_, fun trace reached last final path ended => ?_,
    sim.progress call process native booted, fun states events run => ?_⟩
  · obtain ⟨selected, run, isPrefix⟩ := sim.complete call process native booted trace reached path
    obtain ⟨events, ⟨fuel, ran⟩, same⟩ := canonical.finite (eraseRuntimeEvents selected) ⟨selected, run, rfl⟩
    exact ⟨fuel, by rw [ran, same]; exact erase_prefix isPrefix⟩
  · exact canonical.terminal (sim.terminal call process native booted trace reached last final path ended)
  · have liftDiverge := obligations.liftDiverges plan rawSource names prepared projected call process
      native start booted entry safe
    have liftBlock := obligations.liftBlocks plan rawSource names prepared projected call process
      native start booted entry safe
    rcases sim.diverges call process native booted point lowEntry states events run with
      ⟨lowStates, lowEvents, lowRun, lowSame⟩ | ⟨blocked, lowBlocked, lowPrefix⟩
    · obtain ⟨midStates, midEvents, midRun, midSame⟩ := loweredInfinite lowStates lowEvents lowRun
      rcases liftDiverge midStates midEvents midRun with
        ⟨srcStates, srcEvents, srcRun, srcSame⟩ | ⟨srcBlocked, srcBlocks, srcPrefix⟩
      · exact .inl ⟨srcStates, srcEvents, srcRun,
          fun visible => (srcSame visible).trans ((midSame visible).trans (lowSame visible))⟩
      · exact .inr ⟨srcBlocked, srcBlocks,
          fun visible => (lowSame visible).symm.trans ((midSame visible).symm.trans (srcPrefix visible))⟩
    · obtain ⟨mid, midBlocks, midSame⟩ := loweredBlocks blocked lowBlocked
      obtain ⟨origin, originBlocks, originSame⟩ := liftBlock mid midBlocks
      exact .inr ⟨origin, originBlocks, fun visible => by
        rw [lowPrefix visible, originSame, midSame]⟩

/-- The architecture-independent statement: the driver turned the raw modules into `obj`. `isa`
and `reds` are the ISA semantics and the reduction-counter view of the final bytes `obj.text`;
`block` names the byte-level meaning of a straight-line op
on that ISA. -/
theorem compile_program_sound {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    {raw : List (Slice Std.U8)} {target : Target} {witness : witness.ProgramWitness} {obj : Image}
    (ran : prod.driver raw target witness = some obj) (coherent : model.Coherent)
    (obligations : EndToEndObligations isa reds model block prod raw target witness obj) :
    ∃ source, SourceOfModules model.link raw source ∧ EndToEndRefines isa reds model obj source := by
  obtain ⟨img, compiledImg, agrees⟩ := obligations.driver ran
  obtain ⟨st, spec, encoded⟩ := obligations.orchestration img compiledImg
  obtain ⟨source, sourceOf, refines⟩ := compilation_sound isa reds model block spec agrees coherent
    (obligations.compilation st img spec encoded agrees)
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
function, and every execution of `obj.text` on the x86-64 semantics (`x86LTS`, reduction checks
by `x86RedsBackend`) under the runtime model refines the source from the same entry, whenever the
source has defined behavior there. -/
theorem compile_program_sound_x86_64 {World : Type} {obj : Image}
    (model : NativeModel (x86LTS obj.text).St World) (prod : Production)
    {raw : List (Slice Std.U8)} {witness : witness.ProgramWitness}
    (ran : prod.driver raw .LinuxX86_64 witness = some obj) (coherent : model.Coherent)
    (obligations : EndToEndObligations (x86LTS obj.text) (x86RedsBackend obj.text) model x86Block
      prod raw .LinuxX86_64 witness obj) :
    ∃ source, SourceOfModules model.link raw source ∧
      ∀ call process native, model.boot obj call process native →
        (∃ start, SourceBoot source call process start) ∧
        ∀ start, SourceBoot source call process start → SourceSafe model.runtime source start →
          NativeRefines (NativeEdge (x86LTS obj.text) (x86RedsBackend obj.text) model obj) model.abi
            native (LiftGuard.sourceStep model.runtime source) start :=
  compile_program_sound (x86LTS obj.text) (x86RedsBackend obj.text) model x86Block prod ran
    coherent obligations

/-- **End-to-end correctness for AArch64** (Linux and macOS): the same statement on the AArch64
semantics (`a64LTS`, reduction checks by `a64RedsBackend`). -/
theorem compile_program_sound_aarch64 {World : Type} {obj : Image}
    (model : NativeModel (a64LTS obj.text).St World) (prod : Production)
    {raw : List (Slice Std.U8)} {target : {t : Target // t = .LinuxAArch64 ∨ t = .MacOSAArch64}}
    {witness : witness.ProgramWitness}
    (ran : prod.driver raw target.1 witness = some obj) (coherent : model.Coherent)
    (obligations : EndToEndObligations (a64LTS obj.text) (a64RedsBackend obj.text) model a64Block
      prod raw target.1 witness obj) :
    ∃ source, SourceOfModules model.link raw source ∧
      ∀ call process native, model.boot obj call process native →
        (∃ start, SourceBoot source call process start) ∧
        ∀ start, SourceBoot source call process start → SourceSafe model.runtime source start →
          NativeRefines (NativeEdge (a64LTS obj.text) (a64RedsBackend obj.text) model obj) model.abi
            native (LiftGuard.sourceStep model.runtime source) start :=
  compile_program_sound (a64LTS obj.text) (a64RedsBackend obj.text) model a64Block prod ran
    coherent obligations

end BeamcProofs.Top
