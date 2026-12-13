import BeamcProofs.Top.F0.RunTrace
import BeamcProofs.Top.F0.RunData
import BeamcProofs.Top.F0.LinksWitness
import BeamcProofs.Top.F0.LiftWitness
import BeamcProofs.Top.F0.LinkAny
import BeamcProofs.Top.F0.LiteralsWitness
import BeamcProofs.Top.F0.SourceWitness
import BeamcProofs.Top.F0.LowHopWitness
import BeamcProofs.Top.F0.Compose
import BeamcProofs.Sim.F0.WitnessStF0
import BeamcProofs.Top.F0.BootEntry
import BeamcProofs.Sim.F0.HeapFacts
import BeamcProofs.Sim.F0.HopAt

/-!
# F0 end to end: the top theorem on one program, with what is still missing as parameters

`f0_end_to_end` is `RunTrace.sound` for the F0 sample (`RunData`: `rawF0`, `witnessF0`, `stF0`)
on x86-64. Its parameters are of three kinds:

* **the run**, `F0-RUN-TRACE` (`trace`). It is at ASSUMED level, checked outside the kernel by
  `proofs/scripts/f0-rundata.sh --check`;
* **the premises of the top theorems** (`coherent`, `inFragment`, `interned`, `linkTable`, `booting`) and one F0 instance premise, `linkBuiltins`;
* **the open fields** between the markers `OPEN-FIELDS-BEGIN` / `OPEN-FIELDS-END`. Each is one field
  of `OpenObligations` or `BackendParts` that nothing constructs yet, stated on `stF0`.
  - `top_obligations.py` counts them, and **their number is the headline** (0 = the F0 instance
    is complete).
  - A PR that closes a field on F0 deletes its parameter and passes the witness theorem in the
    proof below instead.

The `[W]` fields (the lifted and lowered programs, the GC and encoding witnesses) are parameters
too, inside the marked block: they are what the open fields speak about, and an F0 witness
supplies them along with the field that uses them. They are not counted: when the headline is 0,
each `[W]` is either given by the theorem that closed its field or stays universally quantified,
which costs nothing.

The run (`trace`) and the premises of the top theorems (`coherent`, `inFragment`, `interned`,
`linkTable`, the top theorems' `LinkAgrees` on this run: the runtime's names are the compiler's atom
table, and `booting`, not yet used by the proof but there for the fields about booted calls) are
not counted. The link fields hold for any link (`LinkAny`: `programExt` / `program` do not depend
on the imports), so they are stated on `model.link` itself. `linkBuiltins` (the runtime registers
`erlang:get_module_info/1` and `/2`, atoms 25 / 34, which F0's `tail_mfa` rows need as
`.builtin` exports of the lowered program) is an F0 instance premise beyond the top theorems', so
`top_obligations.py` counts it as one open item of the headline (`E2E_OPEN_PREMISES`); it is weaker
than the `linkF0 : model.link = f0Link` it replaces: `linkF0_premises` derives `linkTable` and
`linkBuiltins` from it (`f0Link_linkBuiltins`). The run is the named premise `F0-RUN-TRACE`, and
the premises are counted and witnessed apart (`PREMISES`, `PREMISE_EVIDENCE`). `booting` checks the
arguments against `funSignatures` of `LinksWitness.f0Input`, the program `entries` is stated on
(the top theorems' `FunsAgree` holds there by this choice), and names the boot trampoline's return
address `bootRet` (`R-RT-BOOT-RET`). It is not yet tied to the `entryRet` the F0 hop's program takes
(`er`, `F0-ENTRYRET`, #1194): P2 connects the two, `bootRet` passed as `er`, in the wiring PR after
#1195.

A field closed on F0 leaves the block: its parameter is deleted, the proof passes the witness
theorem instead, and a line `-- CLOSED: <field> <theorem>` in the block records it.
`top_obligations.py` checks that the open parameters and the `CLOSED` lines together are exactly the
`[O]` / `[G]` fields of `OpenObligations` and `BackendParts`, that each closing theorem appears in
the proof, and that the binder list holds nothing else.

The optimizer field is not a parameter: the certified build does not run the optimizer
(`certified_certifiedMode`).
-/

namespace BeamcProofs.Top.F0

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.EndToEnd
open BeamcProofs.Opt.FullPassSound (ExportedCall ProgramReachable)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Top
open RunData

/-- **The top theorem on the F0 sample** (x86-64, certified build), under `F0-RUN-TRACE`, with
the open fields as parameters. -/
theorem f0_end_to_end {World : Type} {img obj : Image} {bootRet : BitVec 64}
    {literals : Mem}
    (model : NativeModel (x86LTSR obj.text obj.relocs).St World) {prod : Production}
    -- the run (F0-RUN-TRACE)
    (trace : RunTrace prod rawF0 .LinuxX86_64 witnessF0 stF0 planF0 CompiledData.tablesF0 img obj)
    -- the premises of the top theorems
    (coherent : model.Coherent)
    (inFragment : ∀ i m, stF0.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link stF0.beam.modules.val i))
    (interned : model.InternedAtomsAgree)
    (linkTable : model.link.names = stF0.core.atom_table.val)
    (linkBuiltins : model.link.builtin 25 34 1 = true ∧ model.link.builtin 25 34 2 = true)
    (_booting : model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet
      (funSignatures LinksWitness.f0Input.funs) bootRet
      (fun _ args process s => BootEntered.BootEnteredX86 F0.AbiWitness.abiReal literals args process s) obj.text.length)
    -- OPEN-FIELDS-BEGIN
    -- CLOSED: inputLinks LinkAny.f0_inputLinks_at
    -- CLOSED: lowLinks LinkAny.f0_lowLinks_at
    -- CLOSED: liftLinks LinkAny.f0_liftLinks_at
    -- CLOSED: liftProject LinkAny.f0_liftProject_at
    -- CLOSED: literalsTotal LiteralsWitness.f0_literalsTotal
    -- CLOSED: sourceProjects SourceWitness.f0_sourceProjects
    (bootExported : ∀ source, SourceProgramOf model.link stF0.beam source →
      ∀ call process native, model.boot obj call process native →
        ∃ start, SourceBoot source call process start)
    (exportsEntered : ∀ source, SourceProgramOf model.link stF0.beam source →
      ∀ call (process : Process World) (start : State World), SourceBoot source call process start →
        ∃ entry, obj.entries call.modAtom call.funAtom call.args.length = some entry)
    (linkedStart : ExportedCall → Process World → State World)
    (liftHop : ∀ plan raw names, BeamcCore.Lift.ssa.program.lift_prepare stF0.beam = ok (.Ok plan) →
      LiftSourceNames.projectModules model.link plan (moduleLiterals model.link stF0.beam.modules.val) =
        some (raw, names) →
      ∀ call process native start, model.boot obj call process native →
        SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
        SafeHop (FullSsa.step model.runtime (LiftVertical.project (LinkAny.f0LiftedAt model.link)))
          (LiftGuard.sourceStep model.runtime (LiftSourceNames.canonicalModules names raw))
          (linkedStart call process) start)
    (entries : ∀ call process native, model.boot obj call process native →
      ∃ s, call.ValidFor (LinkAny.f0InputAt model.link) ∧ call.entry (LinkAny.f0InputAt model.link) = some s ∧
        linkedStart call process = State.initial s process call.args)
    -- CLOSED: lowHop LowHopWitness.f0_lowHop
    (fns : ssa.SsaFunction → Option SsaToMach.FunctionMaps)
    (spAt : FullMachine.State World → Nat → Option (ssa.SsaFunction × Nat))
    (place : FullMachine.State World → Nat → Nat → Option Spec.Mach.Loc)
    (frameRA : FullMachine.State World → Nat → Option Nat)
    (frames : FullMachine.State World → List beamc_core.abi.StackMapEntry)
    (retAddr : ssa.SsaFunction → Nat → Option Nat)
    (retained : ssa.SsaFunction → Nat → Bool)
    (fnsPipeline : ∀ f fm, fns f = some fm → ∃ i : Nat, ∃ g : mach.PhysMachFunction,
      stF0.low.functions.val[i]? = some fm.low ∧ fm.low.ssa = f ∧ stF0.mach.functions.val[i]? = some g ∧
      fm.maps = g.safepoints ∧ fm.frame = g.frame_size)
    (selectionRoots : ∀ s, ProgramReachable model.runtime (LinkAny.f0LoweredAt model.link) s →
      SsaToMach.SelectionRootsSound (loweredProgram stF0.optimized stF0.low) s fns (spAt s) (place s))
    (encodedRows : ∀ f fm, fns f = some fm →
      SsaToMach.P_B2 img.stackMap (retAddr f) (retained f) fm.maps.val fm.frame.val)
    (frameReturns : ∀ s, ProgramReachable model.runtime (LinkAny.f0LoweredAt model.link) s → ∀ d f i, spAt s d = some (f, i) →
      retained f i = true ∧ ∃ pc, frameRA s d = some pc ∧ retAddr f i = some pc)
    (collectorReads : ∀ s, ProgramReachable model.runtime (LinkAny.f0LoweredAt model.link) s → ∀ d pc, frameRA s d = some pc →
      (frames s)[d]? = img.stackMap pc)
    (opAddr : Nat → Nat → Nat)
    (encodedOps : ∀ i f k op, stF0.mach.functions.val[i]? = some f → f.ops.val[k]? = some op →
      EffectOp op → x86Block img.text (opAddr i k) op)
    (encodedEnvOps : ∀ i f k op, stF0.mach.functions.val[i]? = some f → f.ops.val[k]? = some op →
      EnvEffectOp op → x86EnvBlock stF0.mach img.text img.relocs (opAddr i k) op)
    (redsSites : ∀ call process native, model.boot obj call process native →
      ∀ trace reached, EventPath (NativeEdge (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model obj) native trace reached →
        ∀ c, obj.redsSites ((x86RedsBackend obj.text).pc reached.cpu) = some c → ∃ taken t, (x86RedsBackend obj.text).check reached.cpu c taken t)
    -- SPLIT: compose f0_backend_simulates f0_backend_progress
    -- BACKEND-COMPOSE on F0 (`Top/F0/Compose.lean`): the `MachEv` program and certificate of the
    -- run (witness), the second hop's premises (V2, `Sim/F0/Hop.lean`) and the first hop
    -- (native → `MachEv`: `FirstHop`, F0-BOOT's native side `BootNative`, local progress
    -- `FirstHopLocal`; F0-BOOT's lowered side is proved, `BootEntry.bootStart_of_native_at`).
    -- `compose`'s antecedents are not passed on, on purpose: here they are in the scope of every
    -- one of these parameters, given by the same caller (`DriverAgrees obj img` is `trace.agrees`,
    -- `model.Coherent` is `coherent`, `GcCovered` is proved: `BackendParts.gcCovered`).
    -- CLOSED: compose.abi Sim.F0.WitnessStF0.abiS
    -- CLOSED: compose.prog Sim.F0.WitnessStF0.progS
    -- CLOSED: compose.cert Sim.F0.WitnessStF0.certS
    -- CLOSED: compose.thunkOf Sim.F0.WitnessStF0.thunkOfS
    -- CLOSED: compose.unpack Sim.F0.WitnessStF0.unpackS
    -- CLOSED: compose.exportOf Sim.F0.WitnessStF0.exportOfS
    -- CLOSED: compose.progFuncs Sim.F0.WitnessStF0.progS
    -- the return word beamrt pushes at boot (META-RT, R-RT-BOOT-RET), `progS entryRet`'s `entryRet`:
    -- open until the model carries it (V5, `model.bootRet`)
    (entryRet : BitVec 64)
    -- the second hop's premises on the run (`Sim.F0.HopAt.hopOkS_at model.link linkBuiltins`): B3's three are theorems
    -- CLOSED: compose.hv Sim.F0.f0_hv
    -- CLOSED: compose.functional Sim.F0.f0_functional
    -- CLOSED: compose.notNonValue Sim.F0.f0_notNonValue
    (erased : Sim.F0.ExitStacktraceErased Sim.F0.WitnessStF0.abiS)
    (traces : Sim.F0.TraceReprTotal Sim.F0.WitnessStF0.abiS)
    (firstHop : FirstHop (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model obj
      Sim.F0.WitnessStF0.abiS (Sim.F0.WitnessStF0.progS entryRet) Sim.F0.WitnessStF0.thunkOfS
      Sim.F0.WitnessStF0.unpackS Sim.F0.WitnessStF0.exportOfS)
    (bootNative : BootEntry.BootNative entryRet firstHop)
    (firstLocal : FirstHopLocal firstHop)
    -- OPEN-FIELDS-END
    :
    ∃ source, SourceProgramOf model.link stF0.beam source ∧
      EndToEndRefines (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model obj source :=
  RunTrace.sound (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model x86Block x86EnvBlock trace coherent
    inFragment interned linkTable
    (let parts : BackendParts (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model x86Block x86EnvBlock stF0 img obj
        (linkExternal model.link) :=
      { lowered := LinkAny.f0LoweredAt model.link
        lowLinks := LinkAny.f0_lowLinks_at model.link
        lowHop := LowHopWitness.f0_lowHop model trace
        fns := fns
        spAt := spAt
        place := place
        frameRA := frameRA
        frames := frames
        retAddr := retAddr
        retained := retained
        fnsPipeline := fnsPipeline
        selectionRoots := selectionRoots
        encodedRows := encodedRows
        frameReturns := frameReturns
        collectorReads := collectorReads
        opAddr := opAddr
        encodedOps := encodedOps
        encodedEnvOps := encodedEnvOps
        redsSites := redsSites }
    { literalsTotal := LiteralsWitness.f0_literalsTotal model.link
      sourceProjects := SourceWitness.f0_sourceProjects linkTable trace.prepared
      bootExported := bootExported
      exportsEntered := exportsEntered
      lifted := LinkAny.f0LiftedAt model.link
      liftLinks := LinkAny.f0_liftLinks_at model.link
      linkedStart := linkedStart
      liftHop := liftHop
      input := LinkAny.f0InputAt model.link
      inputLinks := LinkAny.f0_inputLinks_at model.link
      liftProject := LinkAny.f0_liftProject_at model.link
      entries := entries
      optimizer := fun h => (by simp [certified_certifiedMode] at h)
      backend := parts
      compose := fun _ _ _ =>
        { simulates := fun call process native boot point entry safe => by
            obtain ⟨sim, related⟩ := f0_backend_simulates (cert := Sim.F0.WitnessStF0.certS)
              (Sim.F0.HopAt.hopOkS_at model.link linkBuiltins Sim.F0.f0_hv Sim.F0.f0_functional Sim.F0.f0_notNonValue)
              erased firstHop (BootEntry.bootStart_of_native_at model.link bootNative) call process native boot
              point entry safe
            exact ⟨sim.strip, NativeSimulation.strip_related sim related⟩
          progress := f0_backend_progress (cert := Sim.F0.WitnessStF0.certS)
            (Sim.F0.HopAt.hopOkS_at model.link linkBuiltins Sim.F0.f0_hv Sim.F0.f0_functional Sim.F0.f0_notNonValue) erased traces rfl firstHop
            (BootEntry.bootStart_of_native_at model.link bootNative) firstLocal } })

/-- The run's link registers the two builtins F0 calls (R10 witness of `linkBuiltins`). -/
theorem f0Link_linkBuiltins : Sim.F0.HopAt.LinkBuiltins f0Link := by
  unfold Sim.F0.HopAt.LinkBuiltins
  decide

/-- `linkTable` and `linkBuiltins` are strictly weaker than the `linkF0 : model.link = f0Link` they
replaced: both hold of the run's link. -/
theorem linkF0_premises {L : Frontend.Linkage} (linkF0 : L = f0Link) :
    L.names = stF0.core.atom_table.val ∧ (L.builtin 25 34 1 = true ∧ L.builtin 25 34 2 = true) := by
  subst linkF0
  exact ⟨rfl, f0Link_linkBuiltins⟩

end BeamcProofs.Top.F0
