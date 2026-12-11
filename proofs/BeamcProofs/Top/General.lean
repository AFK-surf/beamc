/-
# Workflow A: the general top theorem (skeleton, draft branch, not for `main`)

`certified_obligations`: for **every** input `raw`, if the production driver returns an object in
the certified build, the obligations `EndToEndObligations` hold. No per-program premise: besides
the driver's `Ok` (and, inside `compilation`, the extracted stages' `Ok`s that `CompileSpec`
records), only `FixedModel`, clauses about the driver, loader and runtime models that do not depend
on the program.

Every field of `EndToEndObligations` / `OpenObligations` / `BackendParts` is one lemma below, stated
for any program, its premise the stage that provides it (the checker accepting, or the extracted
stage returning `Ok`). They are `sorry` here and only here: each is the interface a workflow owes
(owner in its docstring; the table is `workflow-a.md`). The master theorems are `sorry`-free
compositions of them. When a lemma is proved it moves to its workflow's file on `main`; the master
theorem moves with the last one.

Two fields cannot be stated for a general program in today's shape and need their definition
changed first (marked **SHAPE**): `encodedOps` (per op, the encoder emits fused steps:
`ENCODE-FUSED-SHAPE`) and `redsSites` (`obj.redsSites` is not produced by the compiler:
`REDS-SITES-SOURCE`). Their lemmas are stated in today's shape so the skeleton composes; they are
false or unprovable as stated until the definition changes.
-/
import BeamcProofs.Top.Obligations

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.EndToEnd
open BeamcProofs.Opt.FullPassSound (ExportedCall ProgramReachable)
open BeamcProofs.Top
open BeamcProofs.Opt.Extracted

variable {World : Type}

/-- **The fixed premises**: clauses about the models that hold for every program, the only premises
of `certified_obligations` besides the driver's `Ok`.
* `driverChecked` (`META-DRIVER`, A; E for `verify_object_tables`): when the driver returns an
  object, it is what the certified orchestration returns, as loaded (the driver runs
  `verify_object_tables` and fails closed). Today `EndToEndObligations.driver` asks this per
  input; as a clause about the driver model it is one statement for all inputs. -/
structure FixedModel (prod : Production) (target : Target) : Prop where
  driverChecked : ∀ raw witness obj, prod.driver raw target witness = some obj →
    ∃ img, prod.compileProgram certifiedMode (prod.canonicalOrder raw) target witness = some img ∧
      DriverAgrees obj img

/-- `FixedModel` is satisfiable for every production ends and module order (R18): the driver
that returns exactly what the certified orchestration returns. No program parameter. -/
noncomputable def checkedDriver (prod : Production) : Production :=
  { prod with driver := fun raw target witness =>
      prod.compileProgram certifiedMode (prod.canonicalOrder raw) target witness }

theorem DriverAgrees.refl (img : Image) : DriverAgrees img img :=
  ⟨⟨[], by simp⟩, rfl, rfl, rfl, [], by simp, by simp⟩

theorem fixedModel_checkedDriver (prod : Production) (target : Target) :
    FixedModel (checkedDriver prod) target :=
  ⟨fun _ _ obj ran => ⟨obj, ran, DriverAgrees.refl obj⟩⟩

/-- The certified build's run below the driver: the extracted stages' `Ok`s (`CompileSpec`) and
the encoder's ends, as `EndToEndObligations.compilation` receives them. -/
def CertifiedRun (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : witness.ProgramWitness) (st : Stages) (img : Image) : Prop :=
  ∃ (eR : prod.Ends) (extra : alloc.vec.Vec ssa.FuncId) (e1 : prod.Ends),
    CompileSpec certifiedMode (prod.canonicalOrder raw) target witness
      (alloc.vec.Vec.deref extra) st ∧
    prod.ends.extra_external eR st.low = ok extra ∧
    prod.ends.finish eR st.mach target = ok (.Ok img, e1)

/-! ## Closed statements (`Stmt.*`), what `General.stages.tsv` checks the lemmas against -/

/-- `LIFT-HOP` in Front C's G0 shape (`Top/LiftHopGeneric.lean`, `liftHop_all`): for every
certified run and every linked lifter output, from the lifter's initial state of a valid exported
call to the canonical source start, under `SourceBoot` only (no native model). -/
def Stmt.liftHop : Prop :=
  ∀ (W : Type) (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    CertifiedRun prod raw target witness st img →
    ∀ (runtime : Runtime W) (link : Frontend.Linkage) (lifted : LiftSsaExt.Program),
      LiftSsaExt.program st.core (linkExternal link) = some lifted →
      ∀ plan rawMods names, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
        LiftSourceNames.projectModules link plan (moduleLiterals link st.beam.modules.val) =
          some (rawMods, names) →
        ∀ (call : ExportedCall) (process : Process W) s start,
          call.entry (LiftVertical.project lifted) = some s →
          SourceBoot (LiftSourceNames.canonicalModules names rawMods) call process start →
          SafeHop (FullSsa.step runtime (LiftVertical.project lifted))
            (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names rawMods))
            (State.initial s process call.args) start

/-- Closed statement of `literalsTotal_general`. -/
def Stmt.literalsTotal : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img),
    model.link.names = st.core.atom_table.val →
    ∀ m ∈ st.beam.modules.val, ∀ values,
      Frontend.literalValues model.link m.literals.val = ok values → ∀ v ∈ values, v.isSome

/-- Closed statement of `sourceProjects_general`. -/
def Stmt.sourceProjects : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img),
    model.link.names = st.core.atom_table.val →
    ∀ plan, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
      (∀ i m, st.beam.modules.val[i]? = some m →
        Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i)) →
      ∃ raw names, LiftSourceNames.projectModules model.link plan
        (moduleLiterals model.link st.beam.modules.val) = some (raw, names)

/-- `FRAGMENT-DECIDE` (D, E1): the certified compilation accepts only modules inside the modelled
fragment (`compile_inFragment`, statement by A, `workflow-a.md`). Once proved, the top premise
`fragment` (`InFragmentAll`) is dropped. -/
def Stmt.inFragment : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img),
    model.link.names = st.core.atom_table.val →
    ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i)

/-- `IMAGE-ATOMS` (E, V1b; `META-EXTRACT-ENCODE`): the encoder writes the compiler's atom table
into the image (`encode_program` copies `atom_table` into `beamc_atom_table`). With the loader
clause `model.link.names = obj.atoms` and `DriverAgrees`, it gives `linkTable` for every certified
run, so `LinkAgrees` is no longer a per-program premise (`Top/Headline.lean`). -/
def Stmt.imageAtoms : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    CertifiedRun prod raw target witness st img → img.atoms = st.core.atom_table.val

/-- Closed statement of `bootExported_general`. -/
def Stmt.bootExported : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img)
    (agrees : DriverAgrees obj img),
    ∀ source, SourceProgramOf model.link st.beam source →
      ∀ call process native, model.boot obj call process native →
        ∃ start, SourceBoot source call process start

/-- Closed statement of `exportsEntered_general`. -/
def Stmt.exportsEntered : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img)
    (agrees : DriverAgrees obj img),
    ∀ source, SourceProgramOf model.link st.beam source →
      ∀ call (process : Process World) (start : State World), SourceBoot source call process start →
        ∃ entry, obj.entries call.modAtom call.funAtom call.args.length = some entry

/-- Closed statement of `liftLinks_general`. -/
def Stmt.liftLinks : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img),
    ∃ lifted, LiftSsaExt.program st.core (linkExternal model.link) = some lifted

/-- Closed statement of `inputLinks_general`. -/
def Stmt.inputLinks : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img),
    ∃ input, CoreToFullSsa.programExt st.core (linkExternal model.link) = some input

/-- Closed statement of `liftProject_general`. -/
def Stmt.liftProject : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img)
    {lifted : LiftSsaExt.Program} {input : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal model.link) = some lifted)
    (full : CoreToFullSsa.programExt st.core (linkExternal model.link) = some input),
    LiftVertical.project lifted = input

/-- Closed statement of `entries_general`. -/
def Stmt.entries : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img)
    (agrees : DriverAgrees obj img) {input : FullSsa.Program}
    (full : CoreToFullSsa.programExt st.core (linkExternal model.link) = some input),
    ∃ linkedStart : ExportedCall → Process World → State World,
      ∀ call process native, model.boot obj call process native →
        ∃ s, call.ValidFor input ∧ call.entry input = some s ∧
          linkedStart call process = State.initial s process call.args

/-- Closed statement of `optimizer_general`. -/
def Stmt.optimizer : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    certified certifiedMode = false →
      OptimizerParts model.runtime st.core st.optimized witness (linkExternal model.link)

/-- Closed statement of `certOpt_general`. -/
def Stmt.certOpt : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ {runtime : Runtime World} {external : Exports} {plan : BeamcCore.Opt.witness.ProgramWitness}
    {p q : ssa.SsaProgram} (step : OptimizeStep certifiedMode plan p q) {A : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt p external = some A),
    StageResumable runtime external p q

/-- Closed statement of `lowLinks_general`. -/
def Stmt.lowLinks : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img) {input : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) = some input),
    ∃ lowered, CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) = some lowered

/-- Closed statement of `lowHop_general`. -/
def Stmt.lowHop : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img) {input : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) = some input),
    StageResumable model.runtime (linkExternal model.link) st.optimized
      (loweredProgram st.optimized st.low)

/-- Closed statement of `backendParts_general`. -/
def Stmt.backendParts : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img)
    (agrees : DriverAgrees obj img) {lowered : FullSsa.Program}
    (lowLinks : CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) = some lowered),
    ∃ parts : BackendParts isa reds model block st img obj (linkExternal model.link),
      parts.lowered = lowered

/-- Closed statement of `compose_general`. -/
def Stmt.compose : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (run : CertifiedRun prod raw target witness st img)
    (parts : BackendParts isa reds model block st img obj (linkExternal model.link)),
    parts.GcCovered → DriverAgrees obj img → model.Coherent →
      BackendSim isa reds model obj parts.lowered

section Fields

variable {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St} {model : NativeModel isa.St World}
  {block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop} {prod : Production}
  {raw : List (Slice Std.U8)} {target : Target} {witness : witness.ProgramWitness}
  {st : Stages} {img obj : Image}

/-! ### Front end and lifter (workflow D, C3; E1 / Front C) -/

/-- `DECODE-LIT-TOTAL` (D, E1). False for a general program today: needs the decoder to reject a
missing atom, a native record with flags > 1 and a map with unequal key / value counts
(`CompileError`), then this follows from `CompileSpec.decoded`. -/
theorem literalsTotal_general (run : CertifiedRun prod raw target witness st img)
    (names : model.link.names = st.core.atom_table.val) :
    ∀ m ∈ st.beam.modules.val, ∀ values,
      Frontend.literalValues model.link m.literals.val = ok values → ∀ v ∈ values, v.isSome :=
  sorry

/-- `FRAGMENT-DECIDE` (D, E1): statement 12-11 23:00 (`Top/FragmentDecide.lean`
`CompileSpec.inFragment_decided` covers F1/F2/F6/S1 today), proof 12-12 16:00. -/
theorem inFragment_general (run : CertifiedRun prod raw target witness st img)
    (names : model.link.names = st.core.atom_table.val) :
    ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i) :=
  sorry

/-- `IMAGE-ATOMS` (E, V1b): the image's atom table is the compiler's. -/
theorem imageAtoms_general (run : CertifiedRun prod raw target witness st img) :
    img.atoms = st.core.atom_table.val :=
  sorry

/-- `DECODE-PROJ` (D, E1): the reference front end is total on the fragment. -/
theorem sourceProjects_general (run : CertifiedRun prod raw target witness st img)
    (names : model.link.names = st.core.atom_table.val) :
    ∀ plan, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
      (∀ i m, st.beam.modules.val[i]? = some m →
        Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i)) →
      ∃ raw names, LiftSourceNames.projectModules model.link plan
        (moduleLiterals model.link st.beam.modules.val) = some (raw, names) :=
  sorry

/-- `BOOT-EXPORT` (A, loader model; D for the source side). -/
theorem bootExported_general (run : CertifiedRun prod raw target witness st img)
    (agrees : DriverAgrees obj img) :
    ∀ source, SourceProgramOf model.link st.beam source →
      ∀ call process native, model.boot obj call process native →
        ∃ start, SourceBoot source call process start :=
  sorry

/-- `BOOT-ENTRY` (E1 with E: the encoder's export table is complete). -/
theorem exportsEntered_general (run : CertifiedRun prod raw target witness st img)
    (agrees : DriverAgrees obj img) :
    ∀ source, SourceProgramOf model.link st.beam source →
      ∀ call (process : Process World) (start : State World), SourceBoot source call process start →
        ∃ entry, obj.entries call.modAtom call.funAtom call.args.length = some entry :=
  sorry

/-- `LIFT-LINK` (D, C3). -/
theorem liftLinks_general (run : CertifiedRun prod raw target witness st img) :
    ∃ lifted, LiftSsaExt.program st.core (linkExternal model.link) = some lifted :=
  sorry

/-- `OPT-IN-LINK` (D, Front C: `CoreToFullSsa` coverage D1). -/
theorem inputLinks_general (run : CertifiedRun prod raw target witness st img) :
    ∃ input, CoreToFullSsa.programExt st.core (linkExternal model.link) = some input :=
  sorry

/-- `LIFT-PROJECT` (D, Front C, L1; proved inside `CoreToFullSsa.program`'s domain:
`liftProject_of_program`). -/
theorem liftProject_general (run : CertifiedRun prod raw target witness st img)
    {lifted : LiftSsaExt.Program} {input : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal model.link) = some lifted)
    (full : CoreToFullSsa.programExt st.core (linkExternal model.link) = some input) :
    LiftVertical.project lifted = input :=
  sorry

/-- `OPT-ENTRY` (A loader model + D lifter entries), with the linked entry state of each booted
call ([W] `linkedStart`): a booted call is a valid exported call of the lifter output, linked at its
initial state. -/
theorem entries_general (run : CertifiedRun prod raw target witness st img)
    (agrees : DriverAgrees obj img) {input : FullSsa.Program}
    (full : CoreToFullSsa.programExt st.core (linkExternal model.link) = some input) :
    ∃ linkedStart : ExportedCall → Process World → State World,
      ∀ call process native, model.boot obj call process native →
        ∃ s, call.ValidFor input ∧ call.entry input = some s ∧
          linkedStart call process = State.initial s process call.args :=
  sorry

/-- `LIFT-HOP` (D, Front C, G0 `liftHop_all`). -/
theorem liftHop_all : Stmt.liftHop :=
  sorry

/-- The obligation field `liftHop` from `Stmt.liftHop`: `entries` fixes `linkedStart` at the
lifter's initial state, and `liftProject` identifies the lifted program with `input`. -/
theorem liftHop_general (run : CertifiedRun prod raw target witness st img)
    {lifted : LiftSsaExt.Program} {input : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal model.link) = some lifted)
    (proj : LiftVertical.project lifted = input)
    {linkedStart : ExportedCall → Process World → State World}
    (entries : ∀ call process native, model.boot obj call process native →
      ∃ s, call.ValidFor input ∧ call.entry input = some s ∧
        linkedStart call process = State.initial s process call.args) :
    ∀ plan raw names, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
      LiftSourceNames.projectModules model.link plan (moduleLiterals model.link st.beam.modules.val) =
        some (raw, names) →
      ∀ call process native start, model.boot obj call process native →
        SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
        SafeHop (FullSsa.step model.runtime (LiftVertical.project lifted))
          (LiftGuard.sourceStep model.runtime (LiftSourceNames.canonicalModules names raw))
          (linkedStart call process) start := by
  intro plan raw' names prep projected call process native start booted sboot
  obtain ⟨s, -, hs, hstart⟩ := entries call process native booted
  rw [hstart]
  exact liftHop_all World prod raw target witness st img run model.runtime model.link lifted linked
    plan raw' names prep projected call process s start (proj ▸ hs) sboot

/-! ### The optimizer (workflow C): nothing is owed in the certified build -/

/-- The optimizer field is vacuous in the certified build (proved, no `sorry`). -/
theorem optimizer_general :
    certified certifiedMode = false →
      OptimizerParts model.runtime st.core st.optimized witness (linkExternal model.link) := by
  intro h
  rw [certified_certifiedMode] at h
  cases h

/-- `CERT-OPT` (C, LV: `CertOpt.resumable`): the certified build's optimizer step refines
resumably. The statement is final: it reads the step through `OptimizeStep certifiedMode`, so when
W1 + W2 land (`OptimizeStep`'s certified branch becomes `check_program p = ok (.Ok ()) ∧
opt.optimize_certified p plan = ok (.Ok q)`) this lemma keeps its statement and its proof becomes
LV's `CertOpt.resumable`, and `OpenObligations.chain`'s certified branch calls it. Today the
certified step is the identity, so it is proved by `StageResumable.refl` (no `sorry`). -/
theorem certOpt_general {runtime : Runtime World} {external : Exports} {plan : BeamcCore.Opt.witness.ProgramWitness}
    {p q : ssa.SsaProgram} (step : OptimizeStep certifiedMode plan p q) {A : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt p external = some A) :
    StageResumable runtime external p q := by
  unfold OptimizeStep at step
  rw [if_pos certified_certifiedMode] at step
  rw [step.2]
  exact StageResumable.refl inLinks

/-! ### The backend (workflows B, D, E) -/

/-- `P-LOWSEM-LINK` (D, C2: `lowHop_generic`, #1223 v3, general: premises the run, the input in
`programExt`'s domain and `linkExternal_outside`). -/
theorem lowLinks_general (run : CertifiedRun prod raw target witness st img) {input : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) = some input) :
    ∃ lowered, CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) = some lowered :=
  sorry

/-- `P-LOWSEM` (D, C2: `lowHop_generic`, #1223 v3). -/
theorem lowHop_general (run : CertifiedRun prod raw target witness st img) {input : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) = some input) :
    StageResumable model.runtime (linkExternal model.link) st.optimized
      (loweredProgram st.optimized st.low) :=
  sorry

/-- The GC and encoding witnesses and their `[G]` fields, from `st.low`, `st.mach` and `img`
(A builds the witnesses; B: `selectionRoots`, `frameReturns`; E: `encodedRows`, `encodedOps`,
`redsSites`). One lemma per `[G]` field once the witnesses are defined; until then one
existential over the whole group, so the interface is fixed without fixing the witnesses' shape:
* `selectionRoots` (B, V2 `verify_selection`);
* `encodedRows` (E, V1b `verify_encoded` V1.9);
* `frameReturns` (B, V2 selection simulation);
* `collectorReads` (A: `frames` is defined as the rows the collector reads, so this holds by
  construction and R-GC-1 moves into `compose`);
* `encodedOps` (E; **SHAPE**: restate per encoder step, `ENCODE-FUSED-SHAPE`);
* `redsSites` (E; **SHAPE**: `obj.redsSites` must come from `img`, `REDS-SITES-SOURCE`). -/
theorem backendParts_general (run : CertifiedRun prod raw target witness st img)
    (agrees : DriverAgrees obj img) {lowered : FullSsa.Program}
    (lowLinks : CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) = some lowered) :
    ∃ parts : BackendParts isa reds model block st img obj (linkExternal model.link),
      parts.lowered = lowered :=
  sorry

/-- `BACKEND-COMPOSE` (B, V2 with P1, B3, P2, RC): the backend composes into a native simulation. -/
theorem compose_general (run : CertifiedRun prod raw target witness st img)
    (parts : BackendParts isa reds model block st img obj (linkExternal model.link)) :
    parts.GcCovered → DriverAgrees obj img → model.Coherent →
      BackendSim isa reds model obj parts.lowered :=
  sorry

end Fields

/-! ### Closed forms for `General.stages.tsv` -/

section
set_option linter.unusedVariables false
theorem literalsTotal_all : Stmt.literalsTotal := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply literalsTotal_general <;> assumption

theorem imageAtoms_all : Stmt.imageAtoms :=
  fun _ _ _ _ _ _ run => imageAtoms_general run

theorem inFragment_all : Stmt.inFragment := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply inFragment_general <;> assumption

theorem sourceProjects_all : Stmt.sourceProjects := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply sourceProjects_general <;> assumption

theorem bootExported_all : Stmt.bootExported := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply bootExported_general <;> assumption

theorem exportsEntered_all : Stmt.exportsEntered := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply exportsEntered_general <;> assumption

theorem liftLinks_all : Stmt.liftLinks := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply liftLinks_general <;> assumption

theorem inputLinks_all : Stmt.inputLinks := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply inputLinks_general <;> assumption

theorem liftProject_all : Stmt.liftProject := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply liftProject_general <;> assumption

theorem entries_all : Stmt.entries := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply entries_general <;> assumption

theorem optimizer_all : Stmt.optimizer := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply optimizer_general <;> assumption

theorem certOpt_all : Stmt.certOpt := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply certOpt_general <;> assumption

theorem lowLinks_all : Stmt.lowLinks := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply lowLinks_general <;> assumption

theorem lowHop_all : Stmt.lowHop := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply lowHop_general <;> assumption

theorem backendParts_all : Stmt.backendParts := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply backendParts_general <;> assumption

theorem compose_all : Stmt.compose := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply compose_general <;> assumption
end

/-! ## The master theorems (no `sorry` of their own) -/

section Master

variable {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St} {model : NativeModel isa.St World}
  {block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop} {prod : Production}
  {raw : List (Slice Std.U8)} {target : Target} {witness : witness.ProgramWitness}

/-- **The open obligations of any certified compilation**, from the field lemmas. -/
theorem openObligations_general {st : Stages} {img obj : Image}
    (run : CertifiedRun prod raw target witness st img) (agrees : DriverAgrees obj img)
    (names : model.link.names = st.core.atom_table.val) :
    Nonempty (OpenObligations isa reds model block certifiedMode st witness img obj) := by
  obtain ⟨lifted, liftLinks⟩ := liftLinks_general (model := model) run
  obtain ⟨input, inputLinks⟩ := inputLinks_general (model := model) run
  obtain ⟨lowered, lowLinks⟩ := lowLinks_general (model := model) run inputLinks
  obtain ⟨linkedStart, entries⟩ := entries_general run agrees inputLinks
  obtain ⟨parts, rfl⟩ := backendParts_general (isa := isa) (reds := reds) (block := block) run
    agrees lowLinks
  exact ⟨{
    literalsTotal := literalsTotal_general run names
    sourceProjects := sourceProjects_general run names
    bootExported := bootExported_general run agrees
    exportsEntered := exportsEntered_general run agrees
    lifted := lifted
    liftLinks := liftLinks
    linkedStart := linkedStart
    liftHop := liftHop_general run liftLinks (liftProject_general run liftLinks inputLinks) entries
    input := input
    inputLinks := inputLinks
    liftProject := liftProject_general run liftLinks inputLinks
    entries := entries
    optimizer := optimizer_general
    backend := parts
    compose := compose_general run parts }⟩

/-- **Workflow A's theorem**: for every input, a certified driver run meets the end-to-end
obligations, under the fixed premises only. With `compile_program_sound_x86_64`, every certified
build is end-to-end correct, with no per-program obligation left. -/
theorem certified_obligations {obj : Image} (fixed : FixedModel prod target)
    (ran : prod.driver raw target witness = some obj) :
    Nonempty (EndToEndObligations isa reds model block prod raw target witness obj) :=
  ⟨{ driver := fixed.driverChecked raw witness obj
     compilation := fun st img run agrees names =>
       Classical.choice (openObligations_general run agrees names) }⟩

end Master

/-- Closed statement of the headline (`certified_obligations`): for every input, a certified
driver run meets the end-to-end obligations under the fixed premises only. -/
def Stmt.certifiedObligations : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (obj : Image), FixedModel prod target → prod.driver raw target witness = some obj →
    Nonempty (EndToEndObligations isa reds model block prod raw target witness obj)

theorem certifiedObligations_all : Stmt.certifiedObligations :=
  fun _ _ _ _ _ _ _ _ _ _ fixed ran => certified_obligations fixed ran

end BeamcProofs.Top.General
