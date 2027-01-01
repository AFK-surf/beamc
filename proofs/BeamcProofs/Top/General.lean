/-
# Workflow A: the general top theorem

`certified_obligations` / `endToEndStrict_of_obligations`: for **every** input `raw`, if the production driver returns
an object in the certified build, the obligations `EndToEndObligations` hold and the loaded object
refines the source on x86-64 and AArch64. No per-program premise: besides the driver's `Ok` (and,
inside `compilation`, the extracted stages' `Ok`s that `CompileSpec` records), only `FixedModel` and
the runtime model's fixed clauses, which do not depend on the program, and `GeneralObligations`.

`GeneralObligations` is the open part, one field per stage interface a workflow owes (owner in the
field's docstring; the table is `workflow-a.md`, the rows `General.stages.tsv`). Each field is a
closed `Stmt.*`, stated for any program, its premise the stage that provides it (the checker
accepting, or the extracted stage returning `Ok`). Nothing here is `sorry`: the master theorems are
proved from the structure. When an owner proves a field, it lands as `<field>_all : Stmt.<field>`
(the reserved row name in the tsv); when every field has landed, `generalObligations` builds the
structure and `endToEndStrict_all : Stmt.endToEndStrict` (the first conjunct of the headline `Stmt.endToEnd`) is `endToEndStrict_of_obligations generalObligations`.
Until then those constants are missing and the rows count as unproved (`scripts/headline/proved.py`,
fail-closed). The fields are the general forms of the `OpenObligations` / `BackendParts` rows the
scoreboard already counts (`top-obligations.sh`), so this file adds no OPEN row.

`BackendParts` is the `lower_rt` piece only (lowered program, `lowLinks`, `lowHop`): the selection,
GC and encoding correctness of the certified build is carried by the hops `compose` composes
(`nativeMachEv_all`, `machSim_run`), lead's ruling 12-14 00:32.
-/
import BeamcProofs.Spec.FetchApart
import BeamcProofs.CertCheck.WorldAhead
import BeamcProofs.Top.LowHop
import BeamcProofs.Top.Narrow
import BeamcProofs.Top.NarrowLiteralsTotal
import BeamcProofs.Top
import BeamcProofs.Top.OrchAtoms
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
import BeamcProofs.Top.ProgOfImage
import BeamcProofs.Top.NativeOpFactsX86Cert
import BeamcProofs.Top.ImageFuns
import BeamcProofs.Top.EntriesRun
import BeamcProofs.Top.DecodeProjFlow
import BeamcProofs.Top.LiftHopGeneral
import BeamcProofs.Top.CertifiedX86Only
import BeamcProofs.Top.FunIndexTop
import BeamcProofs.Top.FunIndexTable
import BeamcProofs.Top.TailSitesF0
import BeamcProofs.Top.LiftMakeFunRows
import BeamcProofs.Sim.BeamToSsa.LiftF0ExtLink
import BeamcProofs.Top.LitRepr
import BeamcProofs.Top.EnvBlock
import BeamcProofs.Top.NarrowHandlerClose
import BeamcProofs.Top.NarrowReadyHstack

namespace BeamcProofs.Top.General

variable {dataAddr : String → Option (BitVec 64)}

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
  ⟨⟨[], by simp⟩, rfl, rfl, rfl, [], by simp, by simp, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem fixedModel_checkedDriver (prod : Production) (target : Target) :
    FixedModel (checkedDriver prod) target :=
  ⟨fun _ _ obj ran => ⟨obj, ran, DriverAgrees.refl obj⟩⟩

/-- **`LINK-DATA`** (`TCB-LINK`'s named clause, formerly row `TCB-LINK-DATA`; layout only): the linker
places each data symbol of the object (`beamc_lit_n` and the two literal-area symbols,
`Image.isDataSym`) at the load address of this object's input data section
plus the symbol's offset (`obj.dataSyms`, read from the written object). Only the `some` half: a
name `obj.dataSyms` does not list is unconstrained (Fable 12-18 14:07; lead 14:15). `obj.dataSyms` need not be the
compiled image's, since the driver's entry glue moves rodata symbols; `DriverAgrees`'s literal clause (`LitAgrees`) ties the two (`LIT-SYMS-POST-GLUE`, closed by #1966 (`objlits`) with #1980 (area symbols in `dataSyms`, (1) proved on the written object)). That the object at that place represents the literal's value is not trusted: the
extracted literal-area check (`encode/verify/lits.rs`) proves it (`LitSees.litSees_of_run`, over `LIT-AREA-LOADED`). -/
def _root_.BeamcProofs.Top.NativeModel.LinkData {St World : Type} (model : NativeModel St World)
    (obj : Image) : Prop :=
  ∀ S p, obj.dataSyms S = some p →
    model.link.dataAddr S = some (model.link.dataBase p.1 + BitVec.ofNat 64 p.2)

/-- `LinkData` from a link whose data addresses are exactly the object's placements. -/
theorem _root_.BeamcProofs.Top.NativeModel.LinkData.of_eq {St World : Type}
    {model : NativeModel St World} {obj : Image}
    (h : ∀ S, model.link.dataAddr S =
      (obj.dataSyms S).map fun p => model.link.dataBase p.1 + BitVec.ofNat 64 p.2) :
    model.LinkData obj :=
  fun S p hs => by simp [h S, hs]

/-- The final linked address of an object data symbol (on the headline, `model.link.dataAddr`,
placed by `LoadsImage.linkData` from the headline's `obj`, i.e. after the entry glue). -/
noncomputable def _root_.BeamcProofs.Top.LitValue.symAddr (link : Frontend.Linkage) (S : String) : Option Nat :=
  (link.dataAddr S).map (·.toNat)

/-- The loaded value of a decoded word: an immediate as is, a reference as the final address of
its area's symbol plus its offset (the offset carries the term's tag); `none` if that symbol is
not linked. -/
noncomputable def _root_.BeamcProofs.Top.LitValue.litWord (link : Frontend.Linkage) :
    BeamcCore.Verify.encode.verify.lits.Word → Option Nat
  | .Imm v => some v.val
  | .Ref pl => (LitValue.symAddr link (if pl.readonly then "beamc_pure_literals" else "beamc_literal_storage")).map
      (· + pl.offset.val)

/-- **`LIT-AREA-LOADED`** (META-LOAD's named clause; the trusted half of LIT-VALUE-FROM-VERIFY (1)):
memory `m` holds the literal areas as the extracted checker decodes them (`decode_areas`), at the
**final** linked addresses of `beamc_pure_literals` / `beamc_literal_storage` (V5 P1-3),
references resolved; each area 8-aligned and ending below `2^64` (V5 P1-4: where the loader maps
it). -/
def _root_.BeamcProofs.Top.LitValue.LitAreaLoaded (link : Frontend.Linkage)
    (out : BeamcCore.Verify.encode.CompiledProgram) (m : Mem) : Prop :=
  ∀ d, BeamcCore.Verify.encode.verify.lits.decode_areas out = .ok (.Ok d) →
    (d.areas.ro.val ≠ [] → ∃ a, LitValue.symAddr link "beamc_pure_literals" = some a ∧ a % 8 = 0 ∧
        a + 8 * d.areas.ro.val.length ≤ 2 ^ 64 ∧
        ∀ i (w : Std.U64), d.areas.ro.val[i]? = some w → m (a + 8 * i) = some (UInt64.ofNat w.val)) ∧
    (d.areas.storage.val ≠ [] → ∃ a, LitValue.symAddr link "beamc_literal_storage" = some a ∧ a % 8 = 0 ∧
        a + 8 * d.areas.storage.val.length ≤ 2 ^ 64 ∧
        ∀ i x, d.areas.storage.val[i]? = some x →
          ∃ v, LitValue.litWord link x = some v ∧ v < 2 ^ 64 ∧ m (a + 8 * i) = some (UInt64.ofNat v))

/-- **The runtime / loader conventions of the headline**, one named clause: what the native model of
beamrt loading `obj` is assumed to satisfy, the same for every program. Nothing here is about the
compiler; each field is trusted in the TCB row named on it (the classification of the top
theorems' binders is `scoreboard/THEOREM_BINDERS.jsonl`). -/
structure _root_.BeamcProofs.Top.NativeModel.LoadsImage {St World : Type} (model : NativeModel St World)
    (obj : Image) (pc : St → Nat) (ret : St → BitVec 64) (funs : FunSignatures) (bootRet : BitVec 64)
    (entered : Nat → List FullVal → Process World → St → Prop) (V : IsaView St)
    (reloc : Nat → String → Prop) (arch : BeamcProofs.Sim.MachEv.Arch) (literals : ConstArea)
    (thunkRet : Prop) : Prop where
  /-- The model's message / call events agree with the runtime oracle (`TCB-ORACLE`). -/
  coherent : model.Coherent
  /-- beamrt interns `erlang` / `load_nif` after the loader's table (`META-RT`). -/
  interned : model.InternedAtomsAgree
  /-- Processes start only at the image's export entries, in the G1 entry state, with the boot
  frame returning past the text (`META-LOAD`). -/
  booting : model.BootsAtExports pc ret funs bootRet entered obj.text.length
  /-- The model's ABI marks the runtime as beamrt does (`META-RT`). -/
  marks : model.MarksRuntime V reloc arch F0.AbiWitness.abiReal literals obj.text.length bootRet.toNat
  /-- beamrt registers the object's own `beamc_atom_table` first, in table order (`META-LOAD`). -/
  loads : model.link.names = obj.atoms
  /-- beamrt's builtin registry over the loaded names is exactly the compiler's BIF-first table:
  `m:f/a` is a builtin iff its names are BIF first (`resolves_to_bif` or a closed-world override)
  and not `erlang:apply/2,3` (`R-RT-BIFTABLE`, beamrt's `bif_first` resolver). It reads only the
  linkage: the same for every program. -/
  bifTable : Sim.BeamToSsa.LiftVisibleExports.BifFirstExactN model.link model.link.names
  /-- beamrt's runtime returns past every call into it as the image's stack maps say
  (`THUNK-RETURN`, `META-RT`, TCB row 11): on x86-64 `ThunkReturnAllX86`, for every program the
  object describes. On x86-64 `thunkRet` must be `ThunkReturnAllX86`; the AArch64 half's `True`
  holds only under TARGET-X86-ONLY and must be replaced when that refusal is lifted. -/
  thunkReturn : thunkRet
  /-- **SIGNAL-FETCH-COMMUTE, message half** (named premise; replaces `F0-ONE-PROCESS`): every
  admitted BIF (`F0Builtin` by the loaded names) answers the same whether or not any process's
  inbound queue was drained first (`Runtime.FetchLocal`, `FETCH-LOCAL`, R2b-a's column
  `beamc_core::mach_verify::linear::table::Admitted::fetch_local`). Messages and exits may arrive:
  the machine may fetch ahead of the source (`MachRel.ahead`), and a fetched exit ends the process
  inside the call (the per-row exit clause, ENV-END); `NO-EXIT-SIGNAL` is no longer a conjunct here
  (#1947: it is lifted on x86-64, the A64 half stays open). -/
  arrivals : model.runtime.ArrivalsOk (BeamcProofs.Sim.MachEv.linkF0Adm model.link.names)
  /-- The linker places each literal symbol of the object at its data section's load address plus
  the symbol's offset (`TCB-LINK`'s clause `LINK-DATA`, ISA-DATA-RELOC; layout only, no value; what memory holds
  there is `litLoaded`'s clause, and that it represents the literal's value is proved, `LitSees.litSees_of_run`). The x86-64 machine runs a literal's `lea` to
  `dataAddr S` (`x86LTSR`'s data step). -/
  linkData : model.LinkData obj
  /-- The loader maps the object's literal areas at the linked addresses of their symbols, as the
  extracted checker decodes them from the object's literal view (`Image.litProg`), references
  resolved (`LIT-AREA-LOADED`, META-LOAD's named clause; `litSees_of_run` reads it). -/
  litLoaded : ∀ v, obj.litProg = some v → LitValue.LitAreaLoaded model.link v literals
  /-- `literals.lambda` is the object's own lambda table (`Image.lambdaCode`). This only names the table:
  `literals.lambda` is read by `FullRepr.closure` and the `makeFun` row alone, so taking that value
  satisfies the field, and it says nothing of memory. That the code word of a descriptor in memory agrees
  with the table (beamrt interns a `FunEntry` with a code word only from the object's linked local fun
  rows, `program::local_fun`) is trusted where a `FullRepr` of a closure is given: by `RowSem.holds` (the
  `makeFun` row, and the rows of runtime calls that return a closure; `META-RT`) and by the boot state's
  arguments (`META-LOAD`). -/
  lambdas : literals.lambda = obj.lambdaCode

/-- `bifTable`'s one-way half over the link's own names (`OtpBifTableN`), the shape its consumers
take (`env.otpBifTableN`). -/
theorem _root_.BeamcProofs.Top.NativeModel.LoadsImage.otpBifTableN {St World : Type}
    {model : NativeModel St World} {obj : Image} {pc : St → Nat} {ret : St → BitVec 64}
    {funs : FunSignatures} {bootRet : BitVec 64}
    {entered : Nat → List FullVal → Process World → St → Prop} {V : IsaView St}
    {reloc : Nat → String → Prop} {arch : BeamcProofs.Sim.MachEv.Arch} {literals : ConstArea}
    {thunkRet : Prop}
    (env : model.LoadsImage obj pc ret funs bootRet entered V reloc arch literals thunkRet) :
    Sim.BeamToSsa.LiftVisibleExports.OtpBifTableN model.link model.link.names :=
  Sim.BeamToSsa.LiftVisibleExports.otpBifTableN_of_exact env.bifTable

/-- `THUNK-RETURN` on linux-x86_64 for every program the object describes (`ProgOfImage`). -/
def ThunkReturnAllX86 {World : Type} {obj : Image}
    (model : NativeModel (X86StOf obj.text obj.relocs) World) (bootRet : BitVec 64)
    (literals : ConstArea) : Prop :=
  ∀ (prog : Sim.MachEv.Prog) (tbl : Sim.MachEv.AbiTable World),
    ProgOfImage Sim.MachEv.Arch.x86 obj literals bootRet prog tbl →
    ThunkReturnX86 obj.text obj.relocs model.link.dataAddr model.abi model.runtime (x86RedsBackend obj.text)
      obj.redsSites F0.AbiWitness.abiReal prog tbl OpFactsX86Cert.x86CalleeSym x86Scratch
      (objRows Sim.MachEv.Arch.x86 obj)

/-- `LoadsImage` on linux-x86_64, as the headline's x86-64 half states it. -/
abbrev LoadsImageX86 {World : Type} {obj : Image} (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (funs : FunSignatures) (bootRet : BitVec 64) (literals : ConstArea) : Prop :=
  model.LoadsImage obj (x86RedsBackend obj.text).pc x86BootRet funs bootRet
    (fun _ args process s => BootEntered.BootEnteredX86 F0.AbiWitness.abiReal literals args process s)
    x86View (RelocAtX86 obj.relocs) .x86 literals (ThunkReturnAllX86 model bootRet literals)

/-- The certified build's run below the driver: the extracted stages' `Ok`s (`CompileSpec`) and
the extracted `finish_checked`'s `Ok` (`Production.Finished`), as `EndToEndObligations.compilation`
receives them. The ends (`encode`, `reflection`) stay arbitrary: every fact about their product is
owed from the checks `finish_checked` runs on it (`verify_encoded_layout`, `link_reflection`,
fail closed), and `img` is its output under the fixed reading `Image.ofProgram`. -/
def CertifiedRun (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : witness.ProgramWitness) (st : Stages) (img : Image)
    (mode : Std.U64 := certifiedMode) : Prop :=
  ∃ (eR : prod.Ends) (extra : alloc.vec.Vec ssa.FuncId) (e1 : prod.Ends),
    CompileSpec mode (prod.canonicalOrder raw) target witness
      (alloc.vec.Vec.deref extra) st ∧
    prod.ends.extra_external eR st.low = ok extra ∧
    prod.Finished mode eR st.beam st.mach target img e1

/-- **`IMAGE-DATA` (`Image.funs`) for every certified run**: the loaded object's local fun signature
table is the compiled image's (`DriverAgrees`), keyed by FunT index (`programFuns`); every closure it
names, the run's full-form translation names with the same signature (`ImageFuns.programFuns_included`:
the linked rows' `new_index` and `num_free` are the FunT's, `check_linked_indices`). -/
theorem CertifiedRun.funs_included {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img obj : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) (agrees : DriverAgrees obj img)
    {external : Exports} {input : FullSsa.Program}
    (full : CoreToFullSsa.programExt st.core external (some st.funIndex) = some input) :
    ImageFuns.FunsIncluded obj.funs (funSignatures input.funs) := by
  obtain ⟨_, _, _, spec, _, out, hfin, rfl, linked⟩ := run
  rw [CertMode.certified (mode := bm)] at hfin
  obtain ⟨-, -, -, -, _, -, -, -, -, -, hfuns, -⟩ := agrees
  rw [hfuns]
  exact ImageFuns.programFuns_included spec hfin linked full

/-! ## Closed statements (`Stmt.*`), what `General.stages.tsv` checks the lemmas against -/

/-- `LIFT-HOP` in Front C's G0 shape (`Top/LiftHopGeneric.lean`, `liftHop_generic`): for every
certified run and every linked lifter output, from the lifter's initial state of a valid exported
call to the canonical source start, under `SourceBoot` only (no native model). As in G0, the
linkage is the run's own: named by the run's atom table, the run's modules in the fragment under it
and the canonical source projected from the run's plan (`Stmt.realLift`'s premises; the proof
builds the run's `RealLift`, `realLiftOfRun`); the runtime's well-known atoms agree with its names
(`RuntimeAtomsAgree`, the headline's `InternedAtomsAgree`) and its builtins cover the BIF-first
table exactly (`BifFirstExactN`, `R-RT-BIFTABLE`, the headline's `LoadsImage.bifTable`): for an arbitrary
`link` or runtime the statement is false. -/
def Stmt.liftHop : Prop :=
  ∀ (W : Type) (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm], CertifiedRun prod raw target witness st img bm →
    ∀ (runtime : Runtime W) (link : Frontend.Linkage) (lifted : LiftSsaExt.Program),
      LiftSsaExt.program st.core (linkExternal link) (some st.funIndex) = some lifted →
      link.names = st.core.atom_table.val →
      (∀ i m, st.beam.modules.val[i]? = some m →
        Fragment.InFragment link m (moduleLiterals link st.beam.modules.val i)) →
      ∀ plan rawMods names, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
        LiftSourceNames.projectModules link plan (moduleLiterals link st.beam.modules.val) =
          some (rawMods, names) →
        RuntimeAtomsAgree link.names runtime →
        LiftVisibleExports.BifFirstExactN link link.names →
        ∀ (call : ExportedCall) (process : Process W) s start,
          call.entry (LiftVertical.project lifted) = some s →
          SourceBoot (LiftSourceNames.canonicalModules names rawMods) call process start →
          SafeHop (FullSsa.step runtime (LiftVertical.project lifted))
            (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names rawMods))
            (State.initial s process call.args) start

/-- `LIFT-REAL-NONEMPTY` (A / V5, 12-13 12:00): a certified run's lifter output, projected under a
linkage whose names are the compiler's atom table, is a `RealLift` (`RealOutput`): its fields are
the run's (`CompileSpec.decoded`, `lifts`, `inFragment`) and the lifter's closure tail-call
decision `tailSites = LiftHopGeneric.tailSitesOf` (a `call_fun` / `call_fun2` followed by `return`),
exact at frame placements with no handler and nothing caught (`TailSitesExact`, `tailSites_exact`). -/
def Stmt.realLift : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm], CertifiedRun prod raw target witness st img bm →
    ∀ (link : Frontend.Linkage), link.names = st.core.atom_table.val →
    (∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment link m (moduleLiterals link st.beam.modules.val i)) →
    ∀ plan rawMods names, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
      LiftSourceNames.projectModules link plan (moduleLiterals link st.beam.modules.val) =
        some (rawMods, names) →
      LiftHopGeneric.RealOutput st.core link rawMods names

/-- Closed statement of `literalsTotal_general`. -/
def Stmt.literalsTotal : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm] (run : CertifiedRun prod raw target witness st img bm),
    model.link.names = st.core.atom_table.val →
    ∀ m ∈ st.beam.modules.val, ∀ values,
      Frontend.literalValues model.link m.literals.val = ok values → ∀ v ∈ values, v.isSome

/-- Closed statement of `sourceProjects_general`. -/
def Stmt.sourceProjects : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm] (run : CertifiedRun prod raw target witness st img bm),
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
  ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm] (run : CertifiedRun prod raw target witness st img bm),
    model.link.names = st.core.atom_table.val →
    ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i)

/-- `IMAGE-ATOMS` (E, V1b; `META-EXTRACT-ENCODE`): the encoder writes the compiler's atom table
into the image (`encode_program` copies `atom_table` into `beamc_atom_table`). With the loader
clause `model.link.names = obj.atoms` and `DriverAgrees`, it gives `linkTable` for every certified
run, so `LinkAgrees` is no longer a per-program premise (`Top/General.lean`, `Stmt.endToEnd`). -/
def Stmt.imageAtoms : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm], CertifiedRun prod raw target witness st img bm → img.atoms = st.core.atom_table.val

/-- `BootsAtExports` (`Top/Boot.lean`) for some return reading, signature table, boot-frame landing,
entry-state reading (G1) and text length: the stage interfaces only use that the model boots
through an `ExportBoot` at `pc`, so they take any instance; the headline below fixes them as the top
theorems do. -/
def _root_.BeamcProofs.Top.NativeModel.Boots {St World : Type} (model : NativeModel St World) (pc : St → Nat) : Prop :=
  ∃ (ret : St → BitVec 64) (funs : FunSignatures) (bootRet : BitVec 64)
    (isa : Nat → List FullVal → Process World → St → Prop) (textLength : Nat),
    model.BootsAtExports pc ret funs bootRet isa textLength

/-- Closed statement of `bootExported_general`. -/
def Stmt.bootExported : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image) (pc : isa.St → Nat),
    ∀ (bm : Std.U64) [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    (agrees : DriverAgrees obj img) (booting : model.Boots pc)
    (names : model.link.names = st.core.atom_table.val)
    (bifTable : Sim.BeamToSsa.LiftVisibleExports.BifFirstExactN model.link model.link.names),
    ∀ source, SourceProgramOf model.link st.beam source →
      ∀ call process native, model.boot obj call process native →
        ∃ start, SourceBoot source call process start

/-- Closed statement of `exportsEntered_general`. -/
def Stmt.exportsEntered : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ (bm : Std.U64) [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    (agrees : DriverAgrees obj img)
    (names : model.link.names = st.core.atom_table.val)
    (bifTable : Sim.BeamToSsa.LiftVisibleExports.BifFirstExactN model.link model.link.names),
    ∀ source, SourceProgramOf model.link st.beam source →
      ∀ call (process : Process World) (start : State World), SourceBoot source call process start →
        ∃ entry, obj.entries call.modAtom call.funAtom call.args.length = some entry

/-- Closed statement of `liftLinks_general`. -/
def Stmt.liftLinks : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm] (run : CertifiedRun prod raw target witness st img bm),
    ∃ lifted, LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted

/-- Closed statement of `inputLinks_general`. -/
def Stmt.inputLinks : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm] (run : CertifiedRun prod raw target witness st img bm),
    ∃ input, CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input

/-- Closed statement of `liftProject_general`. -/
def Stmt.liftProject : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    {lifted : LiftSsaExt.Program} {input : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted)
    (full : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input),
    LiftVertical.project lifted = input

/-- Closed statement of `entries_general`. -/
def Stmt.entries : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image) (pc : isa.St → Nat),
    ∀ (bm : Std.U64) [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    (agrees : DriverAgrees obj img) (booting : model.Boots pc) {input : FullSsa.Program}
    (full : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input),
    ∃ linkedStart : ExportedCall → Process World → State World,
      ∀ call process native, model.boot obj call process native →
        ∃ s, call.entry input = some s ∧
          linkedStart call process = State.initial s process call.args

/-- **`OPT-ENTRY`** (`Stmt.entries`, proved): a booted call has an entry in the lifter output
(`EntriesRun.entry_of_run`: `finish_checked_exports` → `CompileSpec.exports` → the lifter's export
rows and function table → `programExt`), linked at its initial state. -/
theorem entries_all : Stmt.entries := by
  intro World isa model prod raw target witness st img obj pc bm _ run agrees booting input full
  refine ⟨fun call process =>
    State.initial ((call.entry input).getD ⟨call.modAtom, 0⟩) process call.args, ?_⟩
  intro call process native booted
  obtain ⟨eR, extra, e1, compiled, _, finished⟩ := run
  obtain ⟨_, _, _, _, _, boots⟩ := booting
  obtain ⟨s, hs⟩ := FunIndexTable.entry_of_run_with compiled finished agrees boots full booted
  exact ⟨s, hs, by simp only [hs, Option.getD_some]⟩

/-- Closed statement of `optimizer_general`. -/
def Stmt.optimizer : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    certified certifiedMode = false →
      OptimizerParts model.runtime st.core st.optimized witness (linkExternal model.link)
        (some st.funIndex)

/-- Closed statement of `certOpt_general`. -/
def Stmt.certOpt : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img obj : Image),
    ∀ {runtime : Runtime World} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {plan : BeamcCore.Opt.witness.ProgramWitness}
    {p q : ssa.SsaProgram} (step : OptimizeStep certifiedMode plan p q) {A : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt p external funIndex = some A),
    StageResumable runtime external funIndex p q

/-- Closed statement of `lowLinks_general`. -/
def Stmt.lowLinks : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) {input : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input),
    ∃ lowered, CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered

/-- Closed statement of `lowHop_general`. -/
def Stmt.lowHop : Prop :=
  ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
    (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
    (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) {input : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input),
    StageResumable model.runtime (linkExternal model.link) (some st.funIndex) st.optimized
      (loweredProgram st.optimized st.low)

/-- The backend stage interface at one architecture: `target`, the native machine `isaOf obj`
(read from the object), its reduction backend and `block`. -/
def Stmt.backendPartsAt (target : Target) (isaOf : Image → Spec.Mach.LTS)
    (redsOf : (obj : Image) → RedsBackend (isaOf obj).St)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) : Prop :=
  ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
    (model : NativeModel (isaOf obj).St World),
    ∀ (bm : Std.U64) [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    (agrees : DriverAgrees obj img) {input : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input)
    {lowered : FullSsa.Program}
    (lowLinks : CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered),
    ∃ parts : BackendParts (isaOf obj) (redsOf obj) model block st img obj (linkExternal model.link),
      parts.lowered = lowered

/-- Closed statement of `backendParts_general`: the backend interface on linux-x86_64, the only
target the certified build accepts (`Stmt.certifiedX86Only`, SCOPE `CERT-X86-ONLY`). -/
def Stmt.backendParts : Prop :=
  ∀ dataAddr : String → Option (BitVec 64),
  Stmt.backendPartsAt .LinuxX86_64 (fun obj => x86LTSR obj.text obj.relocs dataAddr)
    (fun obj => x86RedsBackend obj.text) x86Block

/-- **B3's `litSees_of_run`, as the headline reads it** (`Stmt.nativeMachEv` / `Stmt.compose` take it; `Top/Closure.lean`'s `litSeesOfRun_all` proves it, `Top/LitSees.lean`): for every literal `LeaSym` of the
selected program whose literal's kinds are covered, its symbol is linked at some `a`, and the
object there represents the literal in every heap view that reads the loaded constant area. -/
def LitSeesOfRun (st : Stages) (dataAddr : String → Option (BitVec 64)) (literals : ConstArea) : Prop :=
  ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction), st.mach.functions.val[g]? = some f → ∀ (k : Nat) (d : Std.U8) (n : Std.U32),
    f.ops.val[k]? = some (.LeaSym d (.Literal n)) →
    BeamcProofs.Top.LitValue.LitKindsCovered (loweredProgram st.optimized st.low) n.val →
    ∃ a, dataAddr (Sim.symRefName st.mach (.Literal n)) = some a ∧
      ∀ h : HeapView, h.Sees literals →
        -- B3's `LitWordRepr h p n a` (`Top/LitValue.lean`), unfolded
        ∀ v, (BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable
          (loweredProgram st.optimized st.low))[n.val]? = some (some v) → FullRepr h a v

/-- Closed statement of `compose_general`, on linux-x86_64 (as `Stmt.backendParts`): the backend
composes into a native simulation, under the headline's runtime / loader conventions
(`LoadsImageX86`: G1 at the boot, `MarksRuntime`, the boot frame's return address). -/
def Stmt.compose : Prop :=
  ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
    (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (funs : FunSignatures) (bootRet : BitVec 64) (literals : ConstArea),
    ∀ (run : CertifiedRun prod raw .LinuxX86_64 witness st img)
    (parts : BackendParts (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block st img obj
      (linkExternal model.link)),
    LoadsImageX86 model funs bootRet literals →
    DriverAgrees obj img → model.Coherent →
    -- LIT-VALUE-FROM-VERIFY (1) on the headline (`litSeesOfRun_all`, B3's `litSees_of_run`)
    LitSeesOfRun st model.link.dataAddr literals →
      BackendSim (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj parts.lowered

/-- **`LIT-SEES-RUN`**: for a certified x86-64 run whose object the driver agrees with and the
loader loads (`LoadsImageX86`: `LinkData`, and `LitAreaLoaded` with B3's PR), what a literal's
`LeaSym` loads represents the literal (`LitSeesOfRun`). B3's `litSees_of_run`. -/
def Stmt.litSeesOfRun : Prop :=
  ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
    (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (funs : FunSignatures) (bootRet : BitVec 64) (literals : ConstArea),
    CertifiedRun prod raw .LinuxX86_64 witness st img → DriverAgrees obj img →
    LoadsImageX86 model funs bootRet literals → LitSeesOfRun st model.link.dataAddr literals

/-- `CERT-X86-ONLY`: the certified orchestration refuses every target but linux-x86_64
(`compile_program_with` in `CERTIFIED_BUILD` mode returns `CompileError`, fail-stop), so the
AArch64 half of the headline holds vacuously until its backend is proved (SCOPE `CERT-X86-ONLY`;
the AArch64 PR lifts the refusal together with an AArch64 `backendParts` / `compose`). -/
def Stmt.certifiedX86Only : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness),
    target ≠ .LinuxX86_64 → prod.compileProgram certifiedMode raw target witness = none

/-- **`CERT-X86-ONLY`, proved**: the extracted orchestration's target refusal
(`Orch.compileProgram_certified_nonX86`). -/
theorem certifiedX86Only_all : Stmt.certifiedX86Only :=
  fun prod raw target witness h => Orch.compileProgram_certified_nonX86 prod raw target witness h

/-- **The open stage interfaces** (workflow A's open premise): one field per stage a workflow owes,
each a closed `Stmt.*` for every program. Every field is the general form of rows the scoreboard
already counts; the owner and the date are in `workflow-a.md` and the row in `General.stages.tsv`
(lemma `<field>_all`). A field is discharged by proving `<field>_all : Stmt.<field>`; it is never
assumed anywhere but as this structure, an explicit premise of `endToEndStrict_of_obligations` and
`certifiedObligations_of_obligations`.

**Inhabited (R10, on the narrow certified build).** Every field is proved by its `<field>_all`
(`Top/Closure.lean` `generalObligations`), so `endToEndStrict_all` and `certifiedObligations_all` hold;
the headline's reservations are listed in `proofs/README.md` ("The headline and its reservations").
Owners and dates are the rows of `General.stages.tsv` and the table in `workflow-a.md`. -/
structure GeneralObligations : Prop where
  /-- `DECODE-LIT-TOTAL` (D, E1; `literalsTotal_all` on the narrow build, whose literal tables are
  empty). For a general program it would need the decoder to reject a missing atom, a native
  record with flags > 1 and a map with unequal key / value counts
  (`CompileError`), then it follows from `CompileSpec.decoded`. -/
  literalsTotal : Stmt.literalsTotal
  /-- `FRAGMENT-DECIDE` (D, E1; `Top/FragmentDecide.lean`). -/
  inFragment : Stmt.inFragment
  /-- `IMAGE-ATOMS` (E, V1b; `META-EXTRACT-ENCODE`). -/
  imageAtoms : Stmt.imageAtoms
  /-- `BOOT-EXPORT` (A, loader model; D for the source side). -/
  bootExported : Stmt.bootExported
  /-- `BOOT-ENTRY` (E1 with E: the encoder's export table is complete). -/
  exportsEntered : Stmt.exportsEntered
  /-- `BACKEND-COMPOSE` (B, V2 with P1, B3, P2, RC). -/
  compose : Stmt.compose
  /-- `LIT-SEES-RUN` (B3's `litSees_of_run`, LIT-VALUE-FROM-VERIFY (1) on the headline; lead
  12-20 07:45): `litSeesOfRun_all` (`Top/Closure.lean`). -/
  litSeesOfRun : Stmt.litSeesOfRun

/-- **`DECODE-PROJ` (D, F-B; `Top/DecodeProj.lean`)**, proved on the narrow build: the reference
front end projects every program the certified build compiles (`check_narrow`'s
`first_untabled_module` and `first_wide_module`, with `decode_module` and `lift_prepare`). -/
theorem sourceProjects_all : Stmt.sourceProjects := by
  intro World isa model prod raw target witness st img bm _ run names plan prepared inFragment
  obtain ⟨_, _, _, compiled, _, _⟩ := run
  exact DecodeProj.CompileSpec.sourceProjects compiled names prepared inFragment
    (Narrow.CompileSpec.moduleLiteralsTotal compiled model.link names)

section Fields

variable {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St} {model : NativeModel isa.St World}
  {block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop} {prod : Production}
  {raw : List (Slice Std.U8)} {target : Target} {witness : witness.ProgramWitness}
  {st : Stages} {img obj : Image}

/-! ### Front end and lifter (workflow D, C3; E1 / Front C) -/

/-- `DECODE-LIT-TOTAL` (D, E1). False for a general program today: needs the decoder to reject a
missing atom, a native record with flags > 1 and a map with unequal key / value counts
(`CompileError`), then this follows from `CompileSpec.decoded`. -/
theorem literalsTotal_general (G : GeneralObligations) {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    (names : model.link.names = st.core.atom_table.val) :
    ∀ m ∈ st.beam.modules.val, ∀ values,
      Frontend.literalValues model.link m.literals.val = ok values → ∀ v ∈ values, v.isSome :=
  G.literalsTotal World isa model prod raw target witness st img bm run names

/-- `FRAGMENT-DECIDE` (D, E1): statement 12-11 23:00 (`Top/FragmentDecide.lean`
`CompileSpec.inFragment_decided` covers F1/F2/F6/S1 today), proof 12-12 16:00. -/
theorem inFragment_general (G : GeneralObligations) {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    (names : model.link.names = st.core.atom_table.val) :
    ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i) :=
  G.inFragment World isa model prod raw target witness st img bm run names

/-- `IMAGE-ATOMS` (E, V1b): the image's atom table is the compiler's. -/
theorem imageAtoms_general (G : GeneralObligations) {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) :
    img.atoms = st.core.atom_table.val :=
  G.imageAtoms prod raw target witness st img bm run

/-- `DECODE-PROJ` (D, F-B): the reference front end is total on the fragment (`sourceProjects_all`). -/
theorem sourceProjects_general (_G : GeneralObligations) {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    (names : model.link.names = st.core.atom_table.val) :
    ∀ plan, BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan) →
      (∀ i m, st.beam.modules.val[i]? = some m →
        Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i)) →
      ∃ raw names, LiftSourceNames.projectModules model.link plan
        (moduleLiterals model.link st.beam.modules.val) = some (raw, names) :=
  sourceProjects_all World isa model prod raw target witness st img bm run names

/-- `BOOT-EXPORT` (A, loader model; D for the source side). -/
theorem bootExported_general (G : GeneralObligations) {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    (agrees : DriverAgrees obj img) {pc : isa.St → Nat} (booting : model.Boots pc)
    (names : model.link.names = st.core.atom_table.val)
    (bifTable : Sim.BeamToSsa.LiftVisibleExports.BifFirstExactN model.link model.link.names) :
    ∀ source, SourceProgramOf model.link st.beam source →
      ∀ call process native, model.boot obj call process native →
        ∃ start, SourceBoot source call process start :=
  G.bootExported World isa model prod raw target witness st img obj pc bm run agrees booting names bifTable

/-- `BOOT-ENTRY` (E1 with E: the encoder's export table is complete). -/
theorem exportsEntered_general (G : GeneralObligations) {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    (agrees : DriverAgrees obj img) (names : model.link.names = st.core.atom_table.val)
    (bifTable : Sim.BeamToSsa.LiftVisibleExports.BifFirstExactN model.link model.link.names) :
    ∀ source, SourceProgramOf model.link st.beam source →
      ∀ call (process : Process World) (start : State World), SourceBoot source call process start →
        ∃ entry, obj.entries call.modAtom call.funAtom call.args.length = some entry :=
  G.exportsEntered World isa model prod raw target witness st img obj bm run agrees names bifTable

/-- `OPT-ENTRY` (A loader model + D lifter entries), with the linked entry state of each booted
call ([W] `linkedStart`): a booted call is a valid exported call of the lifter output, linked at its
initial state. -/
theorem entries_general {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    (agrees : DriverAgrees obj img) {pc : isa.St → Nat}
    (booting : ∃ (ret : isa.St → BitVec 64) (bootRet : BitVec 64)
      (entered : Nat → List FullVal → Process World → isa.St → Prop) (textLength : Nat),
      model.BootsAtExports pc ret obj.funs bootRet entered textLength)
    {input : FullSsa.Program}
    (full : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input) :
    ∃ linkedStart : ExportedCall → Process World → State World,
      ∀ call process native, model.boot obj call process native →
        ∃ s, call.ValidFor input ∧ call.entry input = some s ∧
          linkedStart call process = State.initial s process call.args := by
  obtain ⟨ret, bootRet, entered, textLength, hb⟩ := booting
  obtain ⟨linkedStart, h⟩ :=
    entries_all World isa model prod raw target witness st img obj pc bm run agrees
      ⟨ret, obj.funs, bootRet, entered, textLength, hb⟩ full
  refine ⟨linkedStart, fun call process native booted => ?_⟩
  obtain ⟨s, hs, hstart⟩ := h call process native booted
  exact ⟨s, ImageFuns.boot_valid (run.funs_included agrees full) hb booted, hs, hstart⟩

private theorem decoded_member {rs : List (Slice Std.U8)} {ms : List beamc_core.beam.BeamModule}
    (h : List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
      m = stripReflection decoded) rs ms) :
    ∀ m ∈ ms, ∃ r decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
      m = stripReflection decoded := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro m inside
    rcases List.mem_cons.mp inside with rfl | later
    · obtain ⟨decoded, ok, rfl⟩ := head
      exact ⟨_, decoded, ok, rfl⟩
    · exact ih m later

/-- The run's own `RealLift` (`LIFT-REAL-NONEMPTY`, narrow build): its fields are the run's
(`CompileSpec.decoded` / `lifted`, the fragment premise, the projection);
`tailSites` is the lifter's closure tail-call decision on the admitted program
(`LiftHopGeneric.tailSitesOf`: a `call_fun` / `call_fun2` followed by `return`, `tailSites_exact`). -/
noncomputable def realLiftOfRun {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) (link : Frontend.Linkage)
    (linkNames : link.names = st.core.atom_table.val)
    (inFragment : ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment link m (moduleLiterals link st.beam.modules.val i))
    (plan : BeamcCore.Lift.ssa.program.LiftPlan) (rawMods : LiftGuard.SourceProgram)
    (nms : LiftSourceNames.ModuleNames)
    (prep : BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan))
    (projected : LiftSourceNames.projectModules link plan (moduleLiterals link st.beam.modules.val) =
      some (rawMods, nms)) : LiftHopGeneric.RealLift st.core :=
  have spec := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec run))).1
  { link := link, beam := st.beam, plan := plan, raw := rawMods, names := nms
    decoded := by
      intro m mem
      have mem' : m ∈ st.modules := by rw [← spec.program]; exact mem
      exact decoded_member spec.decoded m mem'
    lifts := spec.liftedCertified, prepares := prep, inFragment := inFragment
    projects := projected, linkNames := linkNames, tailSites := LiftHopGeneric.tailSitesOf st.beam link
    tailExact := by
      intro inst named
      have planProg : plan.prog = st.beam := LiftProgram.prepared_program (deferOnLoad := false) prep
      have few := LiftHopGeneric.modules_fit projected
      rw [planProg] at few
      refine LiftHopGeneric.tailSites_exact named (Narrow.CompileSpec.f0Instr spec) few ?_
      intro i j m m' ctx ctx' atI atJ ctxI ctxJ same
      have named' : ∀ {k : Nat} {mk : beamc_core.beam.BeamModule} {c : Frontend.Context},
          Frontend.moduleContext link mk (moduleLiterals link st.beam.modules.val k) = some c →
          Frontend.atomId link mk 0 = some c.modAtom := by
        intro k mk c h
        unfold Frontend.moduleContext at h
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨a, ha, rfl⟩ := h
        exact ha
      rw [← planProg] at atI atJ
      exact LiftHopGeneric.projected_atoms_distinct projected atI atJ (named' ctxI) (same ▸ named' ctxJ) }

/-- `realLiftOfRun`'s beam program is the run's. -/
theorem realLiftOfRun_beam {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) (link : Frontend.Linkage) linkNames inFragment
    plan rawMods nms prep projected :
    (realLiftOfRun run link linkNames inFragment plan rawMods nms prep projected).beam = st.beam := rfl

/-- `realLiftOfRun`'s FunT index table is the run's (`Stages.funIndex`, from the same prepared
plan). -/
theorem realLiftOfRun_funTable {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) (link : Frontend.Linkage) linkNames inFragment
    plan rawMods nms prep projected :
    (realLiftOfRun run link linkNames inFragment plan rawMods nms prep projected).funTable =
      some st.funIndex := by
  show some (LiftFunIndex.funIndexOf plan) = some st.funIndex
  congr 1
  funext m id
  simp [Stages.funIndex, prep]

/-- **`LIFT-REAL-NONEMPTY` for every certified run** (narrow build): the run's lifter output is a
`RealLift`, `realLiftOfRun`. -/
theorem realLift_all : Stmt.realLift := by
  intro prod raw target witness st img bm _ run link linkNames inFragment plan rawMods nms prep projected
  exact ⟨realLiftOfRun run link linkNames inFragment plan rawMods nms prep projected, rfl, rfl, rfl⟩

/-- `REFERENCE-F0` at a certified run, under the run's FunT index table and any external table
(`REFERENCE-F0-RAISE`): every function of the lifter's output is F0 rows `programExt` accepts
(`RefFunctionNif`: the reference rows, the `-nifs` stub's query rows, the unboxed comparison rows of
`is_eq_exact`, the list-cell rows `ConsRow`, the type and shape test rows `TestRow` and the map rows `MapRow`). The argument
reads only the run's beam program, plan and lift, never the linkage;
the narrow check gives its inputs (`NarrowFacts`, `directTailsLinked_of_lift`,
`directCallsLinked_of_lift`, `makeFunsLinked_of_lift`, `literalsLinked_of_narrow`). The single source
the lowered chain, the composition layer and the lift-hop engine take the run's translation from
(`ext_of_run`). -/
theorem refFunctions_of_run {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    (noTry : ∀ m ∈ st.beam.modules.val, ∀ ins ∈ m.code.val, LiftF0Rows.NoTry ins)
    (noExc : ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ d op args exc,
      BeamcCore.Opt.ssa.SsaInstr.Prim d op args exc ∈ b.instrs.val →
        op ≠ .GetException ∧ op ≠ .ReRaise ∧ (∀ u segs, op ≠ .BsCreateBin u segs) ∧
          ¬ Narrow.RecvPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc)
    (noRecv : ∀ f ∈ st.core.functions.val, LiftHopGeneric.NoRecv f) :
    ∀ f ∈ st.core.functions.val,
      CoreToFullSsa.RefFunctionNif (CoreToFullSsa.programLink st.core (some st.funIndex)) f := by
  obtain ⟨_, _, _, spec, _, _⟩ := run
  have narrow : BeamcCore.Lift.ssa.program.check_narrow st.beam st.core true = ok (.Ok ()) := by
    have h := spec.narrow
    rw [(CertMode.certified (mode := bm))] at h
    exact h
  obtain ⟨plan, prepared, -⟩ := LiftProgram.lift_program_tables spec.lifted
  have shapes : ∀ (fid : Nat) info m, plan.ctx.funcs.val[fid]? = some info →
      st.beam.modules.val[info.module.val]? = some m → LiftF0Rows.F0Function m info := by
    obtain ⟨modules, _, few, ranges⟩ := Narrow.check_narrow_ok narrow
    exact LiftFuncRows.f0Function_of_ranges prepared
      (fun m mem ins insMem => Narrow.narrow_instr_true ((modules m mem).1 ins insMem))
      noTry (fun m mem => (ranges m mem).1) few
  have directTails := LiftHopGeneric.directTailsLinked_of_lift spec.lifted prepared
    (fun m mem => decoded_member spec.decoded m (by rw [← spec.program]; exact mem)) narrow
  have directCalls := LiftHopGeneric.directCallsLinked_of_lift spec.lifted prepared
    (fun m mem => decoded_member spec.decoded m (by rw [← spec.program]; exact mem)) narrow
  have typed := NarrowFacts.constTyped_of_narrow narrow
  have cmps := NarrowFacts.cmpTyped_of_narrow narrow
  have switches := NarrowFacts.switchTwo_of_narrow narrow
  intro f member
  obtain ⟨i, atI⟩ := List.getElem?_of_mem member
  obtain ⟨plan', prepared', -, lifted, -⟩ := LiftProgram.lift_program_tables spec.lifted
  obtain rfl : plan' = plan := by
    have h := prepared'.symm.trans prepared
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  have iLt : i < st.core.functions.val.length := (List.getElem?_eq_some_iff.mp atI).1
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = i :=
    ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := st.core.functions.property; scalar_tac)⟩
  obtain ⟨_, _, run', verified⟩ :=
    (LiftProgram.lift_program_functions_rows lifted).2 index f (by rw [indexVal]; exact atI)
  have shape : ∀ info m, plan'.ctx.funcs.val[(UScalar.cast .U32 index : U32).val]? = some info →
      st.beam.modules.val[info.module.val]? = some m → LiftF0Rows.F0Function m info := by
    intro info m atInfo atModule
    exact shapes _ info m atInfo atModule
  have rows := LiftF0Rows.lift_function_f0 shape (fun _ _ _ _ _ _ => LiftF0Rows.callsDirect_true _) run'
  have makeFuns : LiftHopGeneric.MakeFunsLinked st.core (some st.funIndex) := by
    rw [Stages.funIndex_of_prepared prepared]
    exact LiftHopGeneric.makeFunsLinked_of_lift spec.lifted prepared
      (fun m mem => decoded_member spec.decoded m (by rw [← spec.program]; exact mem)) narrow
  exact LiftHopGeneric.refFunctionNif_of_rows (LiftHopGeneric.verify_code_of_function verified) rows
    (directTails f member) (directCalls f member) (makeFuns f member) (typed f member)
    (NarrowLiterals.literalsLinked_of_narrow narrow f member)
    (NarrowFacts.primRows_of_narrow narrow noExc f member)
    (cmps f member) (switches f member) (noRecv f member)

/-- Every function of a certified run is a `NarrowExtLink.NarrowFunction` (handler-tolerant:
admits `try` / `GetException` / `ReRaise` / caught calls / all three `Raise` classes). -/
theorem narrowFunctions_of_run {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) :
    ∀ f ∈ st.core.functions.val,
      NarrowExtLink.NarrowFunction (CoreToFullSsa.programLink st.core (some st.funIndex)) f := by
  obtain ⟨_, _, _, spec, _, _⟩ := run
  have narrow : BeamcCore.Lift.ssa.program.check_narrow st.beam st.core true = ok (.Ok ()) := by
    have h := spec.narrow
    rw [(CertMode.certified (mode := bm))] at h
    exact h
  obtain ⟨plan, prepared, -⟩ := LiftProgram.lift_program_tables spec.lifted
  have decoded' := fun m mem => decoded_member spec.decoded m (by rw [← spec.program]; exact mem)
  have directTails := LiftHopGeneric.directTailsLinked_of_lift_narrow spec.lifted prepared decoded' narrow
  have directCalls := LiftHopGeneric.directCallsLinked_of_lift_narrow spec.lifted prepared decoded' narrow
  have makeFuns : LiftHopGeneric.MakeFunsLinked st.core (some st.funIndex) := by
    rw [Stages.funIndex_of_prepared prepared]
    exact LiftHopGeneric.makeFunsLinked_of_lift_narrow spec.lifted prepared decoded' narrow
  have typed := NarrowFacts.constTyped_of_narrow narrow
  have cmps := NarrowFacts.cmpTyped_of_narrow narrow
  have switches := NarrowFacts.switchTwo_of_narrow narrow
  obtain ⟨modules, -, few, ranges⟩ := Narrow.check_narrow_ok narrow
  intro f member
  obtain ⟨i, atI⟩ := List.getElem?_of_mem member
  obtain ⟨plan', prepared', -, lifted, -⟩ := LiftProgram.lift_program_tables spec.lifted
  obtain rfl : plan' = plan := by
    have h := prepared'.symm.trans prepared
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  have iLt : i < st.core.functions.val.length := (List.getElem?_eq_some_iff.mp atI).1
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = i :=
    ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := st.core.functions.property; scalar_tac)⟩
  obtain ⟨lits, locals, run', verified⟩ :=
    (LiftProgram.lift_program_functions_rows lifted).2 index f (by rw [indexVal]; exact atI)
  have codeCert : ∀ info m, plan'.ctx.funcs.val[(UScalar.cast .U32 index : U32).val]? = some info →
      st.beam.modules.val[info.module.val]? = some m → ∀ ins ∈ m.code.val, LiftAdmit.Certified ins := by
    intro info m _ atModule ins insMem
    exact Narrow.narrow_instr_true ((modules m (List.mem_of_getElem? atModule)).1 ins insMem)
  obtain ⟨rows, noArith, recvOk⟩ := NarrowRowsAll.lift_function_narrow_rows narrow member codeCert run'
  have handlerOk : NarrowHandlerEdge.HandlerEdgesOk f := by
    let src : LiftMixed.ProgSource :=
      ⟨st.beam, { names := st.core.atom_table.val, builtin := fun _ _ _ => false }, fun _ => []⟩
    letI : LiftMixed.ProgOf st.core := ⟨some src⟩
    obtain ⟨_, pooledRows⟩ := LiftProgram.lift_program_functions_pooled lifted
    obtain ⟨litsP, localsP, runP, begun, pooled⟩ := pooledRows index f (by rw [indexVal]; exact atI)
    obtain ⟨ll, -, -, -, -, -, -, -, -, -, -, -, -, -, info, infoAt, llFi, modAt⟩ :=
      LiftMixed.linked_lift_entry (src := src) rfl prepared' rfl
        runP member (by simpa [BeamcProofs.Ssa.deref_val] using pooled)
        (by simpa [BeamcProofs.Ssa.deref_val] using begun)
    have mMem : ll.input.m ∈ st.beam.modules.val := List.mem_of_getElem? modAt
    have codeM : ∀ ins ∈ ll.input.m.code.val, LiftAdmit.Certified ins :=
      fun ins insMem => Narrow.narrow_instr_true ((modules ll.input.m mMem).1 ins insMem)
    have ⟨hOrder, hFits⟩ : info.start.val ≤ info.«end».val ∧ info.«end».val < 2 ^ 32 := by
      obtain ⟨mi, m', rowsR, rf, hrf, atM', moduleIs, scanned, startIs, infoIs, endIs, -⟩ :=
        LiftFuncRows.prepared_rows prepared' info (List.mem_of_getElem? infoAt)
      have miSmall : mi < st.beam.modules.val.length := (List.getElem?_eq_some_iff.mp atM').1
      have sameIndex : info.module.val = mi := by rw [moduleIs]; exact Nat.mod_eq_of_lt (by omega)
      rw [sameIndex, atM'] at modAt
      obtain rfl := Option.some.inj modAt
      obtain ⟨rows', scanned', ok'⟩ := (ranges ll.input.m mMem).1
      rw [scanned] at scanned'
      have same : rowsR = rows' := by cases Result.ok_injective scanned'; rfl
      subst same
      obtain ⟨lt1, lt2, small, -, -⟩ := ok' rf hrf
      simp only [← startIs, ← infoIs, ← endIs] at lt1 lt2 small
      omega
    obtain ⟨endIns, endAt, endOp⟩ := LiftFuncRows.prepared_function_end prepared' (by omega)
      (List.mem_of_getElem? infoAt) modAt
    have decodedShape : ∀ m ∈ st.beam.modules.val, ∃ bytes d,
        beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m.code = d.code ∧ m.label_count = d.label_count :=
      fun m hm => let ⟨r, d, hd, heq⟩ := decoded' m hm; ⟨r, d, hd, by rw [heq]; rfl, by rw [heq]; rfl⟩
    exact NarrowHandlerClose.handlerEdgesOk_of_linked narrow decodedShape rfl rfl ll codeM
      (NarrowReadyHstack.prepared_hstack_empty ll.prepared.choose_spec)
      (congrArg (fun t => t.2.2.1) ll.startTables)
      (congrArg (fun t => t.2.2.2.1) ll.startTables)
      (congrArg (fun t => t.2.2.2.2.1) ll.startTables)
      (by rw [llFi]; exact hOrder)
      (by rw [llFi]; exact hFits)
      (fun lab hp => NarrowReadyHstack.try_label_nonzero_of_narrow narrow mMem (decodedShape _ mMem) hp)
      (by
        intro tc htc
        rw [llFi, endAt] at htc
        obtain rfl := Option.some.inj htc
        rcases endOp with h | h <;> rw [h] <;> with_unfolding_all decide)
  have callsExc : ∀ b ∈ f.blocks.val, ∀ dsts c args e,
      BeamcCore.Opt.ssa.SsaInstr.CallDirect dsts c args (some e) ∈ b.instrs.val →
      CoreToFullSsa.DirectCallOk (CoreToFullSsa.programLink st.core (some st.funIndex)) f c args.val :=
    fun b bMember dsts c args e inside =>
      LiftHopGeneric.directCallsExcLinked_of_lift_narrow spec.lifted prepared decoded' narrow member bMember inside
  exact NarrowHandlerEdge.narrowFunction_of_rows (LiftHopGeneric.verify_code_of_function verified)
    rows handlerOk noArith
    (directTails f member) (directCalls f member) callsExc (makeFuns f member) (typed f member)
    (NarrowLiterals.literalsLinked_of_narrow narrow f member)
    (NarrowFacts.primRowsNarrow_of_narrow narrow f member)
    (cmps f member) (switches f member)
    (fun blk hb => by
      obtain ⟨hw, hp, ht⟩ := recvOk blk hb
      have hw' : ∀ (l : List BeamcCore.Opt.ssa.SsaInstr),
          NarrowRowsBase.WaitOnlyAtEnd l → NarrowExtLink.WaitOnlyAtEnd l := fun l => by
        induction l with
        | nil => exact id
        | cons a l ih =>
          cases l with
          | nil => exact id
          | cons b rest => exact fun ⟨h1, h2⟩ => ⟨h1, ih h2⟩
      exact ⟨hw' _ hw, hp, ht⟩)

/-- **The lift link at a certified run** (handler-tolerant: `NarrowExtLink.narrow_ext_link`). -/
theorem ext_of_run {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) (external : Exports) :
    ∃ input lifted, CoreToFullSsa.programExt st.core external (some st.funIndex) = some input ∧
      LiftSsaExt.program st.core external (some st.funIndex) = some lifted ∧
      LiftVertical.project lifted = input :=
  NarrowExtLink.narrow_ext_link (narrowFunctions_of_run run)

/-- Where no `func_info` raise survives compaction, no primitive row is kept (no `-nifs` query, comparison
or test row), no list cell is built and no switch is lifted (the reference translation has none of them), the conclusion is
`main`'s: the reference translation is defined and `programExt` is it
(`programExt_eq_program_of_noRaise`). -/
theorem reference_of_run_noRaise {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) (external : Exports)
    (noTry : ∀ m ∈ st.beam.modules.val, ∀ ins ∈ m.code.val, LiftF0Rows.NoTry ins)
    (noRaise : ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ cls reason, b.term ≠ .Raise cls reason)
    (noQuery : ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ d op args exc,
      BeamcCore.Opt.ssa.SsaInstr.Prim d op args exc ∉ b.instrs.val)
    (noCons : ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ d head tail,
      BeamcCore.Opt.ssa.SsaInstr.MakeCons d head tail ∉ b.instrs.val)
    (noSwitch : ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ v k cases d args,
      b.term ≠ .Switch v k cases d args)
    (noBifExc : ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ d m n args e,
      BeamcCore.Opt.ssa.SsaInstr.CallBif d m n args (some e) ∉ b.instrs.val)
    (noRecv : ∀ f ∈ st.core.functions.val, LiftHopGeneric.NoRecv f) :
    ∃ std, CoreToFullSsa.program st.core external (some st.funIndex) = some std ∧
      CoreToFullSsa.programExt st.core external (some st.funIndex) = some std :=
  have noExc : ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ d op args exc,
      BeamcCore.Opt.ssa.SsaInstr.Prim d op args exc ∈ b.instrs.val →
        op ≠ .GetException ∧ op ≠ .ReRaise ∧ (∀ u segs, op ≠ .BsCreateBin u segs) ∧
          ¬ Narrow.RecvPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc :=
    fun f hf b hb d op args exc hmem => (noQuery f hf b hb d op args exc hmem).elim
  CoreToFullSsa.programExt_eq_program_of_noRaise external
    (fun f member => (refFunctions_of_run run noTry noExc noRecv f member).ext (noQuery f member) (noCons f member)
      (noSwitch f member) (noBifExc f member)) noRaise

/-- **`LIFT-LINK` for every certified run** (narrow build): the lifter's linked program exists
under the run's FunT index table (`ext_of_run`), under any linkage. -/
theorem liftLinks_all : Stmt.liftLinks := by
  intro World isa model prod raw target witness st img bm _ run
  obtain ⟨_, lifted, _, linked, _⟩ := ext_of_run run (linkExternal model.link)
  exact ⟨lifted, linked⟩

/-- **`OPT-IN-LINK` for every certified run** (narrow build): `programExt` is defined on the
lifter's output under the run's table (`ext_of_run`). -/
theorem inputLinks_all : Stmt.inputLinks := by
  intro World isa model prod raw target witness st img bm _ run
  obtain ⟨input, _, full, _⟩ := ext_of_run run (linkExternal model.link)
  exact ⟨input, full⟩

/-- **`LIFT-PROJECT` for every certified run**: the projection of the lifter's linked program is
`programExt`'s, for any program both accept (`LiftProjectExt.liftProject_ext`, no narrow premise). -/
theorem liftProject_all : Stmt.liftProject := by
  intro World isa model prod raw target witness st img bm _ run lifted input linked full
  exact LiftProjectExt.liftProject_ext linked full

/-- **`LIFT-HOP` for every certified run** (narrow build): `LiftHopGeneral.liftHop_of_shape` at the
run's own `RealLift` (`realLiftOfRun`, whose beam program is the run's). `check_narrow` gives its
`ProgramShape`, and the lift links and has a full form (`ext_of_run`). -/
theorem liftHop_all : Stmt.liftHop := by
  intro W prod raw target witness st img bm _ run runtime link lifted linked linkNames inFragment
    plan rawMods nms prep projected atoms bifTable call process s start entry sboot
  have run' := run
  obtain ⟨_, _, _, spec, _, _⟩ := run'
  have narrow : BeamcCore.Lift.ssa.program.check_narrow st.beam st.core true = ok (.Ok ()) := by
    have h := spec.narrow
    rw [(CertMode.certified (mode := bm))] at h
    exact h
  obtain ⟨input, lifted', full, linked', proj⟩ := ext_of_run run (linkExternal link)
  obtain rfl : lifted' = lifted := Option.some.inj (linked'.symm.trans linked)
  rw [proj] at entry ⊢
  have table := realLiftOfRun_funTable run link linkNames inFragment plan rawMods nms prep projected
  exact LiftHopGeneral.liftHop_of_shape runtime
    (realLiftOfRun run link linkNames inFragment plan rawMods nms prep projected)
    (LiftFamilySites.programShape_of_narrow narrow spec.liftedCertified) atoms bifTable
    (by rw [table]; exact linked) (by rw [table]; exact full) sboot entry

/-- `LIFT-LINK` (D, C3). -/
theorem liftLinks_general (G : GeneralObligations) {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) :
    ∃ lifted, LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted :=
  liftLinks_all World isa model prod raw target witness st img bm run

/-- `OPT-IN-LINK` (D, Front C: `CoreToFullSsa` coverage D1). -/
theorem inputLinks_general (G : GeneralObligations) {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) :
    ∃ input, CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input :=
  inputLinks_all World isa model prod raw target witness st img bm run

/-- `LIFT-PROJECT` (L1, proved: `LiftProjectExt.liftProject_ext`). -/
theorem liftProject_general (G : GeneralObligations) {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    {lifted : LiftSsaExt.Program} {input : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted)
    (full : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input) :
    LiftVertical.project lifted = input :=
  liftProject_all World isa model prod raw target witness st img bm run linked full

/-- The obligation field `liftHop` from `liftHop_all`: `entries` fixes `linkedStart` at the
lifter's initial state, and `liftProject` identifies the lifted program with `input`. The runtime's
BIF table (`bifTable`) is the headline's `LoadsImage.bifTable`. -/
theorem liftHop_general (G : GeneralObligations) {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm)
    (names : model.link.names = st.core.atom_table.val) (interned : model.InternedAtomsAgree)
    (bifTable : LiftVisibleExports.BifFirstExactN model.link model.link.names)
    {lifted : LiftSsaExt.Program} {input : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted)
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
  intro plan raw' names' prep projected call process native start booted sboot
  obtain ⟨s, -, hs, hstart⟩ := entries call process native booted
  rw [hstart]
  exact liftHop_all World prod raw target witness st img bm run model.runtime model.link lifted linked
    names (inFragment_general (model := model) G run names) plan raw' names' prep projected
    interned bifTable call process s start (proj ▸ hs) sboot

/-! ### The optimizer (workflow C): nothing is owed in the certified build -/

/-- The optimizer field is vacuous in the certified build (proved, no `sorry`). -/
theorem optimizer_general :
    certified certifiedMode = false →
      OptimizerParts model.runtime st.core st.optimized witness (linkExternal model.link)
        (some st.funIndex) := by
  intro h
  rw [certified_certifiedMode] at h
  cases h

/-- `CERT-OPT` (C, LV: `CertOpt.resumable`): the certified build's optimizer step refines
resumably. The statement is final: it reads the step through `OptimizeStep certifiedMode`, so when
W1 + W2 land (`OptimizeStep`'s certified branch becomes `check_program p = ok (.Ok ()) ∧
opt.optimize_certified p plan = ok (.Ok q)`) this lemma keeps its statement and its proof becomes
LV's `CertOpt.resumable`, and `OpenObligations.chain`'s certified branch calls it. Today the
certified step is the identity, so it is proved by `StageResumable.refl` (no `sorry`). -/
theorem certOpt_general {runtime : Runtime World} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {plan : BeamcCore.Opt.witness.ProgramWitness}
    {p q : ssa.SsaProgram} (step : OptimizeStep certifiedMode plan p q) {A : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt p external funIndex = some A) :
    StageResumable runtime external funIndex p q := by
  unfold OptimizeStep at step
  rw [if_pos certified_certifiedMode] at step
  rw [step.2]
  exact StageResumable.refl inLinks

/-! ### The backend (workflows B, D, E) -/

/-- In the certified build the optimizer does not run: `st.optimized = st.core` (`OptimizeStep`). -/
theorem CertifiedRun.optimized_eq {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) : st.optimized = st.core := by
  obtain ⟨_, _, _, spec, _, _⟩ := run
  have h := spec.optimized
  unfold OptimizeStep at h
  rw [if_pos (CertMode.certified (mode := bm))] at h
  exact h.2

/-- The certified build mode passes `lower_rt`'s certified test. -/
theorem certified_lowerRt :
    certifiedMode &&& BeamcCore.LowerRt.build_mode.CERTIFIED ≠ 0#u64 := by
  unfold certifiedMode BeamcCore.Lift.build_mode.CERTIFIED_BUILD BeamcCore.Lift.build_mode.CERTIFIED
    BeamcCore.Lift.build_mode.OPT_VERIFY BeamcCore.LowerRt.build_mode.CERTIFIED
  decide

/-- **`P-LOWSEM-LINK` for every certified run**: the lowered program translates under
`programExt` (`lowLinks_certified`), the optimized program being the lifted one. -/
theorem lowLinks_all : Stmt.lowLinks := by
  intro World isa model prod raw target witness st img bm _ run input inLinks
  have hopt := run.optimized_eq
  obtain ⟨_, _, _, spec, _, _⟩ := run
  exact Sim.SsaToMach.LowerRtProgram.DomainShape.lowLinks_certified (CertMode.lowerRt (mode := bm)) spec.lowered
    (hopt ▸ inLinks)

/-- **`P-LOWSEM` for every certified run**: `lower_rt` is one `StageResumable` stage
(`lowHop_generic`); `linkExternal` names no function (`EXT-OUTSIDE`, `linkExternal_outside`). -/
theorem lowHop_all : Stmt.lowHop := by
  intro World isa model prod raw target witness st img bm _ run input inLinks
  have hopt := run.optimized_eq
  obtain ⟨_, _, _, spec, _, _⟩ := run
  refine lowHop_generic model.runtime (CertMode.lowerRt (mode := bm)) spec.lowered (hopt ▸ inLinks) ?_
    spec.optimizedIds
  intro f _ n arity pc found
  unfold linkExternal at found
  split at found <;> cases found

/-- **The backend piece for every certified run** (`Stmt.backendParts`): the lowered program, its
`programExt` translation and `lower_rt`'s resumable refinement (`lowHop_all`). -/
theorem backendParts_all : Stmt.backendParts := by
  intro _ World prod raw witness st img obj model bm _ run _agrees input inLinks lowered lowLinks
  refine ⟨
    { lowered := lowered
      lowLinks := lowLinks
      lowHop := lowHop_all World _ model prod raw _ witness st img bm run inLinks }, rfl⟩

/-- `P-LOWSEM-LINK` (D, C2: `lowHop_generic`, #1223 v3, general: premises the run, the input in
`programExt`'s domain and `linkExternal_outside`). -/
theorem lowLinks_general (_G : GeneralObligations) {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) {input : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input) :
    ∃ lowered, CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered :=
  lowLinks_all World isa model prod raw target witness st img bm run inLinks

/-- `P-LOWSEM` (D, C2: `lowHop_generic`, #1223 v3). -/
theorem lowHop_general (_G : GeneralObligations) {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) {input : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input) :
    StageResumable model.runtime (linkExternal model.link) (some st.funIndex) st.optimized
      (loweredProgram st.optimized st.low) :=
  lowHop_all World isa model prod raw target witness st img bm run inLinks

/-- The backend piece of a certified run (`backendParts_all`). -/
theorem backendParts_general {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw .LinuxX86_64 witness st img bm)
    (agrees : DriverAgrees obj img) {input : FullSsa.Program}
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input)
    {lowered : FullSsa.Program}
    (lowLinks : CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered) :
    ∃ parts : BackendParts (x86LTSR obj.text obj.relocs dataAddr) (x86RedsBackend obj.text) model x86Block st img obj
      (linkExternal model.link), parts.lowered = lowered :=
  backendParts_all dataAddr World prod raw witness st img obj model bm run agrees inLinks lowLinks

/-- `BACKEND-COMPOSE` (B, V2 with P1, B3, P2, RC): the backend composes into a native simulation. -/
theorem compose_general (G : GeneralObligations) {model : NativeModel (X86StOf obj.text obj.relocs) World}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img)
    (parts : BackendParts (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block st img obj
      (linkExternal model.link)) {funs : FunSignatures} {bootRet : BitVec 64} {literals : ConstArea}
    (env : LoadsImageX86 model funs bootRet literals) :
    DriverAgrees obj img → model.Coherent →
      BackendSim (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj parts.lowered :=
  fun agrees coherent => G.compose World prod raw witness st img obj model funs bootRet literals run parts env
    agrees coherent (G.litSeesOfRun World prod raw witness st img obj model funs bootRet literals run agrees env)

end Fields

/-! ### Closed forms for `General.stages.tsv`

Only the proved fields have their `_all` here; the open ones are fields of `GeneralObligations`
and their `_all` names are reserved for the owners. -/

section
set_option linter.unusedVariables false
theorem optimizer_all : Stmt.optimizer := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply optimizer_general <;> assumption

theorem certOpt_all : Stmt.certOpt := by
  intro World isa reds model block prod raw target witness st img obj
  intros
  apply certOpt_general <;> assumption
end

/-- **`IMAGE-ATOMS`** for every certified run: `finish_checked` returned `out` (`Finished`), whose
atom table is the lifted program's (`Orch.compiled_atoms`: `check_atoms_sound` through
`verify_encoded_layout`, then `CompileSpec.atoms`), and the image reads it unchanged
(`Image.ofProgram`). -/
theorem imageAtoms_all : Stmt.imageAtoms := by
  intro prod raw target witness st img bm _ run
  obtain ⟨eR, extra, e1, hs, -, out, hfin, rfl, -⟩ := run
  exact Orch.compiled_atoms prod.ends eR e1 hs out hfin

/-- **`R-RT-BIFTABLE` on a certified run, from the headline's loader clause**: the one-way BIF
table (`OtpBifTableN`) over the run's atom table, read off `LoadsImage.bifTable` through the loader
clause (`loads`), `DriverAgrees` and `IMAGE-ATOMS`. Every proof that needs the runtime's BIF table
takes it from here instead of as a premise of its own. -/
theorem bifTable_of_loads {St World : Type} {model : NativeModel St World} {obj : Image}
    {pc : St → Nat} {ret : St → BitVec 64} {funs : FunSignatures} {bootRet : BitVec 64}
    {entered : Nat → List FullVal → Process World → St → Prop} {V : IsaView St}
    {reloc : Nat → String → Prop} {arch : BeamcProofs.Sim.MachEv.Arch} {literals : ConstArea}
    {thunkRet : Prop}
    (env : model.LoadsImage obj pc ret funs bootRet entered V reloc arch literals thunkRet)
    {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {bm : Std.U64} [CertMode bm] (run : CertifiedRun prod raw target witness st img bm) (agrees : DriverAgrees obj img) :
    Sim.BeamToSsa.LiftVisibleExports.OtpBifTableN model.link st.core.atom_table.val := by
  have names : model.link.names = st.core.atom_table.val :=
    env.loads.trans (agrees.2.2.2.1.trans (imageAtoms_all prod raw target witness st img bm run))
  rw [← names]
  exact env.otpBifTableN

/-! ## The master theorems, from `GeneralObligations` -/

section Master

variable {prod : Production} {raw : List (Slice Std.U8)} {witness : witness.ProgramWitness}

/-- **The open obligations of a run at any certified mode on linux-x86_64**, from the stage
interfaces and the backend composition at that run (`compose`): every field but `compose` reads
the mode only through `CertMode` (the CUT build's front half, `Stmt.openCut`, is this at
`cutMode`). -/
theorem openObligations_at (G : GeneralObligations) {bm : Std.U64} [CertMode bm] {st : Stages}
    {img obj : Image} {model : NativeModel (X86StOf obj.text obj.relocs) World}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img bm) (agrees : DriverAgrees obj img)
    (names : model.link.names = st.core.atom_table.val) {bootRet : BitVec 64}
    {literals : ConstArea} (env : LoadsImageX86 model obj.funs bootRet literals)
    (compose : ∀ parts : BackendParts (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text)
        model x86Block st img obj (linkExternal model.link),
      DriverAgrees obj img → model.Coherent →
        BackendSim (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj
          parts.lowered) :
    Nonempty (OpenObligations (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model
      x86Block bm st witness img obj) := by
  have interned := env.interned
  have booting : model.Boots (x86RedsBackend obj.text).pc := ⟨_, _, _, _, _, env.booting⟩
  obtain ⟨lifted, liftLinks⟩ := liftLinks_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model) G run
  obtain ⟨input, inputLinks⟩ := inputLinks_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model) G run
  obtain ⟨lowered, lowLinks⟩ := lowLinks_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model) G run inputLinks
  obtain ⟨linkedStart, entries⟩ := entries_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) run agrees ⟨_, _, _, _, env.booting⟩ inputLinks
  obtain ⟨parts, rfl⟩ := backendParts_general (dataAddr := model.link.dataAddr) run agrees inputLinks lowLinks
  exact ⟨{
    literalsTotal := literalsTotal_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model) G run names
    sourceProjects := sourceProjects_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model) G run names
    bootExported := bootExported_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model) G run agrees booting names env.bifTable
    exportsEntered := exportsEntered_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model) G run agrees names env.bifTable
    lifted := lifted
    liftLinks := liftLinks
    linkedStart := linkedStart
    liftHop := liftHop_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model) G run names interned env.bifTable liftLinks
      (liftProject_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model) G run liftLinks inputLinks) entries
    input := input
    inputLinks := inputLinks
    entries := entries
    optimizer := fun h => by rw [CertMode.certified (mode := bm)] at h; cases h
    backend := parts
    compose := compose parts }⟩

/-- **The open obligations of any certified compilation on linux-x86_64**, from the stage
interfaces (the only target the certified build accepts, `Stmt.certifiedX86Only`). -/
theorem openObligations_general (G : GeneralObligations) {st : Stages} {img obj : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img) (agrees : DriverAgrees obj img)
    (names : model.link.names = st.core.atom_table.val) {bootRet : BitVec 64}
    {literals : ConstArea} (env : LoadsImageX86 model obj.funs bootRet literals) :
    Nonempty (OpenObligations (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block
      certifiedMode st witness img obj) :=
  openObligations_at G run agrees names env (fun parts => compose_general G run parts env)

/-- **Workflow A's theorem**: for every input, a certified driver run on linux-x86_64 meets the
end-to-end obligations, under the fixed premises and the stage interfaces only. -/
theorem certified_obligations (G : GeneralObligations) {obj : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World} (fixed : FixedModel prod .LinuxX86_64)
    {bootRet : BitVec 64} {literals : ConstArea}
    (env : LoadsImageX86 model obj.funs bootRet literals)
    (ran : prod.driver raw .LinuxX86_64 witness = some obj) :
    Nonempty (EndToEndObligations (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block
      prod raw .LinuxX86_64 witness obj) :=
  ⟨{ driver := fixed.driverChecked raw witness obj
     compilation := fun st img run agrees names =>
       Classical.choice (openObligations_general G run agrees names env) }⟩

end Master

/-- Closed statement of `certified_obligations` (stage `obligations`): for every input, a certified
driver run meets the end-to-end obligations under the fixed premises only. Its row
`certifiedObligations_all` is reserved: `certifiedObligations_of_obligations generalObligations`. -/
def Stmt.certifiedObligations : Prop :=
  ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
    (witness : BeamcCore.Opt.witness.ProgramWitness) (obj : Image)
    (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (bootRet : BitVec 64) (literals : ConstArea),
    FixedModel prod .LinuxX86_64 → LoadsImageX86 model obj.funs bootRet literals →
    prod.driver raw .LinuxX86_64 witness = some obj →
    Nonempty (EndToEndObligations (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block
      prod raw .LinuxX86_64 witness obj)

theorem certifiedObligations_of_obligations (G : GeneralObligations) : Stmt.certifiedObligations :=
  fun _ _ _ _ _ _ _ _ fixed env ran => certified_obligations G fixed env ran

/-! ## The headline statement

`Stmt.endToEnd` is what the machine headline counts as "the theorem is proved"
(`General.stages.tsv`, stage `headline`): for every input, if the production driver turns the raw
modules into `obj`, the loaded object refines the BEAM program the modules denote, on x86-64 and on
AArch64 for the strict certified build (`Stmt.endToEndStrict`), and on x86-64 for the CUT build
(`Stmt.endToEndCut`). The premises of the strict half are program-independent only:

* `FixedModel prod target` (the driver is the certified orchestration, `META-DRIVER`);
* `model.LoadsImage obj …`, the runtime / loader conventions in one named clause, each field with
  its TCB row: `model.Coherent`, `model.InternedAtomsAgree`, `model.BootsAtExports` (with G1 at the
  boot, `BootEnteredX86` / `BootEnteredA64`), `model.MarksRuntime`, and the loader clause
  `model.link.names = obj.atoms` (the runtime registers the object's own atom table,
  `beamc_atom_table`; a runtime-loader convention for every program alike, trusted in `META-LOAD`), and
  the BIF table `model.link.builtin` is exactly the BIF-first names other than `erlang:apply/2,3`
  (`bifTable`, `R-RT-BIFTABLE`).

`funs`, the signature table `BootsAtExports` checks a booted process's arguments against, is the
object's own (`obj.funs`, the local fun rows the loader reads, `IMAGE-DATA`): `DriverAgrees` ties it
to the compiled image's, which `finish_checked` and `check_linked_indices` checked
(`CertifiedRun.funs_included`).

The per-program premises of `compile_program_sound_x86_64` / `_aarch64` are derived, not assumed:
`LinkAgrees` (on the certified run) from the loader clause, `DriverAgrees` and
`imageAtoms_general`; `InFragmentAll` from `inFragment_general`; `EndToEndObligations` from
`openObligations_general`. `endToEndStrict_of_obligations` proves the strict half from `GeneralObligations`.

The CUT half takes `FixedModelCut` for `FixedModel` and one more premise, `FetchApartAtBoot`
(R-RT-FETCH-APART), also program-independent; it is proved in `Top/CutSelHop.lean` (`endToEndCut_all`),
and `endToEnd_all` is in `Top/Headline.lean`.
-/

section Headline
open BeamcProofs.Sim.EndToEnd

/-- linux-x86_64: a driver run under the fixed premises refines the source. -/
theorem endToEnd_x86 {World : Type} {obj : Image} (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (prod : Production) {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness}
    (G : GeneralObligations) (fixed : FixedModel prod .LinuxX86_64)
    {bootRet : BitVec 64} {literals : ConstArea} (env : LoadsImageX86 model obj.funs bootRet literals)
    (ran : prod.driver raw .LinuxX86_64 witness = some obj) :
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      EndToEndRefines (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj source := by
  obtain ⟨img, compiledImg, agrees⟩ := fixed.driverChecked raw witness obj ran
  obtain ⟨st, eR, extra, e1, spec, hextra, hfinish⟩ :=
    Orch.compileProgram_spec prod certifiedMode (prod.canonicalOrder raw) .LinuxX86_64 witness img compiledImg
  have run : CertifiedRun prod raw .LinuxX86_64 witness st img := ⟨eR, extra, e1, spec, hextra, hfinish⟩
  have names : model.link.names = st.core.atom_table.val :=
    env.loads.trans (agrees.2.2.2.1.trans (imageAtoms_general G run))
  obtain ⟨obligations⟩ := openObligations_general (model := model) G run agrees names env
  obtain ⟨source, sourceOf, refines⟩ :=
    compilation_sound (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block spec agrees
    env.coherent (inFragment_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model) G run names)
    env.interned names obligations
  exact ⟨source, ⟨st.beam, spec.program ▸ spec.decoded, sourceOf⟩, refines⟩

/-- **The CUT build mode**, `build_mode::CERTIFIED_BUILD | build_mode::CUT_SWITCH`: the mode
`compile_program_certified_cut` (`crates/beamc-core/src/lib.rs`) passes; the driver
calls it for `--certified --cut-switch` only. -/
def cutMode : Std.U64 :=
  BeamcCore.Orch.build_mode.CERTIFIED_BUILD ||| BeamcCore.Orch.build_mode.CUT_SWITCH

/-- **The fixed premise of the CUT build** (`META-DRIVER`, as `FixedModel.driverChecked`): when the
driver run with `--certified --cut-switch` returns an object, it is what the certified orchestration
returns at `cutMode`, as loaded (`witness` holds the Route B certificates the driver put in). Satisfiable
as `FixedModel` is (the driver that
returns exactly `compileProgram cutMode`). -/
structure FixedModelCut (prod : Production) (target : Target) : Prop where
  driverChecked : ∀ raw witness obj, prod.driver raw target witness = some obj →
    ∃ img, prod.compileProgram cutMode (prod.canonicalOrder raw) target witness = some img ∧
      DriverAgrees obj img

/-- **R-RT-FETCH-APART where the CUT statement takes it**: `Runtime.F0FetchApart` at the pid of every
process the model boots, under the linked atom names. Not at every pid: the clause speaks of the caller's own
queue and may be false of another's (`Spec/FetchApart.lean`). The strict statement does not take it. -/
def FetchApartAtBoot {World : Type} {obj : Image} (model : NativeModel (X86StOf obj.text obj.relocs) World) : Prop :=
  ∀ call process native, model.boot obj call process native →
    model.runtime.F0FetchApart process.pid model.link.names

/-- **Explicit `Runtime.Sync` clause for `f0SyncOnly` calls on the CUT route** (`Wall 1 A2`):
parameterized by an explicit `drainPrefix` relation (never wrapped in `∃ drainPrefix`), at the pid
of every process the model boots. The strict statement (`Stmt.endToEndStrict`) does not take it. -/
def SyncAtBoot {World : Type} {obj : Image} (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop) : Prop :=
  ∀ call process native, model.boot obj call process native →
    model.runtime.Sync process.pid
      (fun m f a => F0Commutes (model.link.names.getD m "") (model.link.names.getD f "") a)
      drainPrefix

/-- **CUT source-step relation** (`Wall 1 A2`, Fable/Lead Option A): extends
`BeamToSsa.LiftGuard.sourceStep` with an explicit silent/stuttering `SyncStep` (`Trace = []`) that
drains the machine's leading `Apart` prefix `pending` into `world := w'` and
`mailbox := enqueueAll s.process.mailbox pending`, preserving `pid`, `heap`, `reds`, `stack`,
`frame`, and `pc`. `LiftGuard.sourceStep` and `Stmt.endToEndStrict` are untouched. -/
inductive sourceStepCut {World : Type} (runtime : Runtime World) (names : List String)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (source : BeamToSsa.LiftGuard.SourceProgram) :
    State World → Trace → State World → Prop where
  | base {s s' : State World} {tr : Trace} :
      BeamToSsa.LiftGuard.sourceStep runtime source s = .next tr s' →
      sourceStepCut runtime names drainPrefix source s tr s'
  | sync {s : State World} {pending : List (Bool × FullVal)} {w' : World} :
      SyncStep runtime s.process.pid
        (fun m f a => F0Commutes (names.getD m "") (names.getD f "") a)
        drainPrefix s.process.world pending w' →
      sourceStepCut runtime names drainPrefix source s []
        { s with process := { s.process with
            world := w'
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll s.process.mailbox pending } }

/-- **Relational infinite source run**: an infinite sequence of states `states` with
`srcEdge (states n) (events n) (states (n + 1))`. -/
def RelInfiniteRun {S : Type} (srcEdge : S → Trace → S → Prop) (start : S)
    (states : Nat → S) (events : Nat → Trace) : Prop :=
  states 0 = start ∧ ∀ n, srcEdge (states n) (events n) (states (n + 1))

/-- **Relational `BlocksAfter`**: after a finite `RelSeg` reaching `s`, the source blocks emitting `tr`. -/
def RelBlocksAfter {S : Type} (srcEdge : S → Trace → S → Prop)
    (srcBlock : S → Trace → S → Prop) (start : S) (events : Trace) : Prop :=
  ∃ k pre s tr t, RelSeg srcEdge start k pre s ∧ srcBlock s tr t ∧ events = pre ++ tr

/-- **Relational `DivergeMatch`**: every infinite native execution matches either an infinite
relational source run with the same visible prefixes, or a run that blocks after emitting the
exact visible events. -/
def RelDivergeMatch {S : Type} (srcEdge : S → Trace → S → Prop)
    (srcBlock : S → Trace → S → Prop) (start : S) (events : Nat → Trace) : Prop :=
  (∃ originStates originEvents, RelInfiniteRun srcEdge start originStates originEvents ∧
    ∀ visible, BeamcProofs.Opt.FullPassSound.VisiblePrefix originEvents visible ↔
      BeamcProofs.Opt.FullPassSound.VisiblePrefix events visible) ∨
  ∃ blocked, RelBlocksAfter srcEdge srcBlock start blocked ∧
    ∀ visible, BeamcProofs.Opt.FullPassSound.VisiblePrefix events visible ↔
      visible <+: BeamcProofs.Opt.FullPassSound.eraseInternalEvents blocked

/-- **Relational `NativeRefines`** for the CUT route (`Wall 1 A2`): exact analogue of
`Top.NativeRefines` (`Top/Pipeline.lean:815`) parameterized by a relational source step
(`sourceStepCutResumed`) instead of a deterministic `StepFn`. `Top.NativeRefines`,
`Top.NativeRefinesObs`, and `Stmt.endToEndStrict` are untouched. -/
structure NativeRefinesCut {S World : Type}
    (edge : EventState S World → Trace → EventState S World → Prop)
    (abi : EventABI S World) (native : EventState S World)
    (srcEdge : State World → Trace → State World → Prop)
    (srcEnds : State World → Trace → Final → Prop)
    (srcBlock : State World → Trace → State World → Prop)
    (start : State World) : Prop where
  prefixes : ∀ trace reached, EventPath edge native trace reached →
    ∃ k events s', RelSeg srcEdge start k events s' ∧
      (BeamcProofs.Opt.FullPassSound.eraseInternalEvents trace <+:
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents events ∨
       ∃ last final, srcEnds s' last final ∧
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents trace <+:
          BeamcProofs.Opt.FullPassSound.eraseInternalEvents (events ++ last))
  terminal : ∀ trace reached last final, EventPath edge native trace reached →
    EventFinal abi reached last final →
    ∃ k before s' last', RelSeg srcEdge start k before s' ∧ srcEnds s' last' final ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents (before ++ last') =
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents (trace ++ last)
  progress : ∀ trace reached, EventPath edge native trace reached →
    (∃ events next, edge reached events next) ∨ (∃ last final, EventFinal abi reached last final) ∨
      abi.failStopAt reached.cpu ∨ ∃ e, abi.envEndAt reached.cpu reached.world e
  diverges : ∀ states events, NativeInfiniteRun edge native states events →
    RelDivergeMatch srcEdge srcBlock start events

/-- **Resumed, stripped CUT source-step relation**: extends `resumeStep (stripStep (sourceStep ...))`
with the explicit silent/stuttering `SyncStep` (`Trace = []`). `drainPrefix` is always an explicit
parameter. -/
inductive sourceStepCutResumed {World : Type} (runtime : Runtime World) (names : List String)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (source : BeamToSsa.LiftGuard.SourceProgram) :
    State World → Trace → State World → Prop where
  | base {s s' : State World} {tr : Trace} :
      resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep runtime source)) s = .next tr s' →
      sourceStepCutResumed runtime names drainPrefix source s tr s'
  | sync {s : State World} {pending : List (Bool × FullVal)} {w' : World} :
      SyncStep runtime s.process.pid
        (fun m f a => F0Commutes (names.getD m "") (names.getD f "") a)
        drainPrefix s.process.world pending w' →
      sourceStepCutResumed runtime names drainPrefix source s []
        { s with process := { s.process with
            world := w'
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll s.process.mailbox pending } }

/-- **Stripped terminal relation for the CUT route**. -/
def sourceDoneCut {World : Type} (runtime : Runtime World)
    (source : BeamToSsa.LiftGuard.SourceProgram) (s : State World) (tr : Trace) (final : Final) : Prop :=
  resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep runtime source)) s = .done tr final

/-- **Relational safety for the CUT route**: every state reachable via `srcEdge`
(including after any explicit `SyncStep`) is non-stuck under `step`. -/
def SafeFromCut {World : Type}
    (srcEdge : State World → Trace → State World → Prop)
    (step : BeamcProofs.Opt.FullPassSound.StepFn (State World))
    (start : State World) : Prop :=
  ∀ n trace s, RelSeg srcEdge start n trace s → step s ≠ .stuck

/-- **CUT end-to-end refinement** using `NativeRefinesCut`, `sourceStepCutResumed`, and
relational `SafeFromCut` (explicit `SyncStep` with `Trace = []`, explicit `drainPrefix` parameter).
`EndToEndRefines` and `Stmt.endToEndStrict` are untouched. -/
def EndToEndRefinesCut {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (obj : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (source : BeamToSsa.LiftGuard.SourceProgram) : Prop :=
  ∀ call process native, model.boot obj call process native →
    (∃ start, SourceBoot source call process start) ∧
    ∀ start, SourceBoot source call process start →
      SafeFromCut (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
        (BeamToSsa.LiftGuard.sourceStep model.runtime source) start →
      NativeRefinesCut
        (stripEdge (NativeEdge isa reds model obj))
        model.abi.strip
        native
        (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
        (sourceDoneCut model.runtime source)
        (fun s tr s' => stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source) s = .blocked tr s')
        start

/-- **The headline of the strict certified build** (`certifiedMode`): x86-64 and AArch64, premises
program-independent only. -/
def Stmt.endToEndStrict : Prop :=
  (∀ (World : Type) (obj : Image) (model : NativeModel (X86StOf obj.text obj.relocs) World)
      (prod : Production) (raw : List (Slice Std.U8)) (witness : BeamcCore.Opt.witness.ProgramWitness)
      (bootRet : BitVec 64) (literals : ConstArea),
    FixedModel prod .LinuxX86_64 →
    model.LoadsImage obj (x86RedsBackend obj.text).pc x86BootRet obj.funs bootRet
      (fun _ args process s => BootEntered.BootEnteredX86 F0.AbiWitness.abiReal literals args process s)
      x86View (RelocAtX86 obj.relocs) .x86 literals (ThunkReturnAllX86 model bootRet literals) →
    prod.driver raw .LinuxX86_64 witness = some obj →
    (∀ call process entry, BootArgs obj.funs call.args process →
      obj.entries call.modAtom call.funAtom call.args.length = some entry →
      ∃ native, model.boot obj call process native) ∧
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      EndToEndRefines (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj source) ∧
  (∀ (World : Type) (obj : Image) (model : NativeModel (a64LTSR obj.text obj.relocs).St World)
      (prod : Production) (raw : List (Slice Std.U8))
      (target : {t : Target // t = .LinuxAArch64 ∨ t = .MacOSAArch64})
      (witness : BeamcCore.Opt.witness.ProgramWitness)
      (bootRet : BitVec 64) (literals : ConstArea),
    FixedModel prod target.1 →
    model.LoadsImage obj (a64RedsBackend obj.text).pc a64BootRet obj.funs bootRet
      (fun _ args process s => BootEntered.BootEnteredA64 F0.AbiWitness.abiReal literals args process s)
      a64View (RelocAtA64 obj.relocs) .a64 literals True →
    prod.driver raw target.1 witness = some obj →
    (∀ call process entry, BootArgs obj.funs call.args process →
      obj.entries call.modAtom call.funAtom call.args.length = some entry →
      ∃ native, model.boot obj call process native) ∧
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      EndToEndRefines (a64LTSR obj.text obj.relocs) (a64RedsBackend obj.text) model obj source)

/-- **The headline for the CUT build**: `Stmt.endToEndStrict`'s x86-64 conjunct with
`FixedModelCut` for `FixedModel`, R-RT-FETCH-APART at the booted processes (`FetchApartAtBoot`),
and explicit `Runtime.Sync` at the booted processes (`SyncAtBoot model drainPrefix`, with
`drainPrefix` an explicit parameter, never wrapped in `∃`). Concludes `EndToEndRefinesCut`
(explicit silent `SyncStep` with `Trace = []`). AArch64 is refused by the certified orchestration
in both modes (`CERT-X86-ONLY`). -/
def Stmt.endToEndCut : Prop :=
  ∀ (World : Type) (obj : Image) (model : NativeModel (X86StOf obj.text obj.relocs) World)
      (prod : Production) (raw : List (Slice Std.U8)) (witness : BeamcCore.Opt.witness.ProgramWitness)
      (bootRet : BitVec 64) (literals : ConstArea)
      (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop),
    FixedModelCut prod .LinuxX86_64 →
    model.LoadsImage obj (x86RedsBackend obj.text).pc x86BootRet obj.funs bootRet
      (fun _ args process s => BootEntered.BootEnteredX86 F0.AbiWitness.abiReal literals args process s)
      x86View (RelocAtX86 obj.relocs) .x86 literals (ThunkReturnAllX86 model bootRet literals) →
    FetchApartAtBoot model →
    SyncAtBoot model drainPrefix →
    prod.driver raw .LinuxX86_64 witness = some obj →
    (∀ call process entry, BootArgs obj.funs call.args process →
      obj.entries call.modAtom call.funAtom call.args.length = some entry →
      ∃ native, model.boot obj call process native) ∧
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      EndToEndRefinesCut (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj
        drainPrefix source

/-- The entry states of the x86-64 headlines (`LoadsImageX86`'s `booting`). -/
abbrev BootX86 (World : Type) (obj : Image) (bootRet : BitVec 64) (literals : ConstArea) :=
  ExportBoot (X86StOf obj.text obj.relocs) World (x86RedsBackend obj.text).pc x86BootRet obj.funs bootRet
    (fun _ args process s => BootEntered.BootEnteredX86 F0.AbiWitness.abiReal literals args process s)

/-- **beamrt starts `process` at a lambda of `obj`**: the lambda of module `mod` with FunT index `index`, `arity`
arguments and `n` captured values, both in `args`, in this order. `spawn(Fun)` starts a fun of no argument only;
`spawn(erlang, apply, [Fun, Args])` starts one of any arity. -/
def LocalBoot {World : Type} {obj : Image} {bootRet : BitVec 64} {literals : ConstArea}
    (b : BootX86 World obj bootRet literals)
    (mod index arity n : Nat) (args : List FullVal) (process : Process World)
    (native : EventState (X86StOf obj.text obj.relocs) World) : Prop :=
  ∃ code, obj.lambdaCode mod index arity n = some code ∧ args.length = arity + n ∧
    b.entered code.toNat args process native.cpu ∧ native.world = process.world

/-- **Every process started at a lambda refines the source** from the fun's label: the source program has the fun, with
the lambda's signature, and where the source is safe from there the native execution refines it. `b` is any description
of beamrt's entry states, the one `model.boot` is made of among them. -/
def LocalStartsRefine {World : Type} {obj : Image} (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (bootRet : BitVec 64) (literals : ConstArea) (source : BeamToSsa.LiftGuard.SourceProgram) : Prop :=
  ∀ b : BootX86 World obj bootRet literals,
    ∀ mod index arity n args process native, LocalBoot b mod index arity n args process native →
      model.runtime.F0FetchApart process.pid model.link.names →
      ∃ entry, source.tables.funs mod index = some entry ∧ entry.signature = ⟨arity, n⟩ ∧
        (SafeFrom (BeamToSsa.LiftGuard.sourceStep model.runtime source) (State.initial ⟨mod, entry.pc⟩ process args) →
          NativeRefinesObs
            (NativeEdge (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj)
            model.abi native (BeamToSsa.LiftGuard.sourceStep model.runtime source)
              (State.initial ⟨mod, entry.pc⟩ process args))

/-- **`BOOT-CLOSURE` for the CUT build**: under the premises of `Stmt.endToEndCut` (and
`F0FetchApart` at each started process's pid, inside `LocalStartsRefine`), the source program
the driver's raw modules denote is refined by every process beamrt starts at a lambda of `obj`. -/
def Stmt.localStartsCut : Prop :=
  ∀ (World : Type) (obj : Image) (model : NativeModel (X86StOf obj.text obj.relocs) World)
      (prod : Production) (raw : List (Slice Std.U8)) (wit : BeamcCore.Opt.witness.ProgramWitness)
      (bootRet : BitVec 64) (literals : ConstArea),
    FixedModelCut prod .LinuxX86_64 →
    model.LoadsImage obj (x86RedsBackend obj.text).pc x86BootRet obj.funs bootRet
      (fun _ args process s => BootEntered.BootEnteredX86 F0.AbiWitness.abiReal literals args process s)
      x86View (RelocAtX86 obj.relocs) .x86 literals (ThunkReturnAllX86 model bootRet literals) →
    FetchApartAtBoot model →
    prod.driver raw .LinuxX86_64 wit = some obj →
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      LocalStartsRefine model bootRet literals source

/-- **The headline statement**: the strict certified build (`--certified`), the CUT build
(`--certified --cut-switch`), and local closure starts on the CUT build (`BOOT-CLOSURE`).
Each conjunct has its own `prod`: a `Production` is the driver under one setting of the switch. -/
def Stmt.endToEnd : Prop :=
  Stmt.endToEndStrict ∧ Stmt.endToEndCut ∧ Stmt.localStartsCut

/-- The strict half from the stage interfaces (`endToEndStrict_all`, `Top/Closure.lean`). -/
theorem endToEndStrict_of_obligations (G : GeneralObligations) : Stmt.endToEndStrict :=
  ⟨fun _ obj model prod _ _ _ _ fixed env ran =>
    ⟨fun _ process _ covered found => by
        obtain ⟨⟨b, booted⟩, _⟩ := env.booting
        rw [booted]
        exact b.boot_nonempty covered found,
      endToEnd_x86 model prod G fixed env ran⟩,
   fun _ obj _ prod raw target witness _ _ fixed _ ran => by
    -- AArch64: the certified build refuses the target (`CERT-X86-ONLY`), so no driver run exists.
    exfalso
    obtain ⟨img, compiled, -⟩ := fixed.driverChecked raw witness obj ran
    have ne : target.1 ≠ .LinuxX86_64 := by rcases target.2 with h | h <;> rw [h] <;> intro h' <;> cases h'
    rw [certifiedX86Only_all prod _ _ witness ne] at compiled
    cases compiled⟩

end Headline

end BeamcProofs.Top.General
