/-
# The headline statement (workflow A, owner V5)

`Stmt.endToEnd` is what the machine headline counts as "the theorem is proved"
(`General.stages.tsv`, stage `headline`): for every input, if the production driver turns the raw
modules into `obj`, the loaded object refines the BEAM program the modules denote, on x86-64 and on
AArch64. Its premises are program-independent only:

* `FixedModel prod target` (the driver is the certified orchestration, `META-DRIVER`);
* the runtime model's fixed clauses: `model.Coherent`, `model.InternedAtomsAgree`,
  `model.BootsAtExports`, and the loader clause `model.link.names = obj.atoms` (the runtime
  registers the object's own atom table, `beamc_atom_table`).

The per-program premises of `compile_program_sound_x86_64` / `_aarch64` are derived, not assumed:
`LinkAgrees` (on the certified run) from the loader clause, `DriverAgrees` and
`imageAtoms_general`; `InFragmentAll` from `inFragment_general`; `EndToEndObligations` from
`openObligations_general`. The proof below has no `sorry` of its own: it is clean exactly when the
field lemmas of `Top/General.lean` are.
-/
import BeamcProofs.Top
import BeamcProofs.Top.General

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.EndToEnd
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Top

/-- Any architecture: a driver run under the fixed premises refines the source. -/
theorem endToEnd_generic {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) (prod : Production)
    {raw : List (Slice Std.U8)} {target : Target} {witness : BeamcCore.Opt.witness.ProgramWitness} {obj : Image}
    (fixed : FixedModel prod target) (coherent : model.Coherent)
    (interned : model.InternedAtomsAgree) (loads : model.link.names = obj.atoms)
    (ran : prod.driver raw target witness = some obj) :
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      EndToEndRefines isa reds model obj source := by
  obtain ⟨img, compiledImg, agrees⟩ := fixed.driverChecked raw witness obj ran
  obtain ⟨st, eR, extra, e1, spec, hextra, hfinish⟩ :=
    Orch.compileProgram_spec prod certifiedMode (prod.canonicalOrder raw) target witness img compiledImg
  have run : CertifiedRun prod raw target witness st img := ⟨eR, extra, e1, spec, hextra, hfinish⟩
  have names : model.link.names = st.core.atom_table.val :=
    loads.trans (agrees.2.2.2.1.trans (imageAtoms_general run))
  obtain ⟨obligations⟩ :=
    openObligations_general (isa := isa) (reds := reds) (model := model) (block := block) run agrees names
  obtain ⟨source, sourceOf, refines⟩ := compilation_sound isa reds model block spec agrees coherent
    (inFragment_general (model := model) run names)
    interned names obligations
  exact ⟨source, ⟨st.beam, spec.program ▸ spec.decoded, sourceOf⟩, refines⟩

/-- **The headline statement.** x86-64 and AArch64, premises program-independent only. -/
def Stmt.endToEnd : Prop :=
  (∀ (World : Type) (obj : Image) (model : NativeModel (x86LTSR obj.text obj.relocs).St World)
      (prod : Production) (raw : List (Slice Std.U8)) (witness : BeamcCore.Opt.witness.ProgramWitness),
    FixedModel prod .LinuxX86_64 → model.Coherent → model.InternedAtomsAgree →
    model.BootsAtExports (x86RedsBackend obj.text).pc → model.link.names = obj.atoms →
    prod.driver raw .LinuxX86_64 witness = some obj →
    (∀ call process entry, call.args.length ≤ maxEntryArgs →
      obj.entries call.modAtom call.funAtom call.args.length = some entry →
      ∃ native, model.boot obj call process native) ∧
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      EndToEndRefines (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model obj source) ∧
  (∀ (World : Type) (obj : Image) (model : NativeModel (a64LTSR obj.text obj.relocs).St World)
      (prod : Production) (raw : List (Slice Std.U8))
      (target : {t : Target // t = .LinuxAArch64 ∨ t = .MacOSAArch64})
      (witness : BeamcCore.Opt.witness.ProgramWitness),
    FixedModel prod target.1 → model.Coherent → model.InternedAtomsAgree →
    model.BootsAtExports (a64RedsBackend obj.text).pc → model.link.names = obj.atoms →
    prod.driver raw target.1 witness = some obj →
    (∀ call process entry, call.args.length ≤ maxEntryArgs →
      obj.entries call.modAtom call.funAtom call.args.length = some entry →
      ∃ native, model.boot obj call process native) ∧
    ∃ source, SourceOfModules model.link (prod.canonicalOrder raw) source ∧
      EndToEndRefines (a64LTSR obj.text obj.relocs) (a64RedsBackend obj.text) model obj source)

theorem endToEnd_all : Stmt.endToEnd :=
  ⟨fun _ obj model prod _ _ fixed coherent interned booting loads ran =>
    ⟨fun _ process _ accepted found => by
        obtain ⟨b, booted⟩ := booting
        rw [booted]
        exact b.boot_nonempty process accepted found,
      endToEnd_generic (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model x86Block prod
        fixed coherent interned loads ran⟩,
   fun _ obj model prod _ _ _ fixed coherent interned booting loads ran =>
    ⟨fun _ process _ accepted found => by
        obtain ⟨b, booted⟩ := booting
        rw [booted]
        exact b.boot_nonempty process accepted found,
      endToEnd_generic (a64LTSR obj.text obj.relocs) (a64RedsBackend obj.text) model a64Block prod
        fixed coherent interned loads ran⟩⟩

end BeamcProofs.Top.General
