/-
**Narrow BOOT-EXPORT, the source side (`bootExported_narrow`).** A process the loader boots at an
exported entry of a certified object also starts in the source: the image's entry `(m, f, a)` is a
core export (`EntriesExported` from #1397's `finish_checked_exports`, and `MachCoreExports` from
`CompileSpec.exports`, the orchestration's fail-closed `same_exports`), the core
export row comes from an export `e` of some module (`PrepareExports.prepared_export_rows`), whose
`func_info` names the same atom (`Frontend.validated_export_entry`), so through the atom map
(`atomMap_linked_of`) `e`'s source key is `(f, a)` and the module's source export table resolves it
to `e`'s label PC (`projectSource_export_exists`). That is `SourceBoot`.
-/
import BeamcProofs.Top.General
import BeamcProofs.Top.ExportOrigin
import BeamcProofs.Top.OrchExports
import BeamcProofs.Frontend.LabelsUnique

namespace BeamcProofs.Top.BootExportNarrow

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.General
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open private extendedModule from BeamcProofs.Sim.BeamToSsa.LiftGuard
open private exportEntries from BeamcProofs.Frontend.DecodeToFullBeam

/-- An entry of the image is an export of the selected machine program (`entriesExported`). -/
def EntriesExported : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    CertifiedRun prod raw target witness st img →
    ∀ m f a x, img.entries m f a = some x →
      ∃ row ∈ st.mach.exports.val, row.1.val = m ∧ row.2.1.val = f ∧ row.2.2.1.val = a

/-- Instruction selection keeps the core's export table (`machCoreExports`). -/
def MachCoreExports : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    CertifiedRun prod raw target witness st img → st.mach.exports.val = st.core.exports.val

/-- **`EntriesExported` (IMAGE-EXPORTS-AGREE, #1397).** `finish_checked` returned the image only
after `check_exports` matched its export table with `mach.exports` (`finish_checked_exports`). -/
theorem entriesExported : EntriesExported := by
  intro prod raw target witness st img run m f a x found
  obtain ⟨eR, extra, e1, -, -, out, finished, rfl⟩ := run
  obtain ⟨row, member, key⟩ :=
    (BeamcProofs.Top.finish_checked_exports prod.ends eR e1 st.mach target _ out finished).2 m f a x found
  simp only [Prod.mk.injEq] at key
  exact ⟨row, member, key.1, key.2.1, key.2.2⟩

/-- **`MachCoreExports`.** The orchestration compares the selected program's export table with the
core's, fail closed (`same_exports`), and `CompileSpec.exports` records it. -/
theorem machCoreExports : MachCoreExports := by
  intro prod raw target witness st img run
  obtain ⟨_, _, _, spec, -, -⟩ := run
  exact spec.exports

/-- **Named input (Front C, G3b `UniqueIds`, here on the certified run).** The core's functions have
distinct ids. -/
def CoreIdsUnique : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    CertifiedRun prod raw target witness st img → (st.core.functions.val.map (·.id.val)).Nodup

/-- **Narrow BOOT-EXPORT (source side).** A process the loader boots from a certified object at an
exported entry starts the source's exported function of that name and arity. -/
theorem bootExported_narrow (unique : CoreIdsUnique) :
    ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
      (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
      (st : Stages) (img obj : Image),
      CertifiedRun prod raw target witness st img →
      DriverAgrees obj img →
      (∀ call process native, model.boot obj call process native →
        call.args.length ≤ maxEntryArgs ∧
          ∃ e, obj.entries call.modAtom call.funAtom call.args.length = some e) →
      model.link.names = st.core.atom_table.val →
      -- Named hypothesis 4 (`EXPORTS-NOT-BUILTIN`; the runtime's BIF-first set, C3 ruling 12-13 on
      -- `bif_first`): a name the program exports is not one the runtime resolves to a builtin first.
      (∀ m n a id, (Opt.Extracted.CoreToFullSsa.programLink st.core).exportId m n a = some id →
        model.link.builtin m n a = false) →
      ∀ source, SourceProgramOf model.link st.beam source →
        ∀ call process native, model.boot obj call process native →
          ∃ start, SourceBoot source call process start := by
  intro World isa model prod raw target witness st img obj run agrees bootAtEntries linkNames
    exportsNotBuiltin source sourceOf call process native booted
  obtain ⟨_, entry, found⟩ := bootAtEntries call process native booted
  have imgFound : img.entries call.modAtom call.funAtom call.args.length = some entry := by
    rw [← agrees.2.2.1]; exact found
  obtain ⟨row, member, hm, hn, ha⟩ := entriesExported prod raw target witness st img run _ _ _ _ imgFound
  rw [machCoreExports prod raw target witness st img run] at member
  obtain ⟨id, hid⟩ := exportId_of_row member hm hn ha
  obtain ⟨eR, extra, e1, compiled, _, _⟩ := run
  obtain ⟨plan, rawMods, names, prepares, projects, rfl⟩ := sourceOf
  have decoded : ∀ m ∈ st.beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d := by
    intro m member
    rw [compiled.program] at member
    have related : ∀ {rs : List (Slice Std.U8)} {ms : List beamc_core.beam.BeamModule},
        List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
          m = stripReflection decoded) rs ms →
        ∀ m ∈ ms, ∃ bytes d, beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d := by
      intro rs ms h
      induction h with
      | nil => simp
      | cons head _ ih =>
        intro m inside
        rcases List.mem_cons.mp inside with rfl | later
        · obtain ⟨d, ok, rfl⟩ := head
          exact ⟨_, d, ok, rfl⟩
        · exact ih m later
    exact related compiled.decoded m member
  obtain ⟨spc, exported⟩ := core_export_source labelsUniqueF0 compiled.lifted prepares decoded projects linkNames
    (unique prod raw target witness st img ⟨eR, extra, e1, compiled, by assumption, by assumption⟩) hid
    (exportsNotBuiltin _ _ _ _ hid)
  exact ⟨_, spc, exported, rfl⟩

end BeamcProofs.Top.BootExportNarrow
