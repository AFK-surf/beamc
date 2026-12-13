import BeamcProofs.Top.BootExportNarrow

/-!
**Narrow BOOT-ENTRY (`exportsEntered_narrow`).** The converse of narrow BOOT-EXPORT
(`BootExportNarrow.bootExported_narrow`): every export of the source program of a certified run has
an entry in the loaded object's export table, so the top theorem is not vacuous by an empty table.

The source export `(m, n, a)` of the canonical source comes from a projected module `k` whose
module atom is `m` (`LiftSourceNames.project_external_export`), and from an export entry `e` of that
module named `n` with arity `a` (the projection's export table looks the key up among the module's
export entries). `lift_prepare` collected a row `(key, fid)` of `exports_in_order` for every export
of every module (`module_exports` pushes one row per export or fails), with `fid` the function the
module's label table gives `e.label` and the key's low byte `e.arity`. `lift_program` turns that row
into the core export row `(mod_atom, fun_atom, arity, fid)` of the function `fid`
(`ProgramTables.export_rows_in_order`), and that function was registered from the `func_info`
before `e.label` (`PrepareExports.Shaped`), which names the same atom as `e`
(`Frontend.validated_export_entry`); through the atom map (`atomMap_linked_of`) the row is
`(m, n, a)`. Instruction selection keeps the core's export table (`MachCoreExports`, V1b), and the
encoder writes an entry for every export of the selected program (`MachExportsImaged`, V1b, the
counterpart of BOOT-EXPORT's `EntriesExported`).
-/

namespace BeamcProofs.Top.BootEntryNarrow

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcCore.Lift
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.General
open BeamcProofs.Top.BootExportNarrow
open BeamcProofs.Top.PrepareExports
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Ssa (bind_eq_ok push_ok vidx_ok sidx_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_loop flow)
open private extendedModule from BeamcProofs.Sim.BeamToSsa.LiftGuard
open private exportEntries from BeamcProofs.Frontend.DecodeToFullBeam

/-! ### The narrow statement -/

/-- **Named hypothesis (V1b, encoder side; counterpart of BOOT-EXPORT's `EntriesExported`).**
Every export row of the selected machine program has an entry in the image's export table, keyed by
the core atom ids the row carries (the image's atom table is the core's, which `encode_program`
writes). Discharged with `EntriesExported` by B2's object-table check (`verify_object_tables`);
scoreboard row `IMAGE-EXPORTS-AGREE` (both directions), under `IMAGE-DATA`. -/
def MachExportsImaged : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    CertifiedRun prod raw target witness st img →
    ∀ row ∈ st.mach.exports.val, ∃ x, img.entries row.1.val row.2.1.val row.2.2.1.val = some x

/-- **Narrow BOOT-ENTRY.** Every export of the source program of a certified run has an entry in
the loaded object's export table: the `exportsEntered` field of `OpenObligations`
(`Top/Obligations.lean`), on the certified build. -/
theorem exportsEntered_narrow (machImaged : MachExportsImaged) (machCore : MachCoreExports)
    (labels : LabelsUniqueF0) (unique : CoreIdsUnique) :
    ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
      (link : Frontend.Linkage),
      CertifiedRun prod raw target witness st img →
      DriverAgrees obj img →
      link.names = st.core.atom_table.val →
      ∀ source, SourceProgramOf link st.beam source →
        ∀ call (process : Process World) (start : State World), SourceBoot source call process start →
          ∃ entry, obj.entries call.modAtom call.funAtom call.args.length = some entry := by
  intro World prod raw target witness st img obj link run agrees linkNames source sourceOf call process
    start booted
  have run' := run
  obtain ⟨eR, extra, e1, compiled, extraRun, finished⟩ := run'
  obtain ⟨spc, exported, -⟩ := booted
  obtain ⟨plan, rawMods, names, prepares, projects, rfl⟩ := sourceOf
  rw [LiftSourceNames.canonical_exports] at exported
  obtain ⟨k, mB, mc, mBAt, mcAt, mcAtom, e, eMem, named, arity⟩ := source_export_origin projects exported
  have planProg : plan.prog = st.beam := by
    obtain ⟨plan', prepared, planProg, _⟩ := LiftProgram.lift_program_tables compiled.lifted
    rw [prepares] at prepared
    have e := Result.ok_injective prepared
    injection e with e
    subst e
    exact planProg
  rw [planProg] at mBAt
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
  obtain ⟨row, member, hm, hn, ha⟩ := export_core_row labels compiled.lifted prepares decoded projects linkNames
    (unique prod raw target witness st img run) mBAt mcAt eMem named
  rw [← machCore prod raw target witness st img run] at member
  obtain ⟨x, found⟩ := machImaged prod raw target witness st img run row member
  rw [hm, mcAtom, hn, ha, arity] at found
  exact ⟨x, by rw [agrees.2.2.1]; exact found⟩

end BeamcProofs.Top.BootEntryNarrow
