import BeamcProofs.Top.BootExportNarrow
import BeamcProofs.Sim.BeamToSsa.LiftFunctionCount
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports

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
`(m, n, a)`. Instruction selection keeps the core's export table (`machCoreExports`), and the
encoder writes an entry for every export of the selected program (`machExportsImaged`, from #1397's
`finish_checked_exports`, the counterpart of BOOT-EXPORT's `entriesExported`).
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

/-- **`CoreIdsUnique` discharged** (`BOOT-CORE-IDS-UNIQUE`, from #1407's fail-closed
`check_function_count`): the core of a certified run is the lifter's output, whose function ids are
distinct (`LiftFunctionCount.lift_program_ids_nodup`). -/
theorem coreIdsUnique : CoreIdsUnique := by
  intro _ _ _ _ _ _ bm _ run
  obtain ⟨_, _, _, compiled, _, _⟩ := run
  exact LiftFunctionCount.lift_program_ids_nodup compiled.lifted

/-- **`EXPORTS-VISIBLE` (C2; proved below, `sourceExportsVisible`; counterpart of BOOT-EXPORT's `exportsNotBuiltin_narrow`).**
A name the source program of a certified run exports as one of its functions is kept by the
lifter's `visible_exports`: no core row with that module, function and arity is shadowed by the
compiler's BIF-first predicate. Derivation fixed: the source tables resolve a builtin before the
module's own export (builtin-first, both branches after #1411), so the name is not
`link.builtin`; for a linkage named by the core's atom table, `OtpBifTable` (R-RT-BIFTABLE) turns a shadowed non-`erlang:apply` row into
`link.builtin = true`, and `NarrowFacts.noErlang_of_narrow` (#1414) rules out the `erlang` module. -/
def SourceExportsVisible : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
    (link : Frontend.Linkage),
    ∀ (bm : Std.U64) [CertMode bm], CertifiedRun prod raw target witness st img bm →
    link.names = st.core.atom_table.val →
    LiftVisibleExports.OtpBifTable link (alloc.vec.Vec.deref st.core.atom_table) →
    ∀ source, SourceProgramOf link st.beam source →
      ∀ m n a spc, source.tables.exports m n a = .function spc →
        ∀ q : LiftVisibleExports.Row, q.1.val = m → q.2.1.val = n → q.2.2.1.val = a →
          ¬ LiftVisibleExports.Shadowed (alloc.vec.Vec.deref st.core.atom_table) q

/-- **`EXPORTS-VISIBLE`** on the certified build. -/
theorem sourceExportsVisible : SourceExportsVisible := by
  intro prod raw target witness st img link bm _ run linkNames bifTable source sourceOf m n a spc
    exported q hm hn ha shadowed
  obtain ⟨eR, extra, e1, compiled, -, -⟩ := run
  obtain ⟨plan, rawMods, names, prepares, projects, rfl⟩ := sourceOf
  rw [LiftSourceNames.canonical_exports] at exported
  obtain ⟨notBuiltin, k, mod, mc, modAt, -, mcAtom, named⟩ :=
    source_export_not_builtin projects exported
  have planProg : plan.prog = st.beam := by
    obtain ⟨plan', prepared, planProg, _⟩ := LiftProgram.lift_program_tables compiled.lifted
    rw [prepares] at prepared
    have e := Result.ok_injective prepared
    injection e with e
    subst e
    exact planProg
  rw [planProg] at modAt
  by_cases app : LiftVisibleExports.ApplyName (alloc.vec.Vec.deref st.core.atom_table) q
  · obtain ⟨erlang, -, -⟩ := app
    obtain ⟨text, localAtom, globalAtom⟩ := Frontend.atomId_resolves named
    rw [linkNames, ← hm] at globalAtom
    simp only [BeamcProofs.Ssa.deref_val] at erlang
    rw [globalAtom, Option.some.injEq] at erlang
    subst erlang
    exact Narrow.CompileSpec.noErlangModule compiled mod (List.mem_of_getElem? modAt) localAtom
  · have builtin := bifTable q shadowed app
    rw [hm, hn, ha, notBuiltin] at builtin
    cases builtin

/-- Every export row of the selected machine program has an entry in the image's export table,
keyed by the core atom ids the row carries (`machExportsImaged`; counterpart of BOOT-EXPORT's
`EntriesExported`). -/
def MachExportsImaged : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm], CertifiedRun prod raw target witness st img bm →
    ∀ row ∈ st.mach.exports.val, ∃ x, img.entries row.1.val row.2.1.val row.2.2.1.val = some x

/-- **`MachExportsImaged` (IMAGE-EXPORTS-AGREE, #1397).** `finish_checked` returned the image only
after `check_exports` matched its export table with `mach.exports` (`finish_checked_exports`). -/
theorem machExportsImaged : MachExportsImaged := by
  intro prod raw target witness st img bm _ run row member
  obtain ⟨eR, extra, e1, -, -, out, finished, rfl, -⟩ := run
  exact Option.isSome_iff_exists.mp
    ((BeamcProofs.Top.finish_checked_exports prod.ends eR e1 st.mach target _ out finished).1 row member)

/-- **Narrow BOOT-ENTRY.** Every export of the source program of a certified run has an entry in
the loaded object's export table: the `exportsEntered` field of `OpenObligations`
(`Top/Obligations.lean`), on the certified build. -/
theorem exportsEntered_narrow :
    ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
      (link : Frontend.Linkage),
      ∀ (bm : Std.U64) [CertMode bm], CertifiedRun prod raw target witness st img bm →
      DriverAgrees obj img →
      link.names = st.core.atom_table.val →
      -- the runtime's builtins are exactly the BIF-first table (the headline's `LoadsImage.bifTable`)
      LiftVisibleExports.BifFirstExactN link link.names →
      ∀ source, SourceProgramOf link st.beam source →
        ∀ call (process : Process World) (start : State World), SourceBoot source call process start →
          ∃ entry, obj.entries call.modAtom call.funAtom call.args.length = some entry := by
  intro World prod raw target witness st img obj link bm _ run agrees linkNames exactTable source sourceOf call
    process start booted
  have bifTable : LiftVisibleExports.OtpBifTable link (alloc.vec.Vec.deref st.core.atom_table) := by
    apply LiftVisibleExports.otpBifTable_of_n
    rw [BeamcProofs.Ssa.deref_val, ← linkNames]
    exact LiftVisibleExports.otpBifTableN_of_exact exactTable
  have run' := run
  obtain ⟨eR, extra, e1, compiled, extraRun, finished⟩ := run'
  obtain ⟨spc, exported, -⟩ := booted
  have shown := sourceExportsVisible prod raw target witness st img link bm run linkNames bifTable source sourceOf _ _ _ _
    exported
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
  have decoded := decoded_of_compiled compiled
  obtain ⟨row, member, hm, hn, ha⟩ := export_core_row labelsUniqueF0 compiled.lifted prepares decoded projects linkNames
    (coreIdsUnique prod raw target witness st img bm run) mBAt mcAt eMem named
    (fun q h1 h2 h3 => shown q (h1.trans mcAtom) h2 (h3.trans arity))
  rw [← machCoreExports prod raw target witness st img bm run] at member
  obtain ⟨x, found⟩ := machExportsImaged prod raw target witness st img bm run row member
  rw [hm, mcAtom, hn, ha, arity] at found
  exact ⟨x, by rw [agrees.2.2.1]; exact found⟩

end BeamcProofs.Top.BootEntryNarrow
