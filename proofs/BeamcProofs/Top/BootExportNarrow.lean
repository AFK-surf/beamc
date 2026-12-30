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
import BeamcProofs.Top.NarrowFacts
import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Top.LiftHopF0ExportEntry
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
import BeamcProofs.Top.OrchExports
import BeamcProofs.Frontend.LabelsUnique
import BeamcProofs.Top.ExportOrigin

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

/-! ### The narrow statement -/

/-- An entry of the image is an export of the selected machine program (`entriesExported`). -/
def EntriesExported : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm], CertifiedRun prod raw target witness st img bm →
    ∀ m f a x, img.entries m f a = some x →
      ∃ row ∈ st.mach.exports.val, row.1.val = m ∧ row.2.1.val = f ∧ row.2.2.1.val = a

/-- Instruction selection keeps the core's export table (`machCoreExports`). -/
def MachCoreExports : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm], CertifiedRun prod raw target witness st img bm → st.mach.exports.val = st.core.exports.val

/-- **`EntriesExported` (IMAGE-EXPORTS-AGREE, #1397).** `finish_checked` returned the image only
after `check_exports` matched its export table with `mach.exports` (`finish_checked_exports`). -/
theorem entriesExported : EntriesExported := by
  intro prod raw target witness st img bm _ run m f a x found
  obtain ⟨eR, extra, e1, -, -, out, finished, rfl, -⟩ := run
  obtain ⟨row, member, key⟩ :=
    (BeamcProofs.Top.finish_checked_exports prod.ends eR e1 st.mach target _ out finished).2 m f a x found
  simp only [Prod.mk.injEq] at key
  exact ⟨row, member, key.1, key.2.1, key.2.2⟩

/-- **`MachCoreExports`.** The orchestration compares the selected program's export table with the
core's, fail closed (`same_exports`), and `CompileSpec.exports` records it. -/
theorem machCoreExports : MachCoreExports := by
  intro prod raw target witness st img bm _ run
  obtain ⟨_, _, _, spec, -, -⟩ := run
  exact spec.exports

/-- **Named input (Front C, G3b `UniqueIds`, here on the certified run).** The core's functions have
distinct ids. -/
def CoreIdsUnique : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    ∀ (bm : Std.U64) [CertMode bm], CertifiedRun prod raw target witness st img bm → (st.core.functions.val.map (·.id.val)).Nodup

/-- The modules of a certified run are decoded `.beam` modules (`CompileSpec.decoded`). -/
theorem decoded_of_compiled {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, ∃ bytes d,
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

/-- A row the core's export table selects is not shadowed: the table is `visible_exports`'s. -/
theorem exportId_not_shadowed {beam : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    {m n a : Nat} {id : ssa.FuncId}
    (hid : (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id) :
    ∃ q ∈ core.exports.val, q.1.val = m ∧ q.2.1.val = n ∧ q.2.2.1.val = a ∧
      ¬ LiftVisibleExports.ShadowedAt mode (alloc.vec.Vec.deref core.atom_table) q := by
  obtain ⟨plan, -, -, -, atoms, -, ⟨rows, -, visibleRun⟩, -⟩ :=
    LiftProgram.lift_program_tables lifts
  rw [Opt.Extracted.CoreToFullSsa.programLink_exportId] at hid
  obtain ⟨⟨mA, fA, ar, fid⟩, member, selected⟩ := List.exists_of_findSome?_eq_some hid
  change (if mA.val = m ∧ fA.val = n ∧ ar.val = a then some fid else none) = some id at selected
  split at selected
  · rename_i requested
    obtain ⟨hm, hn, ha⟩ := requested
    refine ⟨_, member, hm, hn, ha, ?_⟩
    have kept := LiftVisibleExports.visible_exports_filter visibleRun
    rw [kept] at member
    have := (List.mem_filter.mp member).2
    rw [atoms]
    simpa using this
  · cases selected

/-- **`EXPORTS-NOT-BUILTIN`** on the certified build (formerly `bootExported_narrow`'s named hypothesis 4), for a
linkage named by the core's atom table whose builtins are exactly the BIF-first table (the
headline's `LoadsImage.bifTable`). -/
theorem exportsNotBuiltin_narrow (unique : CoreIdsUnique) :
    ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
      (link : Frontend.Linkage),
      ∀ (bm : Std.U64) [CertMode bm], CertifiedRun prod raw target witness st img bm →
      link.names = st.core.atom_table.val →
      LiftVisibleExports.BifFirstExactN link link.names →
      ∀ m n a id, (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) st.core).exportId m n a = some id →
        link.builtin m n a = false := by
  intro prod raw target witness st img link bm _ run linkNames exact m n a id hid
  have unique := unique prod raw target witness st img bm run
  obtain ⟨eR, extra, e1, compiled, -, -⟩ := run
  obtain ⟨plan, prepares, -⟩ := LiftProgram.lift_program_tables compiled.lifted
  have modFit : st.beam.modules.val.length ≤ 2 ^ 32 := by
    have := Narrow.CompileSpec.modulesFit compiled; omega
  obtain ⟨k, mod, mc, modAt, mcAt, mcAtom, named0, e, eMem, named, arity⟩ :=
    core_export_origin labelsUniqueF0 compiled.lifted prepares (decoded_of_compiled compiled) modFit linkNames
      unique hid
  obtain ⟨q, -, hm, hn, ha, notShadowed⟩ := exportId_not_shadowed compiled.liftedCertified hid
  cases builtin : link.builtin m n a
  · rfl
  exfalso
  obtain ⟨⟨dm, df, ua, ⟨sm, sf, uaEq, smAt, sfAt, dmRun, dfRun⟩, first⟩, -, notBoot⟩ := (exact m n a).1 builtin
  -- the names at `m` / `n` are the module's own atoms
  obtain ⟨mText, mLocal, mGlobal⟩ := Frontend.atomId_resolves named0
  obtain ⟨fText, fLocal, fGlobal⟩ := Frontend.atomId_resolves named
  rw [smAt, Option.some.injEq] at mGlobal
  rw [sfAt, Option.some.injEq] at fGlobal
  subst mGlobal fGlobal
  have uaE : ua = e.arity := UScalar.eq_of_val_eq (by rw [uaEq, arity])
  subst uaE
  -- a BIF-first name is shadowed; so is an override the narrow check lets the module export
  -- (`override_unshadowed` false: an `is_override_shadowed` name, or an OTP boot export-first one)
  apply notShadowed
  refine ⟨sm, sf, dm, df, ?_, ?_, dmRun, dfRun, ?_⟩
  · rw [BeamcProofs.Ssa.deref_val, ← linkNames, hm]; exact smAt
  · rw [BeamcProofs.Ssa.deref_val, ← linkNames, hn]; exact sfAt
  · have : q.2.2.1 = e.arity := UScalar.eq_of_val_eq (by rw [ha, arity])
    rw [this]
    rcases first with resolves | override
    · exact LiftExportShadowed.export_shadowed_mode_of_shadowed
        (LiftExportShadowed.export_shadowed_of_resolves resolves)
    · have narrow := compiled.narrow
      rw [(CertMode.certified (mode := bm))] at narrow
      -- an OTP boot export-first name stays exported, and the linkage reads it as no builtin
      rcases LiftExportShadowed.override_shadowed_of_unshadowed_false
          (NarrowFacts.noOverrideExport_of_check narrow mod (List.mem_of_getElem? modAt)
            e eMem sm sf dm df mLocal fLocal dmRun dfRun) override with shadowed | boot
      · exact shadowed
      · exact (notBoot ⟨dm, df, e.arity, ⟨sm, sf, uaEq, smAt, sfAt, dmRun, dfRun⟩, boot⟩).elim

/-- **Narrow BOOT-EXPORT (source side).** A process the loader boots from a certified object at an
exported entry starts the source's exported function of that name and arity. -/
theorem bootExported_narrow (unique : CoreIdsUnique) :
    ∀ (World : Type) (isa : Spec.Mach.LTS) (model : NativeModel isa.St World) (prod : Production)
      (raw : List (Slice Std.U8)) (target : Target) (witness : BeamcCore.Opt.witness.ProgramWitness)
      (st : Stages) (img obj : Image),
      ∀ (bm : Std.U64) [CertMode bm], CertifiedRun prod raw target witness st img bm →
      DriverAgrees obj img →
      (∀ call process native, model.boot obj call process native →
        call.args.length ≤ maxEntryArgs ∧
          ∃ e, obj.entries call.modAtom call.funAtom call.args.length = some e) →
      model.link.names = st.core.atom_table.val →
      -- The runtime's builtins are exactly the BIF-first table (the headline's `LoadsImage.bifTable`,
      -- R-RT-BIFTABLE); with it a name the program exports is not a builtin (`exportsNotBuiltin_narrow`).
      LiftVisibleExports.BifFirstExactN model.link model.link.names →
      ∀ source, SourceProgramOf model.link st.beam source →
        ∀ call process native, model.boot obj call process native →
          ∃ start, SourceBoot source call process start := by
  intro World isa model prod raw target witness st img obj bm _ run agrees bootAtEntries linkNames
    bifTable source sourceOf call process native booted
  have exportsNotBuiltin := exportsNotBuiltin_narrow unique prod raw target witness st img
    model.link bm run linkNames bifTable
  obtain ⟨_, entry, found⟩ := bootAtEntries call process native booted
  have imgFound : img.entries call.modAtom call.funAtom call.args.length = some entry := by
    rw [← agrees.2.2.1]; exact found
  obtain ⟨row, member, hm, hn, ha⟩ := entriesExported prod raw target witness st img bm run _ _ _ _ imgFound
  rw [machCoreExports prod raw target witness st img bm run] at member
  obtain ⟨id, hid⟩ := exportId_of_row member hm hn ha
  obtain ⟨eR, extra, e1, compiled, _, _⟩ := run
  obtain ⟨plan, rawMods, names, prepares, projects, rfl⟩ := sourceOf
  have decoded := decoded_of_compiled compiled
  obtain ⟨spc, exported⟩ := core_export_source labelsUniqueF0 compiled.liftedCertified prepares decoded projects linkNames
    (unique prod raw target witness st img bm ⟨eR, extra, e1, compiled, by assumption, by assumption⟩) hid
    (exportsNotBuiltin _ _ _ _ hid)
  exact ⟨_, spc, exported, rfl⟩

end BeamcProofs.Top.BootExportNarrow
