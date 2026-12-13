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

/-- **An export entry of a projected module is exported.** The projection's export table resolves
the key `(n, a)` of an export entry named `n` with arity `a` to a function PC. -/
theorem projectSource_export_exists {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {source : LiftGuard.SourceProgram} {ctx : Frontend.Context}
    (projected : LiftGuard.projectSource link m literals = some source)
    (context : Frontend.moduleContext link m literals = some ctx)
    {e : beamc_core.beam.ExportEntry} (mem : e ∈ m.exports.val) {n a : Nat}
    (named : Frontend.atomId link m e.fun_atom.val = some n) (arity : e.arity.val = a)
    (notBuiltin : link.builtin ctx.modAtom n a = false) :
    ∃ spc, source.tables.exports ctx.modAtom n a = .function spc := by
  have ctxModule : ctx.module = m := moduleContext_module context
  have ctxLink : ctx.link = link := by
    unfold Frontend.moduleContext at context
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at context
    obtain ⟨_, _, rfl⟩ := context
    rfl
  -- the entry table holds `e`'s key, so the lookup finds some PC
  have found : ∀ entries : List ((Nat × Nat) × Nat), exportEntries ctx = some entries →
      ∃ spc, entries.findSome? (fun (k, pc) => if k = (n, a) then some pc else none) = some spc := by
    intro entries run
    obtain ⟨pc, _, member⟩ := entry_member run (by rw [ctxModule]; exact mem)
      (by rw [ctxLink, ctxModule]; exact named)
    rw [arity] at member
    rcases h : entries.findSome? (fun (k, pc) => if k = (n, a) then some pc else none) with _ | spc
    · exfalso
      have none := List.findSome?_eq_none_iff.mp h _ member
      simp at none
    · exact ⟨spc, h⟩
  cases source with
  | extended tables code =>
    unfold LiftGuard.projectSource at projected
    split at projected
    · cases projected
    unfold extendedModule at projected
    split at projected
    · cases projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨ctx', hctx, rows, _, entries, hentries, _, _, projected⟩ := projected
    rw [context] at hctx
    obtain rfl := Option.some.inj hctx
    split at projected
    · cases projected
    simp only [Option.pure_def, Option.some.injEq] at projected
    obtain ⟨rfl, -⟩ := LiftGuard.SourceProgram.extended.inj projected
    obtain ⟨spc, hspc⟩ := found entries hentries
    refine ⟨spc, ?_⟩
    simp only [LiftGuard.SourceProgram.tables, notBuiltin, Bool.false_eq_true, ite_false, ite_true,
      List.findSome?_toArray, hspc]
  | reference p =>
    unfold LiftGuard.projectSource at projected
    split at projected
    · rename_i original reference
      cases projected
      unfold Frontend.projectModule at reference
      split at reference
      · cases reference
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at reference
      obtain ⟨ctx', hctx, _, _, entries, hentries, _, _, reference⟩ := reference
      rw [context] at hctx
      obtain rfl := Option.some.inj hctx
      split at reference
      · cases reference
      simp only [Option.pure_def, Option.some.injEq] at reference
      subst reference
      obtain ⟨spc, hspc⟩ := found entries hentries
      refine ⟨spc, ?_⟩
      simp only [LiftGuard.SourceProgram.tables, notBuiltin, Bool.false_eq_true, ite_false, ite_true,
        List.findSome?_toArray, hspc]
    · unfold extendedModule at projected
      split at projected
      · cases projected
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
      obtain ⟨_, _, _, _, _, _, _, _, projected⟩ := projected
      split at projected
      · cases projected
      simp only [Option.pure_def, Option.some.injEq] at projected
      cases projected

/-! ### A core export is a source export -/

/-- Distinct `u32` function ids bound the number of functions. -/
private theorem functions_fit {program : BeamcCore.Opt.ssa.SsaProgram}
    (unique : (program.functions.val.map (fun f => f.id.val)).Nodup) : program.functions.val.length ≤ 2 ^ 32 := by
  have within : program.functions.val.map (fun f => f.id.val) ⊆ List.range (2 ^ 32) := by
    intro n member
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (by scalar_tac)
  simpa using (unique.subperm within).length_le

/-- **Where a core export row comes from.** For a program the lifter compiles and the reference
front end projects under a linkage whose names are the core's atom table, a row `(m, n, a, id)` of
the core's export table is an export `e` of a module `k` whose module atom is `m`, named `n` with
arity `a` (`core_export_source` without its `notBuiltin`; EXPORTS-NOT-BUILTIN reads the names). -/
theorem core_export_origin (labels : LabelsUniqueF0) {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {link : Frontend.Linkage}
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (modFit : beam.modules.val.length ≤ 2 ^ 32)
    (linkNames : link.names = core.atom_table.val)
    (unique : (core.functions.val.map (·.id.val)).Nodup)
    {m n a : Nat} {id : BeamcCore.Opt.ssa.FuncId}
    (hid : (Opt.Extracted.CoreToFullSsa.programLink core).exportId m n a = some id) :
    ∃ (k : Nat) (mod : beamc_core.beam.BeamModule) (mc : BeamcCore.Opt.ssa.program.ModCtx),
      beam.modules.val[k]? = some mod ∧ plan.ctx.mods.val[k]? = some mc ∧ mc.mod_atom.val = m ∧
      Frontend.atomId link mod 0 = some m ∧
      ∃ e ∈ mod.exports.val, Frontend.atomId link mod e.fun_atom.val = some n ∧ e.arity.val = a := by
  -- the plan's tables
  obtain ⟨plan', prepared, planProg, functionsRun, atoms, _, ⟨rows, rowsRun, visibleRun⟩, _⟩ :=
    LiftProgram.lift_program_tables lifts
  have planEq : plan' = plan := by
    have h := prepared
    rw [prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  -- the linked export's production row, from an export `e` of module `k`
  obtain ⟨r, key, f, mcA, rowAt, fAt, mcAAt, mcAtom, fAtom, keyLow⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.programLink_export_source_visible rowsRun visibleRun hid
  simp only [BeamcProofs.Ssa.deref_val] at rowAt fAt mcAAt
  obtain ⟨shapedAll, rowsAll⟩ := PrepareExports.prepared_export_rows prepares
  obtain ⟨k, mB, mcB, mBAt, mcBAt, e, eMem, labelAt, idNe, low⟩ := rowsAll (key, id) (List.mem_of_getElem? rowAt)
  obtain ⟨mB', mB'At, sh⟩ := shapedAll k mcB mcBAt
  rw [mBAt] at mB'At
  obtain rfl : mB = mB' := Option.some.inj mB'At
  obtain ⟨j, info, fj, wrap, modEq, shape⟩ := sh e.label.val id labelAt idNe
  -- the row is `id`'s and the module is `k`
  have lenEq := (LiftProgram.lift_program_functions_rows functionsRun).1
  have fit := functions_fit unique
  have jIn := (List.getElem?_eq_some_iff.mp fj).1
  have jEq : j = id.val := by rw [← wrap, Nat.mod_eq_of_lt (by omega)]
  subst jEq
  rw [fAt] at fj
  obtain rfl : f = info := Option.some.inj fj
  have kIn := (List.getElem?_eq_some_iff.mp mBAt).1
  have kv : f.module.val = k := by rw [modEq, Nat.mod_eq_of_lt (by omega)]
  rw [kv, mcBAt] at mcAAt
  obtain rfl : mcB = mcA := Option.some.inj mcAAt
  -- the decoded module and its checks
  have mBAt' : beam.modules.val[k]? = some mB := mBAt
  obtain ⟨bytes, d, decodedRun, rfl⟩ := decoded _ (List.mem_of_getElem? mBAt')
  have valid := Frontend.decode_module_validated decodedRun
  have uniq : ∀ (i j : Usize) (l : U32), beamc_core.beam.validate.label_of d i = ok (some l) →
      beamc_core.beam.validate.label_of d j = ok (some l) → i = j := by
    obtain ⟨_, hc⟩ := Frontend.validate_module_code valid
    obtain ⟨dv, hl, _⟩ := Frontend.check_code_instrs hc
    exact labels d dv hl
  obtain ⟨ins, x, w, ins1, a0, lab, insAt, op, arg1, atomAt, arg2, arityEq, nextAt, arg0, labNum, labV⟩ := shape
  have insAt' : d.code.val[f.info_idx.val]? = some ins := insAt
  have nextAt' : d.code.val[f.info_idx.val + 1]? = some ins1 := nextAt
  -- the label after the `func_info`
  obtain ⟨i1, l1, i1v, lab1⟩ := Frontend.validated_func_info_label valid insAt' op
  obtain ⟨insL, u1, atL, _, argL, l1Eq⟩ := label_of_some lab1
  rw [i1v, nextAt'] at atL
  obtain rfl : ins1 = insL := Option.some.inj atL
  rw [arg0] at argL
  obtain rfl : a0 = .Unsigned u1 := Option.some.inj argL
  have labEq : lab = l1 := by
    rw [l1Eq]
    simp only [BeamcCore.Lift.ssa.program.label_num] at labNum
    exact (Result.ok_injective labNum).symm
  -- the export's `func_info` is this one
  obtain ⟨i, ins', nn, j1, l2, at', _, argN, j1v, lab2, l2v, arityE, nameE⟩ :=
    Frontend.validated_export_entry valid uniq eMem
  have l2l1 : l2 = l1 := UScalar.eq_of_val_eq (by rw [l2v, ← labEq, labV])
  subst l2l1
  have j1i1 : j1 = i1 := uniq _ _ _ lab2 lab1
  subst j1i1
  have iIdx : i.val = f.info_idx.val := by omega
  rw [iIdx, insAt'] at at'
  obtain rfl : ins = ins' := Option.some.inj at'
  -- arity
  have aEq : a = e.arity.val := by
    rw [← keyLow, UScalar.cast_val_eq, low]
    exact Nat.mod_eq_of_lt e.arity.hBounds
  -- name
  have named : Frontend.atomId link (stripReflection d) e.fun_atom.val = some n := by
    have linked := atomMap_linked_of lifts prepares linkNames mBAt' mcBAt atomAt
    rw [← fAtom]
    unfold Frontend.atomId at linked ⊢
    change d.atoms.val[e.fun_atom.val]?.bind _ = _
    change d.atoms.val[x.val]?.bind _ = _ at linked
    rw [← nameE x arg1]
    exact linked
  -- the module atom
  have first := NarrowFacts.prepared_mod_atoms prepares mcB (List.mem_of_getElem? mcBAt)
  have ha := atomMap_linked_of lifts prepares linkNames mBAt' mcBAt first
  exact ⟨k, _, mcB, mBAt', mcBAt, mcAtom, by rw [← mcAtom]; exact ha, e, eMem, named, aEq.symm⟩

/-- **A core export row is exported by the source.** For a program the lifter compiles and the
reference front end projects under a linkage whose names are the core's atom table, a row
`(m, n, a, id)` of the core's export table names an export of the canonical source. -/
theorem core_export_source (labels : LabelsUniqueF0) {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {link : Frontend.Linkage} {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (projects : LiftSourceNames.projectModules link plan (moduleLiterals link beam.modules.val) =
      some (raw, names))
    (linkNames : link.names = core.atom_table.val)
    (unique : (core.functions.val.map (·.id.val)).Nodup)
    {m n a : Nat} {id : BeamcCore.Opt.ssa.FuncId}
    (hid : (Opt.Extracted.CoreToFullSsa.programLink core).exportId m n a = some id)
    (notBuiltin : link.builtin m n a = false) :
    ∃ spc, (LiftSourceNames.canonicalModules names raw).tables.exports m n a = .function spc := by
  obtain ⟨plan', prepared, planProg, -⟩ := LiftProgram.lift_program_tables lifts
  have planEq : plan' = plan := by
    have h := prepared
    rw [prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  have modFit := modules_fit projects
  rw [planProg] at modFit
  obtain ⟨k, mB, mcB, mBAt', mcBAt, mcAtom, -, e, eMem, named, aEq⟩ :=
    core_export_origin labels lifts prepares decoded modFit linkNames unique hid
  have kIn := (List.getElem?_eq_some_iff.mp mBAt').1
  -- the source module, its context and its export table
  obtain ⟨⟨atom, src, entries⟩, prep⟩ := prepared_of_projects projects (by rw [planProg]; exact kIn)
  unfold LiftSourceNames.preparedModule at prep
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prep
  obtain ⟨m', hm, mc', hmc, atom', ha, prep⟩ := prep
  rw [planProg, mBAt'] at hm
  obtain rfl := Option.some.inj hm
  rw [mcBAt] at hmc
  obtain rfl := Option.some.inj hmc
  split at prep
  · cases prep
  rename_i named0
  simp only [ne_eq, Decidable.not_not] at named0
  subst named0
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prep
  obtain ⟨src', srcProjected, prep⟩ := prep
  split at prep
  · rename_i nodup
    obtain ⟨-, rawExports, -, -⟩ := LiftSourceNames.project_module_at projects
      (by rw [planProg]; exact mBAt') mcBAt ha srcProjected nodup.1 nodup.2
    obtain ⟨ctx, ctxRun, ctxAtom⟩ : ∃ ctx : Frontend.Context, Frontend.moduleContext link
        mB (moduleLiterals link beam.modules.val k) = some ctx ∧
        ctx.modAtom = mcB.mod_atom.val := by
      unfold Frontend.moduleContext
      rw [ha]
      exact ⟨_, rfl, rfl⟩
    obtain ⟨spc, exported⟩ := projectSource_export_exists srcProjected ctxRun eMem named aEq
      (by rw [ctxAtom, mcAtom]; exact notBuiltin)
    refine ⟨spc, ?_⟩
    rw [LiftSourceNames.canonical_exports, ← mcAtom, rawExports, ← ctxAtom]
    exact exported
  · cases prep

/-! ### The narrow statement -/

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

/-- **BOOT-LABELS-UNIQUE (E1, #1380).** A module `check_labels` accepts defines each label once
(`Frontend.check_labels_label_of_unique`). -/
theorem labelsUniqueF0 : LabelsUniqueF0 :=
  fun _ _ checked _ _ _ hi hj => Frontend.check_labels_label_of_unique checked hi hj

/-- **Named input (Front C, G3b `UniqueIds`, here on the certified run).** The core's functions have
distinct ids. -/
def CoreIdsUnique : Prop :=
  ∀ (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
    CertifiedRun prod raw target witness st img → (st.core.functions.val.map (·.id.val)).Nodup

/-- A row of an export table is found by the first-match lookup (possibly at an earlier row). -/
private theorem exportId_of_row {core : BeamcCore.Opt.ssa.SsaProgram}
    {row : Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId} (member : row ∈ core.exports.val)
    {m n a : Nat} (hm : row.1.val = m) (hn : row.2.1.val = n) (ha : row.2.2.1.val = a) :
    ∃ id, (Opt.Extracted.CoreToFullSsa.programLink core).exportId m n a = some id := by
  rw [Opt.Extracted.CoreToFullSsa.programLink_exportId]
  rcases h : core.exports.val.findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with _ | id
  · exfalso
    have none := List.findSome?_eq_none_iff.mp h _ member
    obtain ⟨r1, r2, r3, r4⟩ := row
    simp only at hm hn ha none
    simp [hm, hn, ha] at none
  · exact ⟨id, h⟩

/-- The modules of a certified run are decoded `.beam` modules (`CompileSpec.decoded`). -/
theorem decoded_of_compiled {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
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
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core))
    {m n a : Nat} {id : ssa.FuncId}
    (hid : (Opt.Extracted.CoreToFullSsa.programLink core).exportId m n a = some id) :
    ∃ q ∈ core.exports.val, q.1.val = m ∧ q.2.1.val = n ∧ q.2.2.1.val = a ∧
      ¬ LiftVisibleExports.Shadowed (alloc.vec.Vec.deref core.atom_table) q := by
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
      CertifiedRun prod raw target witness st img →
      link.names = st.core.atom_table.val →
      LiftVisibleExports.BifFirstExactN link link.names →
      ∀ m n a id, (Opt.Extracted.CoreToFullSsa.programLink st.core).exportId m n a = some id →
        link.builtin m n a = false := by
  intro prod raw target witness st img link run linkNames exact m n a id hid
  have unique := unique prod raw target witness st img run
  obtain ⟨eR, extra, e1, compiled, -, -⟩ := run
  obtain ⟨plan, prepares, -⟩ := LiftProgram.lift_program_tables compiled.lifted
  have modFit : st.beam.modules.val.length ≤ 2 ^ 32 := by
    have := Narrow.CompileSpec.modulesFit compiled; omega
  obtain ⟨k, mod, mc, modAt, mcAt, mcAtom, named0, e, eMem, named, arity⟩ :=
    core_export_origin labelsUniqueF0 compiled.lifted prepares (decoded_of_compiled compiled) modFit linkNames
      unique hid
  obtain ⟨q, -, hm, hn, ha, notShadowed⟩ := exportId_not_shadowed compiled.lifted hid
  cases builtin : link.builtin m n a
  · rfl
  exfalso
  obtain ⟨⟨dm, df, ua, ⟨sm, sf, uaEq, smAt, sfAt, dmRun, dfRun⟩, first⟩, -⟩ := (exact m n a).1 builtin
  -- the names at `m` / `n` are the module's own atoms
  obtain ⟨mText, mLocal, mGlobal⟩ := Frontend.atomId_resolves named0
  obtain ⟨fText, fLocal, fGlobal⟩ := Frontend.atomId_resolves named
  rw [smAt, Option.some.injEq] at mGlobal
  rw [sfAt, Option.some.injEq] at fGlobal
  subst mGlobal fGlobal
  have uaE : ua = e.arity := UScalar.eq_of_val_eq (by rw [uaEq, arity])
  subst uaE
  rcases first with resolves | override
  · apply notShadowed
    refine ⟨sm, sf, dm, df, ?_, ?_, dmRun, dfRun, ?_⟩
    · rw [BeamcProofs.Ssa.deref_val, ← linkNames, hm]; exact smAt
    · rw [BeamcProofs.Ssa.deref_val, ← linkNames, hn]; exact sfAt
    · have : q.2.2.1 = e.arity := UScalar.eq_of_val_eq (by rw [ha, arity])
      rw [this]; exact resolves
  · have narrow := compiled.narrow
    rw [certified_certifiedMode] at narrow
    have noOverride := NarrowFacts.noOverrideExport_of_check narrow mod (List.mem_of_getElem? modAt)
      e eMem sm sf dm df mLocal fLocal dmRun dfRun
    rw [override] at noOverride
    cases Result.ok_injective noOverride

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
      -- The runtime's builtins are exactly the BIF-first table (the headline's `LoadsImage.bifTable`,
      -- R-RT-BIFTABLE); with it a name the program exports is not a builtin (`exportsNotBuiltin_narrow`).
      LiftVisibleExports.BifFirstExactN model.link model.link.names →
      ∀ source, SourceProgramOf model.link st.beam source →
        ∀ call process native, model.boot obj call process native →
          ∃ start, SourceBoot source call process start := by
  intro World isa model prod raw target witness st img obj run agrees bootAtEntries linkNames
    bifTable source sourceOf call process native booted
  have exportsNotBuiltin := exportsNotBuiltin_narrow unique prod raw target witness st img
    model.link run linkNames bifTable
  obtain ⟨_, entry, found⟩ := bootAtEntries call process native booted
  have imgFound : img.entries call.modAtom call.funAtom call.args.length = some entry := by
    rw [← agrees.2.2.1]; exact found
  obtain ⟨row, member, hm, hn, ha⟩ := entriesExported prod raw target witness st img run _ _ _ _ imgFound
  rw [machCoreExports prod raw target witness st img run] at member
  obtain ⟨id, hid⟩ := exportId_of_row member hm hn ha
  obtain ⟨eR, extra, e1, compiled, _, _⟩ := run
  obtain ⟨plan, rawMods, names, prepares, projects, rfl⟩ := sourceOf
  have decoded := decoded_of_compiled compiled
  obtain ⟨spc, exported⟩ := core_export_source labelsUniqueF0 compiled.lifted prepares decoded projects linkNames
    (unique prod raw target witness st img ⟨eR, extra, e1, compiled, by assumption, by assumption⟩) hid
    (exportsNotBuiltin _ _ _ _ hid)
  exact ⟨_, spc, exported, rfl⟩

end BeamcProofs.Top.BootExportNarrow
