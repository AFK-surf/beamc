import BeamcProofs.Top.NarrowFacts
import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Top.LiftHopF0ExportEntry
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
import BeamcProofs.Sim.BeamToSsa.LiftFunctionCount
import BeamcProofs.Frontend.LabelsUnique
import BeamcProofs.Sim.BeamToSsa.LiftBifSearch

/-!
**Export origins (cut out of `BootExportNarrow` / `BootEntryNarrow` along the `Top.General`
dependency boundary).** The source/core export correspondences of the narrow boot, which do not
depend on the general top statement: a core export row comes from a module export (`core_export_origin`) and is a source export (`core_export_source`), a
source export names an export entry of its module (`source_export_origin`), and that entry is a
core export row (`export_core_row`), found by the first-match lookup (`exportId_of_row`), and is not a builtin (`source_export_not_builtin`); and #1393's `labelsUniqueF0`, here so that
`LiftHopF0Closed` reaches it without the `Top.General` import cycle. Moved unchanged; `BootExportNarrow` and `BootEntryNarrow` import this file.
-/

namespace BeamcProofs.Top.BootExportNarrow

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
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
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (modFit : beam.modules.val.length ≤ 2 ^ 32)
    (linkNames : link.names = core.atom_table.val)
    (unique : (core.functions.val.map (·.id.val)).Nodup)
    {m n a : Nat} {id : BeamcCore.Opt.ssa.FuncId}
    (hid : (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id) :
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

/-- `LiftSourceNames.bifShadowed` is the lifter's `ShadowedN` (one predicate, `export_shadowed`). -/
theorem shadowedN_of_bifShadowed {link : Frontend.Linkage} {m f a : Nat}
    (h : LiftSourceNames.bifShadowed link m f a = true) :
    LiftVisibleExports.ShadowedN link.names m f a := by
  unfold LiftSourceNames.bifShadowed at h
  split at h
  · rename_i sm sf hm hf
    split at h
    · rename_i ha
      dsimp only at h
      split at h
      · rename_i b hr
        subst h
        have r := Result.match.isOk.mp hr
        obtain ⟨dm, hdm, r⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp r
        obtain ⟨df, hdf, r⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp r
        exact ⟨dm, df, _, ⟨sm, sf, UScalar.ofNatCore_val_eq .., hm, hf, hdm, hdf⟩, r⟩
      · cases h
    · cases h
  · cases h

theorem bifShadowed_of_shadowedN {link : Frontend.Linkage} {m f a : Nat}
    (h : LiftVisibleExports.ShadowedN link.names m f a) :
    LiftSourceNames.bifShadowed link m f a = true := by
  obtain ⟨dm, df, ua, ⟨sm, sf, uaVal, hm, hf, hdm, hdf⟩, hb⟩ := h
  have ha : a < 2 ^ UScalarTy.U32.numBits := by rw [← uaVal]; exact ua.hBounds
  have e : UScalar.ofNatCore (ty := .U32) a ha = ua :=
    UScalar.eq_of_val_eq (by rw [UScalar.ofNatCore_val_eq, uaVal])
  unfold LiftSourceNames.bifShadowed
  simp only [hm, hf, dif_pos ha, e, hdm, hdf, bind_ok, hb, Result.match.ok]

/-- **The lifter's export table holds no shadowed row** (`visible_exports`). -/
theorem core_exports_not_shadowed {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core)) :
    ∀ q ∈ core.exports.val,
      ¬ LiftVisibleExports.ShadowedAt mode (alloc.vec.Vec.deref core.atom_table) q := by
  obtain ⟨plan, -, -, -, hatoms, -, ⟨rows, -, hvis⟩, -⟩ := LiftProgram.lift_program_tables lifts
  have filt := LiftVisibleExports.visible_exports_filter hvis
  intro q member
  rw [filt] at member
  have hn := (List.mem_filter.mp member).2
  rw [hatoms]
  simpa using hn

/-- **A core export is not BIF first on the source side**: its row survived `visible_exports`, so
`LiftSourceNames.bifShadowed` (the same predicate over the link's names, the core's atom table)
rejects it. -/
theorem core_export_not_bifShadowed {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} {link : Frontend.Linkage}
    (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam BeamcCore.Lift.build_mode.CERTIFIED_BUILD =
      ok (.Ok core))
    (linkNames : link.names = core.atom_table.val)
    {m n a : Nat} {id : BeamcCore.Opt.ssa.FuncId}
    (hid : (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id) :
    LiftSourceNames.bifShadowed link m n a = false := by
  cases hb : LiftSourceNames.bifShadowed link m n a with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨dm, df, ua, ⟨sm, sf, uaVal, hm, hf, hdm, hdf⟩, hr⟩ := shadowedN_of_bifShadowed hb
    rw [Opt.Extracted.CoreToFullSsa.programLink_exportId] at hid
    obtain ⟨⟨mm, ff, aa, fid⟩, member, sel⟩ := List.exists_of_findSome?_eq_some hid
    change (if mm.val = m ∧ ff.val = n ∧ aa.val = a then some fid else none) = some id at sel
    split at sel
    · rename_i req
      obtain ⟨e1, e2, e3⟩ := req
      apply core_exports_not_shadowed lifts _ member
      have aaEq : aa = ua := UScalar.eq_of_val_eq (by rw [e3, uaVal])
      refine ⟨sm, sf, dm, df, ?_, ?_, hdm, hdf, ?_⟩
      · rw [BeamcProofs.Ssa.deref_val, ← linkNames, e1]; exact hm
      · rw [BeamcProofs.Ssa.deref_val, ← linkNames, e2]; exact hf
      · rw [aaEq]; exact hr
    · cases sel

/-- **A core export row is exported by the source.** For a program the lifter compiles and the
reference front end projects under a linkage whose names are the core's atom table, a row
`(m, n, a, id)` of the core's export table names an export of the canonical source. -/
theorem core_export_source (labels : LabelsUniqueF0) {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {link : Frontend.Linkage} {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam BeamcCore.Lift.build_mode.CERTIFIED_BUILD =
      ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (projects : LiftSourceNames.projectModules link plan (moduleLiterals link beam.modules.val) =
      some (raw, names))
    (linkNames : link.names = core.atom_table.val)
    (unique : (core.functions.val.map (·.id.val)).Nodup)
    {m n a : Nat} {id : BeamcCore.Opt.ssa.FuncId}
    (hid : (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id)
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
    have notShadowed : LiftSourceNames.bifShadowed link mcB.mod_atom.val n a = false := by
      rw [mcAtom]; exact core_export_not_bifShadowed lifts linkNames hid
    rw [LiftSourceNames.canonical_exports, ← mcAtom, rawExports, notShadowed]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ctxAtom]
    exact exported
  · cases prep

/-- A row of an export table is found by the first-match lookup (possibly at an earlier row). -/
theorem exportId_of_row {core : BeamcCore.Opt.ssa.SsaProgram}
    {row : Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId} (member : row ∈ core.exports.val)
    {m n a : Nat} (hm : row.1.val = m) (hn : row.2.1.val = n) (ha : row.2.2.1.val = a) :
    ∃ id, (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id := by
  rw [Opt.Extracted.CoreToFullSsa.programLink_exportId]
  rcases h : core.exports.val.findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with _ | id
  · exfalso
    have none := List.findSome?_eq_none_iff.mp h _ member
    obtain ⟨r1, r2, r3, r4⟩ := row
    simp only at hm hn ha none
    simp [hm, hn, ha] at none
  · exact ⟨id, h⟩

/-- **BOOT-LABELS-UNIQUE (E1, #1380).** A module `check_labels` accepts defines each label once
(`Frontend.check_labels_label_of_unique`). -/
theorem labelsUniqueF0 : LabelsUniqueF0 :=
  fun _ _ checked _ _ _ hi hj => Frontend.check_labels_label_of_unique checked hi hj

end BeamcProofs.Top.BootExportNarrow

namespace BeamcProofs.Top.BootEntryNarrow

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcCore.Lift
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.BootExportNarrow
open BeamcProofs.Top.PrepareExports
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Ssa (bind_eq_ok push_ok vidx_ok sidx_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_loop flow)
open private extendedModule from BeamcProofs.Sim.BeamToSsa.LiftGuard
open private exportEntries from BeamcProofs.Frontend.DecodeToFullBeam

/-! ### A source export is an export entry of its module -/

private theorem mapM_origin {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {y : β} (mem : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  have paired := List.mapM_eq_some_iff_forall₂.mp h
  clear h
  induction paired with
  | nil => cases mem
  | cons hxy _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, mx, fx⟩ := ih later
      exact ⟨x, List.mem_cons_of_mem _ mx, fx⟩

private theorem found_member {entries : List ((Nat × Nat) × Nat)} {key : Nat × Nat} {pc : Nat}
    (h : entries.findSome? (fun (k, pc) => if k = key then some pc else none) = some pc) :
    (key, pc) ∈ entries := by
  obtain ⟨⟨k, pc'⟩, mem, fx⟩ := List.exists_of_findSome?_eq_some h
  simp only at fx
  split at fx
  · rename_i same
    subst same
    obtain rfl := Option.some.inj fx
    exact mem
  · cases fx

/-- An entry of the export entry table comes from an export entry of the module with that name and
arity. -/
private theorem entry_origin {ctx : Frontend.Context} {entries : List ((Nat × Nat) × Nat)}
    (h : exportEntries ctx = some entries) {n a pc : Nat} (mem : ((n, a), pc) ∈ entries) :
    ∃ e ∈ ctx.module.exports.val, Frontend.atomId ctx.link ctx.module e.fun_atom.val = some n ∧
      e.arity.val = a := by
  unfold exportEntries at h
  obtain ⟨e, eMem, fe⟩ := mapM_origin h mem
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at fe
  obtain ⟨n', named, pc', _, same⟩ := fe
  simp only [Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl⟩, -⟩ := same
  exact ⟨e, eMem, named, rfl⟩

/-- **A source export of a projected module names one of its export entries.** -/
theorem projectSource_export_origin {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {source : LiftGuard.SourceProgram} {ctx : Frontend.Context}
    (projected : LiftGuard.projectSource link m literals = some source)
    (context : Frontend.moduleContext link m literals = some ctx)
    {n a spc : Nat} (exported : source.tables.exports ctx.modAtom n a = .function spc) :
    ∃ e ∈ m.exports.val, Frontend.atomId link m e.fun_atom.val = some n ∧ e.arity.val = a := by
  have ctxModule : ctx.module = m := moduleContext_module context
  have ctxLink : ctx.link = link := by
    unfold Frontend.moduleContext at context
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at context
    obtain ⟨_, _, rfl⟩ := context
    rfl
  have fromEntries : ∀ entries : List ((Nat × Nat) × Nat), exportEntries ctx = some entries →
      entries.findSome? (fun (k, pc) => if k = (n, a) then some pc else none) = some spc →
      ∃ e ∈ m.exports.val, Frontend.atomId link m e.fun_atom.val = some n ∧ e.arity.val = a := by
    intro entries run found
    obtain ⟨e, eMem, named, arity⟩ := entry_origin run (found_member found)
    rw [ctxModule] at eMem
    rw [ctxLink, ctxModule] at named
    exact ⟨e, eMem, named, arity⟩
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
    simp only [LiftGuard.SourceProgram.tables] at exported
    split at exported
    · cases exported
    simp only [ite_true, List.findSome?_toArray] at exported
    split at exported
    · rename_i pc found
      obtain rfl : pc = spc := by cases exported; rfl
      exact fromEntries entries hentries found
    · first | cases exported | (split at exported <;> cases exported)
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
      simp only [LiftGuard.SourceProgram.tables] at exported
      split at exported
      · cases exported
      simp only [ite_true, List.findSome?_toArray] at exported
      split at exported
      · rename_i pc found
        obtain rfl : pc = spc := by cases exported; rfl
        exact fromEntries entries hentries found
      · first | cases exported | (split at exported <;> cases exported)
    · unfold extendedModule at projected
      split at projected
      · cases projected
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
      obtain ⟨_, _, _, _, _, _, _, _, projected⟩ := projected
      split at projected
      · cases projected
      simp only [Option.pure_def, Option.some.injEq] at projected
      cases projected

/-- **A source export of the projected program names an export entry of a module.** The module
`k` has module atom `m`, and its export entry `e` is named `n` with arity `a`. -/
theorem source_export_origin {link : Frontend.Linkage} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames}
    (projects : LiftSourceNames.projectModules link plan literals = some (raw, names))
    {m n a spc : Nat} (exported : raw.tables.exports m n a = .function spc) :
    ∃ (k : Nat) (mod : beamc_core.beam.BeamModule) (mc : BeamcCore.Opt.ssa.program.ModCtx),
      plan.prog.modules.val[k]? = some mod ∧ plan.ctx.mods.val[k]? = some mc ∧ mc.mod_atom.val = m ∧
      ∃ e ∈ mod.exports.val, Frontend.atomId link mod e.fun_atom.val = some n ∧ e.arity.val = a := by
  -- the key names a prepared module
  have internal : ∃ i < plan.prog.modules.val.length, ∃ source table,
      LiftSourceNames.preparedModule link plan literals i = some (m, source, table) := by
    refine Classical.byContradiction fun outside => ?_
    have external : ∀ i < plan.prog.modules.val.length, ∀ source table,
        LiftSourceNames.preparedModule link plan literals i ≠ some (m, source, table) := by
      intro i inside source table found
      exact outside ⟨i, inside, source, table, found⟩
    rw [LiftSourceNames.project_external_export projects external] at exported
    split at exported <;> cases exported
  obtain ⟨k, _, src, table, prep⟩ := internal
  unfold LiftSourceNames.preparedModule at prep
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prep
  obtain ⟨mod, modAt, mc, mcAt, atom, named, prep⟩ := prep
  split at prep
  · cases prep
  rename_i sameAtom
  simp only [ne_eq, Decidable.not_not] at sameAtom
  simp only [Option.bind_eq_some_iff] at prep
  obtain ⟨src', srcProjected, prep⟩ := prep
  split at prep
  · rename_i nodup
    simp only [Option.some.injEq, Prod.mk.injEq] at prep
    obtain ⟨atomEq, rfl, -⟩ := prep
    subst atomEq
    rw [sameAtom] at named
    obtain ⟨-, rawExports, -, -⟩ := LiftSourceNames.project_module_at projects modAt mcAt named
      srcProjected nodup.1 nodup.2
    obtain ⟨ctx, ctxRun, ctxAtom⟩ : ∃ ctx : Frontend.Context,
        Frontend.moduleContext link mod (literals k) = some ctx ∧ ctx.modAtom = mc.mod_atom.val := by
      unfold Frontend.moduleContext
      rw [named]
      exact ⟨_, rfl, rfl⟩
    rw [sameAtom, rawExports] at exported
    split at exported
    · split at exported <;> cases exported
    rw [← ctxAtom] at exported
    obtain ⟨e, eMem, eNamed, eArity⟩ := projectSource_export_origin srcProjected ctxRun exported
    exact ⟨k, mod, mc, modAt, mcAt, sameAtom.symm, e, eMem, eNamed, eArity⟩
  · cases prep

/-! ### An export entry of a module is a core export row -/

private theorem functions_fit {program : BeamcCore.Opt.ssa.SsaProgram}
    (unique : (program.functions.val.map (fun f => f.id.val)).Nodup) : program.functions.val.length ≤ 2 ^ 32 := by
  have within : program.functions.val.map (fun f => f.id.val) ⊆ List.range (2 ^ 32) := by
    intro n member
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (by scalar_tac)
  simpa using (unique.subperm within).length_le

/-- **An export entry of a module is a core export row.** For a program the lifter compiles and the
reference front end projects under a linkage whose names are the core's atom table, an export `e`
of module `k` named `n` with arity `a` has a core export row `(mod_atom, n, a, _)`. -/
theorem export_core_row (labels : LabelsUniqueF0) {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {link : Frontend.Linkage} {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (projects : LiftSourceNames.projectModules link plan (moduleLiterals link beam.modules.val) =
      some (raw, names))
    (linkNames : link.names = core.atom_table.val)
    (unique : (core.functions.val.map (·.id.val)).Nodup)
    {k : Nat} {mB : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (mBAt : beam.modules.val[k]? = some mB) (mcAt : plan.ctx.mods.val[k]? = some mc)
    {e : beamc_core.beam.ExportEntry} (eMem : e ∈ mB.exports.val) {n : Nat}
    (named : Frontend.atomId link mB e.fun_atom.val = some n)
    (visible : ∀ q : LiftVisibleExports.Row, q.1.val = mc.mod_atom.val → q.2.1.val = n →
      q.2.2.1.val = e.arity.val → ¬ LiftVisibleExports.ShadowedAt mode (alloc.vec.Vec.deref core.atom_table) q) :
    ∃ row ∈ core.exports.val, row.1.val = mc.mod_atom.val ∧ row.2.1.val = n ∧
      row.2.2.1.val = e.arity.val := by
  -- the plan's tables
  obtain ⟨plan', prepared, planProg, functionsRun, atoms, _, ⟨rows, exportsRun, visibleRun⟩, _⟩ :=
    LiftProgram.lift_program_tables lifts
  have planEq : plan' = plan := by
    have h := prepared
    rw [prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  -- the row `lift_prepare` collected for `e`
  obtain ⟨⟨key, fid⟩, rowMem, labelAt, idNe, low⟩ :=
    prepared_export_complete prepares k mc mB mcAt mBAt e eMem
  -- its core export row
  obtain ⟨len, ordered⟩ := BeamcProofs.Opt.Extracted.ProgramTables.export_rows_in_order exportsRun
  obtain ⟨i, iIn, iAt⟩ := List.getElem_of_mem rowMem
  have iIn' : i < (alloc.vec.Vec.deref plan'.exports_in_order).val.length := by
    simpa only [BeamcProofs.Ssa.deref_val] using iIn
  obtain ⟨key', fid', f, mc', inputAt, fAt, mcAt', outAt⟩ := ordered i iIn'
  simp only [BeamcProofs.Ssa.deref_val] at inputAt fAt mcAt'
  rw [List.getElem?_eq_getElem iIn, iAt] at inputAt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj inputAt)
  -- the function is registered from the `func_info` before `e.label`, in module `k`
  obtain ⟨shapedAll, -⟩ := PrepareExports.prepared_export_rows prepares
  obtain ⟨mB', mB'At, sh⟩ := shapedAll k mc mcAt
  rw [mBAt] at mB'At
  obtain rfl : mB = mB' := Option.some.inj mB'At
  obtain ⟨j, info, fj, wrap, modEq, shape⟩ := sh e.label.val fid labelAt idNe
  have lenEq := (LiftProgram.lift_program_functions_rows functionsRun).1
  have fit := functions_fit unique
  have jIn := (List.getElem?_eq_some_iff.mp fj).1
  have jEq : j = fid.val := by rw [← wrap, Nat.mod_eq_of_lt (by omega)]
  subst jEq
  rw [fAt] at fj
  obtain rfl : f = info := Option.some.inj fj
  have modFit := modules_fit projects
  rw [planProg] at modFit
  have kIn := (List.getElem?_eq_some_iff.mp mBAt).1
  have kv : f.module.val = k := by rw [modEq, Nat.mod_eq_of_lt (by omega)]
  rw [kv, mcAt] at mcAt'
  obtain rfl : mc = mc' := Option.some.inj mcAt'
  -- the decoded module and its checks
  obtain ⟨bytes, d, decodedRun, rfl⟩ := decoded _ (List.mem_of_getElem? mBAt)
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
  obtain ⟨i', ins', nn, j1, l2, at', _, argN, j1v, lab2, l2v, arityE, nameE⟩ :=
    Frontend.validated_export_entry valid uniq eMem
  have l2l1 : l2 = l1 := UScalar.eq_of_val_eq (by rw [l2v, ← labEq, labV])
  subst l2l1
  have j1i1 : j1 = i1 := uniq _ _ _ lab2 lab1
  subst j1i1
  have iIdx : i'.val = f.info_idx.val := by omega
  rw [iIdx, insAt'] at at'
  obtain rfl : ins = ins' := Option.some.inj at'
  -- the name: the function's atom is `n`
  have linked := atomMap_linked_of lifts prepares linkNames mBAt mcAt atomAt
  have namedX : Frontend.atomId link (stripReflection d) x.val = some n := by
    unfold Frontend.atomId at named ⊢
    change d.atoms.val[x.val]?.bind _ = _
    change d.atoms.val[e.fun_atom.val]?.bind _ = _ at named
    rw [nameE x arg1]
    exact named
  have funEq : f.fun_atom.val = n := Option.some.inj (linked.symm.trans namedX)
  -- the arity
  have arityRow : (UScalar.cast .U32 (key &&& 255#u64)).val = e.arity.val := by
    rw [UScalar.cast_val_eq, low]
    exact Nat.mod_eq_of_lt e.arity.hBounds
  refine ⟨(mc.mod_atom, f.fun_atom, UScalar.cast .U32 (key &&& 255#u64), fid), ?_, rfl, funEq, arityRow⟩
  have outIn : i < rows.val.length := by
    rw [len]; exact iIn'
  have := (List.getElem?_eq_getElem outIn).symm.trans outAt
  have rowIn : (mc.mod_atom, f.fun_atom, UScalar.cast .U32 (key &&& 255#u64), fid) ∈ rows.val := by
    rw [← Option.some.inj this]
    exact List.getElem_mem outIn
  have kept := LiftVisibleExports.visible_exports_filter visibleRun
  simp only [BeamcProofs.Ssa.deref_val] at kept
  rw [kept, List.mem_filter]
  refine ⟨rowIn, ?_⟩
  simp only [decide_eq_true_eq]
  rw [← atoms]
  exact visible _ rfl funEq arityRow

/-- A source export of the projected program names an export of a prepared module whose module
atom is the key, and the name is not a builtin of the linkage (the projection resolves builtins
first). -/
theorem source_export_not_builtin {link : Frontend.Linkage}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {literals : Nat → List (Option FullVal)}
    {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    (projects : LiftSourceNames.projectModules link plan literals = some (raw, names))
    {m n a spc : Nat} (exported : raw.tables.exports m n a = .function spc) :
    link.builtin m n a = false ∧ LiftSourceNames.bifShadowed link m n a = false ∧
    ∃ (k : Nat) (mod : beamc_core.beam.BeamModule) (mc : BeamcCore.Opt.ssa.program.ModCtx),
      plan.prog.modules.val[k]? = some mod ∧ plan.ctx.mods.val[k]? = some mc ∧
      mc.mod_atom.val = m ∧ Frontend.atomId link mod 0 = some m := by
  have internal : ∃ i < plan.prog.modules.val.length, ∃ source table,
      LiftSourceNames.preparedModule link plan literals i = some (m, source, table) := by
    refine Classical.byContradiction fun outside => ?_
    have external : ∀ i < plan.prog.modules.val.length, ∀ source table,
        LiftSourceNames.preparedModule link plan literals i ≠ some (m, source, table) := by
      intro i inside source table found
      exact outside ⟨i, inside, source, table, found⟩
    rw [LiftSourceNames.project_external_export projects external] at exported
    split at exported <;> cases exported
  obtain ⟨k, _, src, table, prep⟩ := internal
  unfold LiftSourceNames.preparedModule at prep
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prep
  obtain ⟨mod, modAt, mc, mcAt, atom, named, prep⟩ := prep
  split at prep
  · cases prep
  rename_i sameAtom
  simp only [ne_eq, Decidable.not_not] at sameAtom
  simp only [Option.bind_eq_some_iff] at prep
  obtain ⟨src', srcProjected, prep⟩ := prep
  split at prep
  · rename_i nodup
    simp only [Option.some.injEq, Prod.mk.injEq] at prep
    obtain ⟨atomEq, rfl, -⟩ := prep
    subst atomEq
    rw [sameAtom] at named
    obtain ⟨-, rawExports, -, -⟩ := LiftSourceNames.project_module_at projects modAt mcAt named
      srcProjected nodup.1 nodup.2
    rw [sameAtom, rawExports] at exported
    split at exported
    · split at exported <;> cases exported
    rename_i notShadowed
    refine ⟨?_, by rw [sameAtom]; simpa using notShadowed, k, mod, mc, modAt, mcAt, sameAtom.symm,
      by rw [sameAtom]; exact named⟩
    rw [sameAtom]
    exact LiftGuard.projectSource_function_not_builtin srcProjected exported
  · cases prep

/-- **A source function export is not shadowed** in the lifter's sense: the source tables resolve
every `bifShadowed` name BIF first (`LiftSourceNames.combine`), so a `.function` export's names are
not `export_shadowed` ones, `erlang:apply/2,3` included. -/
theorem source_export_not_shadowed {link : Frontend.Linkage}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {literals : Nat → List (Option FullVal)}
    {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    (projects : LiftSourceNames.projectModules link plan literals = some (raw, names))
    {atoms : Slice String} (linkNames : link.names = atoms.val)
    {m n a spc : Nat} (exported : raw.tables.exports m n a = .function spc) :
    ∀ q : LiftVisibleExports.Row, q.1.val = m → q.2.1.val = n → q.2.2.1.val = a →
      ¬ LiftVisibleExports.Shadowed atoms q := by
  intro q hm hn ha shadowed
  obtain ⟨-, notShadowed, -⟩ := source_export_not_builtin projects exported
  obtain ⟨sm, sf, dm, df, hsm, hsf, hdm, hdf, hb⟩ := shadowed
  have back := bifShadowed_of_shadowedN (link := link) (m := m) (f := n) (a := a)
    ⟨dm, df, q.2.2.1, ⟨sm, sf, ha, by rw [linkNames, ← hm]; exact hsm,
      by rw [linkNames, ← hn]; exact hsf, hdm, hdf⟩, hb⟩
  rw [notShadowed] at back
  cases back

/-- **`erlang:apply/2,3` is BIF first** on the source side (`resolves_to_bif` accepts it, so
`export_shadowed` does). -/
theorem apply_bifShadowed {link : Frontend.Linkage} {m f a : Nat}
    (hm : link.names[m]? = some "erlang") (hf : link.names[f]? = some "apply") (ha : a = 2 ∨ a = 3) :
    LiftSourceNames.bifShadowed link m f a = true := by
  apply bifShadowed_of_shadowedN
  rcases ha with rfl | rfl
  · exact ⟨_, _, 2#u32, ⟨"erlang", "apply", rfl, hm, hf,
      LiftBifSearch.deref_ok "erlang" (by decide +kernel), LiftBifSearch.deref_ok "apply" (by decide +kernel)⟩,
      LiftExportShadowed.export_shadowed_mode_of_shadowed
        (LiftExportShadowed.export_shadowed_of_resolves (LiftBifSearch.resolves_of_search (by decide +kernel)))⟩
  · exact ⟨_, _, 3#u32, ⟨"erlang", "apply", rfl, hm, hf,
      LiftBifSearch.deref_ok "erlang" (by decide +kernel), LiftBifSearch.deref_ok "apply" (by decide +kernel)⟩,
      LiftExportShadowed.export_shadowed_mode_of_shadowed
        (LiftExportShadowed.export_shadowed_of_resolves (LiftBifSearch.resolves_of_search (by decide +kernel)))⟩

/-- **A source function export is not `erlang:apply/2,3`** (it would be BIF first). -/
theorem source_export_not_apply {link : Frontend.Linkage}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {literals : Nat → List (Option FullVal)}
    {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    (projects : LiftSourceNames.projectModules link plan literals = some (raw, names))
    {m n a spc : Nat} (exported : raw.tables.exports m n a = .function spc) :
    ¬ (link.names[m]? = some "erlang" ∧ link.names[n]? = some "apply" ∧ (a = 2 ∨ a = 3)) := by
  rintro ⟨hm, hf, ha⟩
  have h := (source_export_not_builtin projects exported).2.1
  rw [apply_bifShadowed hm hf ha] at h
  cases h

end BeamcProofs.Top.BootEntryNarrow
