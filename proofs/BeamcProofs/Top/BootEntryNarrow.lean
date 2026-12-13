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
    rw [sameAtom, rawExports, ← ctxAtom] at exported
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
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core))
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
      q.2.2.1.val = e.arity.val → ¬ LiftVisibleExports.Shadowed (alloc.vec.Vec.deref core.atom_table) q) :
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

/-! ### The narrow statement -/

/-- **`CoreIdsUnique` discharged** (`BOOT-CORE-IDS-UNIQUE`, from #1407's fail-closed
`check_function_count`): the core of a certified run is the lifter's output, whose function ids are
distinct (`LiftFunctionCount.lift_program_ids_nodup`). -/
theorem coreIdsUnique : CoreIdsUnique := by
  intro _ _ _ _ _ _ run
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
    CertifiedRun prod raw target witness st img →
    link.names = st.core.atom_table.val →
    LiftVisibleExports.OtpBifTable link (alloc.vec.Vec.deref st.core.atom_table) →
    ∀ source, SourceProgramOf link st.beam source →
      ∀ m n a spc, source.tables.exports m n a = .function spc →
        ∀ q : LiftVisibleExports.Row, q.1.val = m → q.2.1.val = n → q.2.2.1.val = a →
          ¬ LiftVisibleExports.Shadowed (alloc.vec.Vec.deref st.core.atom_table) q

/-- A source export of the projected program names an export of a prepared module whose module
atom is the key, and the name is not a builtin of the linkage (the projection resolves builtins
first). -/
theorem source_export_not_builtin {link : Frontend.Linkage}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {literals : Nat → List (Option FullVal)}
    {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    (projects : LiftSourceNames.projectModules link plan literals = some (raw, names))
    {m n a spc : Nat} (exported : raw.tables.exports m n a = .function spc) :
    link.builtin m n a = false ∧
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
    refine ⟨?_, k, mod, mc, modAt, mcAt, sameAtom.symm, by rw [sameAtom]; exact named⟩
    rw [sameAtom]
    exact LiftGuard.projectSource_function_not_builtin srcProjected exported
  · cases prep

/-- **`EXPORTS-VISIBLE`** on the certified build. -/
theorem sourceExportsVisible : SourceExportsVisible := by
  intro prod raw target witness st img link run linkNames bifTable source sourceOf m n a spc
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
    CertifiedRun prod raw target witness st img →
    ∀ row ∈ st.mach.exports.val, ∃ x, img.entries row.1.val row.2.1.val row.2.2.1.val = some x

/-- **`MachExportsImaged` (IMAGE-EXPORTS-AGREE, #1397).** `finish_checked` returned the image only
after `check_exports` matched its export table with `mach.exports` (`finish_checked_exports`). -/
theorem machExportsImaged : MachExportsImaged := by
  intro prod raw target witness st img run row member
  obtain ⟨eR, extra, e1, -, -, out, finished, rfl⟩ := run
  exact Option.isSome_iff_exists.mp
    ((BeamcProofs.Top.finish_checked_exports prod.ends eR e1 st.mach target _ out finished).1 row member)

/-- **Narrow BOOT-ENTRY.** Every export of the source program of a certified run has an entry in
the loaded object's export table: the `exportsEntered` field of `OpenObligations`
(`Top/Obligations.lean`), on the certified build. -/
theorem exportsEntered_narrow :
    ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
      (link : Frontend.Linkage),
      CertifiedRun prod raw target witness st img →
      DriverAgrees obj img →
      link.names = st.core.atom_table.val →
      -- the runtime's builtins are exactly the BIF-first table (the headline's `LoadsImage.bifTable`)
      LiftVisibleExports.BifFirstExactN link link.names →
      ∀ source, SourceProgramOf link st.beam source →
        ∀ call (process : Process World) (start : State World), SourceBoot source call process start →
          ∃ entry, obj.entries call.modAtom call.funAtom call.args.length = some entry := by
  intro World prod raw target witness st img obj link run agrees linkNames exactTable source sourceOf call
    process start booted
  have bifTable : LiftVisibleExports.OtpBifTable link (alloc.vec.Vec.deref st.core.atom_table) := by
    apply LiftVisibleExports.otpBifTable_of_n
    rw [BeamcProofs.Ssa.deref_val, ← linkNames]
    exact LiftVisibleExports.otpBifTableN_of_exact exactTable
  have run' := run
  obtain ⟨eR, extra, e1, compiled, extraRun, finished⟩ := run'
  obtain ⟨spc, exported, -⟩ := booted
  have shown := sourceExportsVisible prod raw target witness st img link run linkNames bifTable source sourceOf _ _ _ _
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
    (coreIdsUnique prod raw target witness st img run) mBAt mcAt eMem named
    (fun q h1 h2 h3 => shown q (h1.trans mcAtom) h2 (h3.trans arity))
  rw [← machCoreExports prod raw target witness st img run] at member
  obtain ⟨x, found⟩ := machExportsImaged prod raw target witness st img run row member
  rw [hm, mcAtom, hn, ha, arity] at found
  exact ⟨x, by rw [agrees.2.2.1]; exact found⟩

end BeamcProofs.Top.BootEntryNarrow
