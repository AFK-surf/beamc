import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftAdmitPlaced
import BeamcProofs.Top.LiftMakeFunPlaced
import BeamcProofs.Top.ImportResolvesExportReal
import BeamcProofs.Top.NarrowFacts
import BeamcProofs.Top.LiftFunIndex

/-! **`CALL-RESOLVES` tables on the narrow build** (`LiftF0Sites.ClosureTablesF0`, E1).

The two inputs `LiftB0Resolve.resolution_transfer` takes, at the real program level, and the two
facts `LiftLocalClosureEntry.calleeEntry_local` reads:

* **closure tables** (`signatures`): an entry of the folded source's closure table at
  `(m, index)` has an entry with the same signature in the lifted program's table. The folded
  source keeps the canonical tables (`foldClosureTails`); the canonical table renames through the
  closure names, which are the identity (`LiftIndirect.closureNames`); the raw table at a module
  atom is that module's `projectSource` table (`LiftSourceNames.project_module_at`), whose entry is
  the FunT entry of that index (`projectSource_fun`). The lifted table is the reference
  translation's under the run's FunT index table, in both branches of `LiftSsaExt.program`
  (`lifted_tables`), and the FunT entry has its closure there (`LiftMakeFunLink.closureEntry_linked`,
  premises from the narrow check as in `makeFunLinkedF0`).
* **export classes** (`classes`): a name the link exports is exported as a function by both tables
  (`importResolvesExport_real`); otherwise the lifted table is `linkExternal`, a builtin iff the
  link registers one, and so is the source's: a source function export would be a core export row
  (`entryF0_of`'s argument), and a source builtin is a registered one.
-/

namespace BeamcProofs.Top.LiftClosureTables

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFunIndex (funIndexOf)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink)

open private extendedProgram from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private extendedModule from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-! ### The lifted tables -/

/-- **The tables of the linked lifted program** are the reference translation's, in both branches:
the closure table is the link's, and a name the link does not export is the external table's. -/
theorem lifted_tables {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {lifted : LiftSsaExt.Program}
    (projected : LiftSsaExt.program core external funIndex = some lifted) :
    lifted.tables.funs = (programLink core funIndex).funs ∧
      ∀ m n a, (programLink (funIndex := none) core).exportId m n a = none → lifted.tables.exports m n a = external m n a := by
  unfold LiftSsaExt.program at projected
  split at projected
  · rename_i old existing
    cases projected
    unfold CoreToFullSsa.program at existing
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at existing
    obtain ⟨_, _, existing⟩ := existing
    cases existing
    refine ⟨rfl, fun m n a none => ?_⟩
    simp [LiftSsaExt.Program.tables, CoreToFullSsa.programLink_exportId_table, none]
  · unfold extendedProgram at projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨_, _, projected⟩ := projected
    cases projected
    refine ⟨rfl, fun m n a none => ?_⟩
    simp [LiftSsaExt.Program.tables, CoreToFullSsa.programLink_exportId_table, none]

/-! ### The source tables -/

/-- A projected module passes the table checks (both projections check `tablesAccepted` first). -/
theorem projectSource_tables {link : Frontend.Linkage} {mod : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {p : LiftGuard.SourceProgram}
    (projected : LiftGuard.projectSource link mod literals = some p) : Frontend.TablesInBounds mod := by
  unfold LiftGuard.projectSource at projected
  split at projected
  · rename_i original reference
    exact Frontend.projection_tables reference
  · apply Frontend.tablesAccepted_sound
    cases accepted : Frontend.tablesAccepted mod
    · unfold extendedModule at projected
      simp [accepted] at projected
    · rfl

/-- A projected module's export table names a builtin only for a registered one. -/
theorem projectSource_builtin {link : Frontend.Linkage} {mod : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {p : LiftGuard.SourceProgram}
    (projected : LiftGuard.projectSource link mod literals = some p) {m n a : Nat}
    (notBuiltin : link.builtin m n a = false) : p.tables.exports m n a ≠ .builtin := by
  unfold LiftGuard.projectSource at projected
  split at projected
  · rename_i original reference
    cases projected
    unfold Frontend.projectModule at reference
    split at reference
    · cases reference
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at reference
    obtain ⟨_, _, _, _, _, _, _, _, reference⟩ := reference
    split at reference
    · cases reference
    simp only [Option.pure_def, Option.some.injEq] at reference
    subst reference
    simp only [LiftGuard.SourceProgram.tables, notBuiltin, Bool.false_eq_true, ↓reduceIte]
    split
    · split <;> simp
    · simp
  · unfold extendedModule at projected
    split at projected
    · cases projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨_, _, _, _, _, _, _, _, projected⟩ := projected
    split at projected
    · cases projected
    simp only [Option.pure_def, Option.some.injEq] at projected
    subst projected
    simp only [LiftGuard.SourceProgram.tables, notBuiltin, Bool.false_eq_true, ↓reduceIte]
    split
    · split <;> simp
    · simp

/-- **A prepared module, unfolded**: the plan's module and context at `k`, the context's module
atom (the projection's key and the module's atom 0), its projected source and the two closure-name
checks. -/
theorem prepared_unfold {link : Frontend.Linkage} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {literals : Nat → List (Option FullVal)} {k atom : Nat} {src : LiftGuard.SourceProgram}
    {table : LiftSourceNames.Names}
    (prep : LiftSourceNames.preparedModule link plan literals k = some (atom, src, table)) :
    ∃ (mod : beamc_core.beam.BeamModule) (mc : BeamcCore.Opt.ssa.program.ModCtx),
      plan.prog.modules.val[k]? = some mod ∧ plan.ctx.mods.val[k]? = some mc ∧
      atom = mc.mod_atom.val ∧ Frontend.atomId link mod 0 = some mc.mod_atom.val ∧
      LiftGuard.projectSource link mod (literals k) = some src ∧
      ((LiftIndirect.closureNames mod mc).map Prod.fst).Nodup ∧
      ((LiftIndirect.closureNames mod mc).map Prod.snd).Nodup := by
  unfold LiftSourceNames.preparedModule at prep
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prep
  obtain ⟨mod, modAt, mc, mcAt, atom', named, prep⟩ := prep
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
    subst sameAtom
    exact ⟨mod, mc, modAt, mcAt, rfl, named, srcProjected, nodup.1, nodup.2⟩
  · cases prep

/-- Every module of the plan is prepared. -/
theorem prepared_at {link : Frontend.Linkage} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames}
    (projects : LiftSourceNames.projectModules link plan literals = some (raw, names))
    {k : Nat} (inside : k < plan.prog.modules.val.length) :
    ∃ (mod : beamc_core.beam.BeamModule) (mc : BeamcCore.Opt.ssa.program.ModCtx) (src : LiftGuard.SourceProgram),
      plan.prog.modules.val[k]? = some mod ∧ plan.ctx.mods.val[k]? = some mc ∧
      Frontend.atomId link mod 0 = some mc.mod_atom.val ∧
      LiftGuard.projectSource link mod (literals k) = some src ∧
      raw.tables.funs mc.mod_atom.val = src.tables.funs mc.mod_atom.val ∧
      (∀ f a, raw.tables.exports mc.mod_atom.val f a =
        if LiftSourceNames.bifShadowed link mc.mod_atom.val f a then
          (if link.builtin mc.mod_atom.val f a then .builtin else .undefined)
        else src.tables.exports mc.mod_atom.val f a) ∧
      names mc.mod_atom.val = LiftIndirect.closureNames mod mc := by
  obtain ⟨⟨atom, src, table⟩, prep⟩ := prepared_of_projects projects inside
  obtain ⟨mod, mc, modAt, mcAt, rfl, named, srcProjected, forward, backward⟩ := prepared_unfold prep
  obtain ⟨rawFuns, rawExports, rawNames, -⟩ :=
    LiftSourceNames.project_module_at projects modAt mcAt named srcProjected forward backward
  exact ⟨mod, mc, src, modAt, mcAt, named, srcProjected, rawFuns, rawExports, rawNames⟩

/-- The keys of a list `lookup` finds are its members. -/
theorem lookup_mem {α : Type} {rows : List (Nat × α)} {key : Nat} {item : α}
    (found : rows.lookup key = some item) : (key, item) ∈ rows := by
  induction rows with
  | nil => simp at found
  | cons head rows ih =>
    obtain ⟨k, v⟩ := head
    by_cases same : key = k
    · subst same
      simp only [List.lookup, beq_self_eq_true] at found
      cases found
      exact List.mem_cons_self
    · simp only [List.lookup] at found
      have : (key == k) = false := beq_eq_false_iff_ne.mpr same
      simp only [this] at found
      exact List.mem_cons_of_mem _ (ih found)

/-- A member of the right list of `Forall₂` is related to a member of the left one. -/
theorem forall₂_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (rel : List.Forall₂ R xs ys) {b : β} (mem : b ∈ ys) : ∃ a ∈ xs, R a b := by
  induction rel with
  | nil => simp at mem
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with same | later
    · subst same; exact ⟨_, List.mem_cons_self, head⟩
    · obtain ⟨a, aIn, rel⟩ := ih later
      exact ⟨a, List.mem_cons_of_mem _ aIn, rel⟩

/-- **A raw closure table entry is a prepared module's**: the key names a module of the plan. -/
theorem raw_funs_internal {link : Frontend.Linkage} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames}
    (projects : LiftSourceNames.projectModules link plan literals = some (raw, names))
    {m index : Nat} {e : LocalFunEntry} (found : raw.tables.funs m index = some e) :
    ∃ k < plan.prog.modules.val.length, ∃ src table,
      LiftSourceNames.preparedModule link plan literals k = some (m, src, table) := by
  unfold LiftSourceNames.projectModules at projects
  obtain ⟨rows, assembled, projects⟩ := Option.bind_eq_some_iff.mp projects
  split at projects
  · rename_i distinct
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj projects)
    clear distinct
    cases hit : rows.lookup m with
    | none =>
      simp [LiftGuard.SourceProgram.tables, hit] at found
    | some entry =>
      obtain ⟨src, table⟩ := entry
      have member := lookup_mem hit
      have collected := List.mapM_eq_some_iff_forall₂.mp assembled
      obtain ⟨k, kIn, prep⟩ := forall₂_mem collected member
      exact ⟨k, List.mem_range.mp kIn, src, table, prep⟩
  · cases projects

/-- **A raw export entry**: outside the plan's modules the table is the link's builtins; at a
module's atom it is that module's projected table. -/
theorem raw_exports_cases {link : Frontend.Linkage} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram}
    {names : LiftSourceNames.ModuleNames}
    (projects : LiftSourceNames.projectModules link plan literals = some (raw, names)) (m n a : Nat) :
    raw.tables.exports m n a = (if link.builtin m n a then .builtin else .undefined) ∨
    ∃ (mod : beamc_core.beam.BeamModule) (lits : List (Option FullVal)) (src : LiftGuard.SourceProgram),
      LiftGuard.projectSource link mod lits = some src ∧ raw.tables.exports m n a = src.tables.exports m n a := by
  by_cases internal : ∃ k < plan.prog.modules.val.length, ∃ src table,
      LiftSourceNames.preparedModule link plan literals k = some (m, src, table)
  · obtain ⟨k, inside, _, _, prep⟩ := internal
    obtain ⟨mod, mc, src, -, mcAt, -, srcProjected, -, rawExports, -⟩ := prepared_at projects inside
    obtain ⟨_, mc', -, mcAt', rfl, -⟩ := prepared_unfold prep
    rw [mcAt] at mcAt'
    obtain rfl := Option.some.inj mcAt'
    by_cases shadowed : LiftSourceNames.bifShadowed link mc.mod_atom.val n a = true
    · exact .inl (by rw [rawExports n a, if_pos shadowed])
    · exact .inr ⟨mod, _, src, srcProjected, by rw [rawExports n a, if_neg shadowed]⟩
  · refine .inl (LiftSourceNames.project_external_export projects fun k inside src table prep => ?_)
    exact internal ⟨k, inside, src, table, prep⟩

/-- **The closure names are the identity** (`closureNames`): an index the canonical renaming maps
back is itself, and it is a FunT entry whose label names a lifted function. -/
theorem closureNames_back {mod : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    {id index : Nat}
    (found : ((LiftIndirect.closureNames mod mc).map Prod.swap).lookup id = some index) :
    index = id ∧ ∃ row ∈ mod.funs.val, row.index.val = id ∧ ∃ callee,
      mc.label_func.val[row.label.val]? = some callee ∧ callee ≠ BeamcCore.Lift.ssa.program.NONE := by
  have member := lookup_mem found
  obtain ⟨⟨x, y⟩, inNames, swapped⟩ := List.mem_map.mp member
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at swapped
  obtain ⟨rfl, rfl⟩ := swapped
  unfold LiftIndirect.closureNames at inNames
  obtain ⟨row, rowMem, made⟩ := List.mem_filterMap.mp inNames
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at made
  obtain ⟨callee, labelAt, made⟩ := made
  split at made
  · cases made
  rename_i real
  simp only [Option.some.injEq, Prod.mk.injEq] at made
  obtain ⟨rfl, rfl⟩ := made
  exact ⟨rfl, row, rowMem, rfl, callee, labelAt, real⟩

/-- The context of a module has its atom 0 as module atom. -/
theorem context_atom {link : Frontend.Linkage} {mod : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context}
    (ctxRun : Frontend.moduleContext link mod literals = some ctx) {a : Nat}
    (named : Frontend.atomId link mod 0 = some a) : ctx.modAtom = a := by
  unfold Frontend.moduleContext at ctxRun
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ctxRun
  obtain ⟨a', ha', hctx⟩ := ctxRun
  rw [← hctx]
  rw [named] at ha'
  exact (Option.some.inj ha').symm

/-- A module has a context under any literal table (atom 0 named). -/
theorem context_of_named {link : Frontend.Linkage} {mod : beamc_core.beam.BeamModule}
    (literals : List (Option FullVal)) {a : Nat} (named : Frontend.atomId link mod 0 = some a) :
    ∃ ctx : Frontend.Context, Frontend.moduleContext link mod literals = some ctx ∧ ctx.modAtom = a := by
  unfold Frontend.moduleContext
  rw [named]
  exact ⟨_, rfl, rfl⟩

end BeamcProofs.Top.LiftClosureTables

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Top.LiftFunIndex (funIndexOf)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink)
open BeamcProofs.Top.LiftClosureTables

/-- The plan of a real lift is the one its program prepares, over that program. -/
private theorem real_plan_prog {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) :
    real.plan.prog = real.beam := by
  obtain ⟨plan', prepared, planProg, _⟩ := LiftProgram.lift_program_tables real.lifts
  rw [real.prepares] at prepared
  have e := Result.ok_injective prepared
  injection e with e
  subst e
  exact planProg

set_option maxHeartbeats 1600000 in
/-- **The closure entry of a FunT entry**: a FunT entry `fe` of module `k` whose label names a lifted function has, in
the lifted closure table under the plan's FunT index table, an entry with the source's signature
(`LiftMakeFunLink.closureEntry_linked`). It needs the tables' shape (`tabled`), the module count and the function
extents (`ranges`). -/
theorem closure_entry_of_tabled {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (tabled : ∀ i (hi : i < beam.modules.val.length), DecodeProj.Untabled beam.modules.val i hi)
    (few : beam.modules.val.length ≤ 2 ^ 32 - 1)
    (ranges : ∀ m ∈ beam.modules.val, LiftFuncRows.FunctionRanges m)
    {k : Nat} {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atModule : beam.modules.val[k]? = some m) (atMc : plan.ctx.mods.val[k]? = some mc)
    {fe : beamc_core.beam.FunEntry} (entry : fe ∈ m.funs.val)
    {callee : BeamcCore.Opt.ssa.FuncId} (labelAt : mc.label_func.val[fe.label.val]? = some callee)
    (real : callee ≠ BeamcCore.Lift.ssa.program.NONE) (freeFits : fe.num_free.val ≤ fe.arity.val) :
    ∃ e, (programLink core (some (funIndexOf plan))).funs mc.mod_atom.val fe.index.val = some e ∧
      e.signature = ⟨fe.arity.val - fe.num_free.val, fe.num_free.val⟩ := by
  have mMem := List.mem_of_getElem? atModule
  obtain ⟨bytes, dm, decodedRun, rfl⟩ := decoded _ mMem
  obtain ⟨indicesDistinct, labelsDistinct⟩ := DecodeProj.funs_unique_of_decoded decodedRun
  have valid := Frontend.decode_module_validated decodedRun
  obtain ⟨dv, labelsChecked⟩ : ∃ dv, beamc_core.beam.validate.check_labels dm = ok (.Ok dv) := by
    obtain ⟨_, hc⟩ := Frontend.validate_module_code valid
    obtain ⟨dv, hl, _⟩ := Frontend.check_code_instrs hc
    exact ⟨dv, hl⟩
  have defsD := Frontend.check_labels_defs labelsChecked
  obtain ⟨fi, insF, w, i1, lab, insAt, fop, arg2, next, labelOf, lv, wv⟩ :=
    DecodeProj.funs_func_info_of_decoded decodedRun entry
  have labelOfStrip : beamc_core.beam.validate.label_of (stripReflection dm) i1 = ok (some lab) := by
    rw [← labelOf]; rfl
  have hk := (List.getElem?_eq_some_iff.mp atModule).1
  obtain ⟨callee', g, calleeAt, _, row, same, module, boxed, params⟩ :=
    LiftFunTEntry.funT_entry_function lifts prepares (LiftFunctionCount.lift_program_ids_nodup lifts)
      atModule atMc (by omega) defsD (ranges _ mMem) insAt fop arg2 next labelOfStrip
      (by rw [wv]; exact fe.arity.hBounds)
  rw [lv, labelAt] at calleeAt
  obtain rfl := Option.some.inj calleeAt
  obtain ⟨plan', prepared', planProg, -, -⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan = plan' := by
    have h := prepares.symm.trans prepared'
    exact (Std.core.result.Result.Ok.inj (Result.ok_injective h))
  have atK : (plan.prog.modules.val.zip plan.ctx.mods.val)[k]? = some (stripReflection dm, mc) := by
    rw [List.getElem?_zip_eq_some, planProg]
    exact ⟨atModule, atMc⟩
  have first : ∀ j < k, ∀ m' mc', (plan.prog.modules.val.zip plan.ctx.mods.val)[j]? = some (m', mc') →
      mc'.mod_atom.val ≠ mc.mod_atom.val := by
    intro j lt m' mc' atJ sameAtom
    rw [List.getElem?_zip_eq_some, planProg] at atJ
    have := mod_atoms_distinct_of_tabled lifts prepares tabled atJ.1 atModule atJ.2 atMc sameAtom
    omega
  exact LiftMakeFunLink.closureEntry_linked atK first labelsDistinct indicesDistinct
    (label_func_injective lifts prepares atMc) entry labelAt real row same (congrArg UScalar.val module)
    boxed (by rw [params, wv]) freeFits

/-- What the two closure tables and the two export tables of a real lift say about each other (`ClosureTablesF0`,
without its premises). -/
def ClosureTables {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) : Prop :=
  (∀ m index e, folded.tables.funs m index = some e →
    ∃ e', lifted.tables.funs m index = some e' ∧ e'.signature = e.signature) ∧
  (∀ m index e, lifted.tables.funs m index = some e →
    (programLink core real.funTable).funs m index = some e) ∧
  (∀ m f a, LiftB0Resolve.classify lifted.tables.exports m f a =
    LiftB0Resolve.classify folded.tables.exports m f a) ∧
  (∀ (m index spc arity free : Nat), folded.tables.funs m index = some ⟨spc, ⟨arity, free⟩⟩ →
    ∀ (k : Nat) (mod : beamc_core.beam.BeamModule) (ctx : Frontend.Context),
    real.beam.modules.val[k]? = some mod →
    Frontend.moduleContext real.link mod (moduleLiterals real.link real.beam.modules.val k) = some ctx →
    ctx.modAtom = m → ∃ fe ∈ mod.funs.val, fe.index.val = index ∧ ctx.pc fe.label.val = some spc ∧
      arity = fe.arity.val - fe.num_free.val ∧ free = fe.num_free.val) ∧
  (∀ (k : Nat) (mod : beamc_core.beam.BeamModule), real.beam.modules.val[k]? = some mod →
    Frontend.TablesInBounds mod) ∧
  (∀ m index e', lifted.tables.funs m index = some e' →
    ∃ e, folded.tables.funs m index = some e ∧ e.signature = e'.signature)

set_option maxHeartbeats 1600000 in
/-- **The closure and export tables of a real lift** (`CALL-RESOLVES` tables), from the tables' shape, the module
count, the function extents and that no exported name is a builtin. -/
theorem closureTables_of_tabled {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    (tabled : ∀ i (hi : i < real.beam.modules.val.length), DecodeProj.Untabled real.beam.modules.val i hi)
    (few : real.beam.modules.val.length ≤ 2 ^ 32 - 1)
    (ranges : ∀ m ∈ real.beam.modules.val, LiftFuncRows.FunctionRanges m)
    (notBuiltin : ∀ m n a id, (programLink (funIndex := none) core).exportId m n a = some id →
      real.link.builtin m n a = false) : ClosureTables real lifted folded := by
  have planProg := real_plan_prog real
  obtain ⟨liftedFuns, liftedExports⟩ := lifted_tables setting.links
  -- the folded tables are the canonical tables over the raw ones
  have foldedFuns : ∀ m id, folded.tables.funs m id =
      (((real.names m).map Prod.swap).lookup id).bind (real.raw.tables.funs m) := by
    intro m id; rw [setting.fold]; rfl
  have foldedExports : folded.tables.exports = real.raw.tables.exports := by
    rw [setting.fold]; rfl
  -- an entry of the folded closure table is the FunT entry of its index in a module of the plan
  have origin : ∀ m index e, folded.tables.funs m index = some e →
      ∃ (k : Nat) (mod : beamc_core.beam.BeamModule) (mc : BeamcCore.Opt.ssa.program.ModCtx)
        (src : LiftGuard.SourceProgram),
        real.beam.modules.val[k]? = some mod ∧ real.plan.ctx.mods.val[k]? = some mc ∧
        mc.mod_atom.val = m ∧ Frontend.atomId real.link mod 0 = some m ∧
        LiftGuard.projectSource real.link mod (moduleLiterals real.link real.beam.modules.val k) = some src ∧
        src.tables.funs m index = some e ∧
        ∃ row ∈ mod.funs.val, row.index.val = index ∧ ∃ callee,
          mc.label_func.val[row.label.val]? = some callee ∧ callee ≠ BeamcCore.Lift.ssa.program.NONE := by
    intro m index e found
    rw [foldedFuns] at found
    obtain ⟨j, back, rawFound⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨k, inside, _, _, prep⟩ := raw_funs_internal real.projects rawFound
    obtain ⟨mod, mc, src, modAt, mcAt, named, srcProjected, rawFuns, -, rawNames⟩ :=
      prepared_at real.projects inside
    obtain ⟨_, mc', -, mcAt', rfl, -⟩ := prepared_unfold prep
    rw [mcAt] at mcAt'
    obtain rfl := Option.some.inj mcAt'
    rw [rawNames] at back
    obtain ⟨rfl, row, rowMem, rowIndex, callee, labelAt, realC⟩ := closureNames_back back
    rw [planProg] at modAt
    rw [rawFuns] at rawFound
    exact ⟨k, mod, mc, src, modAt, mcAt, rfl, named, srcProjected, rawFound, row, rowMem, rowIndex,
      callee, labelAt, realC⟩
  refine ⟨?signatures, ?linked, ?classes, ?sourceAt, ?tables, ?reverse⟩
  case signatures =>
    intro m index e found
    obtain ⟨k, mod, mc, src, modAt, mcAt, rfl, named, srcProjected, srcFound, row, rowMem, rowIndex,
      callee, labelAt, realC⟩ := origin m index e found
    obtain ⟨ctx, ctxRun, ctxAtom⟩ := context_of_named (moduleLiterals real.link real.beam.modules.val k) named
    rw [← ctxAtom] at srcFound
    obtain ⟨fe, feMem, feIndex, -, sig⟩ := projectSource_fun srcProjected ctxRun srcFound
    have tables := projectSource_tables srcProjected
    obtain rfl : fe = row := by
      exact List.inj_on_of_nodup_map tables.funIdsUnique feMem rowMem (feIndex.trans rowIndex.symm)
    obtain ⟨e', at', sig'⟩ := closure_entry_of_tabled real.lifts real.prepares real.decoded tabled few ranges
      modAt mcAt feMem labelAt realC (tables.funs fe feMem).2.2
    refine ⟨e', ?_, sig'.trans sig.symm⟩
    rw [liftedFuns, ← feIndex]
    exact at'
  case linked =>
    intro m index e found
    rw [liftedFuns] at found
    exact found
  case classes =>
    intro m f a
    cases hid : (programLink (funIndex := none) core).exportId m f a with
    | some id =>
      obtain ⟨sp, tp, -, -, src, tgt⟩ :=
        importResolvesExport_real (fun _ _ real' => LiftFunctionCount.lift_program_ids_nodup real'.lifts) setting
          notBuiltin hid
      simp [LiftB0Resolve.classify, src, tgt]
    | none =>
      simp only [LiftB0Resolve.classify]
      rw [liftedExports m f a hid, foldedExports]
      cases builtin : real.link.builtin m f a
      · -- not a builtin: the source has no function and no builtin for the name
        have undefined : real.raw.tables.exports m f a = .undefined := by
          cases exported : real.raw.tables.exports m f a with
          | undefined => rfl
          | builtin =>
            exfalso
            rcases raw_exports_cases real.projects m f a with outside | ⟨mod, lits, src, srcProjected, inside⟩
            · rw [exported, builtin] at outside
              cases outside
            · rw [exported] at inside
              exact projectSource_builtin srcProjected builtin inside.symm
          | function spc =>
            exfalso
            obtain ⟨k, mB, mc, mBAt, mcAt, mcAtom, e, eMem, named, arity⟩ :=
              BootEntryNarrow.source_export_origin real.projects exported
            have notShadowed : ∀ r : LiftVisibleExports.Row, r.1.val = mc.mod_atom.val → r.2.1.val = f →
                r.2.2.1.val = e.arity.val →
                ¬ LiftVisibleExports.Shadowed (alloc.vec.Vec.deref core.atom_table) r := fun r h1 h2 h3 =>
              BootEntryNarrow.source_export_not_shadowed real.projects
                (by rw [real.linkNames, BeamcProofs.Ssa.deref_val]) exported r (h1.trans mcAtom) h2
                (h3.trans arity)
            rw [planProg] at mBAt
            obtain ⟨row, member, hm, hn, ha⟩ := BootEntryNarrow.export_core_row BootExportNarrow.labelsUniqueF0
              real.lifts real.prepares real.decoded real.projects real.linkNames
              (LiftFunctionCount.lift_program_ids_nodup real.lifts) mBAt mcAt eMem named notShadowed
            rw [mcAtom] at hm
            rw [arity] at ha
            obtain ⟨id, found⟩ := BootExportNarrow.exportId_of_row member hm hn ha
            rw [hid] at found
            cases found
        simp [linkExternal, builtin, undefined]
      · -- a builtin: both tables name it
        have isBuiltin : real.raw.tables.exports m f a = .builtin := by
          rcases raw_exports_cases real.projects m f a with outside | ⟨mod, lits, src, srcProjected, inside⟩
          · rw [outside, builtin]; rfl
          · rw [inside]
            exact LiftGuard.projectSource_exports_builtin srcProjected builtin
        simp [linkExternal, builtin, isBuiltin]
  case sourceAt =>
    intro m index spc arity free found k mod ctx modAt ctxRun ctxAtom
    obtain ⟨k', mod', mc, src, modAt', mcAt, rfl, named, srcProjected, srcFound, -⟩ :=
      origin m index _ found
    -- the given module is the one whose atom the entry is keyed by
    have inside : k < real.plan.prog.modules.val.length := by
      rw [planProg]; exact (List.getElem?_eq_some_iff.mp modAt).1
    obtain ⟨modK, mcK, srcK, modKAt, mcKAt, namedK, srcKProjected, -, -, -⟩ :=
      prepared_at real.projects inside
    rw [planProg, modAt] at modKAt
    obtain rfl := Option.some.inj modKAt
    have atomK : mcK.mod_atom.val = mc.mod_atom.val := by
      rw [← context_atom ctxRun namedK, ctxAtom]
    obtain rfl : k = k' := by
      exact mod_atoms_distinct_of_tabled real.lifts real.prepares tabled modAt modAt' mcKAt mcAt atomK
    rw [modAt] at modAt'
    obtain rfl := Option.some.inj modAt'
    rw [srcProjected] at srcKProjected
    obtain rfl := Option.some.inj srcKProjected
    rw [← ctxAtom] at srcFound
    obtain ⟨fe, feMem, feIndex, fePc, sig⟩ := projectSource_fun srcProjected ctxRun srcFound
    simp only [FunSignature.mk.injEq] at sig
    exact ⟨fe, feMem, feIndex, fePc, sig.1, sig.2⟩
  case tables =>
    intro k mod modAt
    have inside : k < real.plan.prog.modules.val.length := by
      rw [planProg]; exact (List.getElem?_eq_some_iff.mp modAt).1
    obtain ⟨mod', -, src, modAt', -, -, srcProjected, -⟩ := prepared_at real.projects inside
    rw [planProg, modAt] at modAt'
    obtain rfl := Option.some.inj modAt'
    exact projectSource_tables srcProjected
  case reverse =>
    intro m index e' found
    rw [liftedFuns] at found
    -- the lifted entry is a boxed function `g` of module `m` whose FunT row has index `index`
    obtain ⟨g, n, pc, gRow, gMod, key, -, -, -, rfl⟩ := CoreToFullSsa.funs_some found
    obtain ⟨k, mod, mc, atK, mcAtom, -, fe, feMem, callee, labelAt, calleeId, feIndex, feFree⟩ :=
      LiftFunIndex.funIndexOf_some key
    rw [List.getElem?_zip_eq_some] at atK
    obtain ⟨modAtPlan, mcAt⟩ := atK
    have modAt : real.beam.modules.val[k]? = some mod := by rw [← planProg]; exact modAtPlan
    -- the function exists, so its id is below `NONE` (fewer than `2^32 - 1` functions)
    have realC : callee ≠ BeamcCore.Lift.ssa.program.NONE := by
      intro same
      have hv := congrArg UScalar.val same
      rw [calleeId] at hv
      obtain ⟨plan', prepared', -, functionsRun, -⟩ := LiftProgram.lift_program_tables real.lifts
      have fits := LiftFunctionCount.prepared_functions_fit prepared'
      have width := (LiftProgram.lift_program_functions_rows functionsRun).1
      have below : g.id.val < core.functions.val.length := (List.getElem?_eq_some_iff.mp gRow).1
      have none : (BeamcCore.Lift.ssa.program.NONE).val = 4294967295 := by
        unfold BeamcCore.Lift.ssa.program.NONE
        first | rfl | decide | simp [core.num.U32.MAX] | (simp [core.num.U32.MAX, UScalar.max]; rfl)
      omega
    -- the source side: the module's names keep the index, and its projected table has the FunT entry
    have inside : k < real.plan.prog.modules.val.length := (List.getElem?_eq_some_iff.mp modAtPlan).1
    obtain ⟨mod2, mc2, src, modAt2, mcAt2, named, srcProjected, rawFuns, -, rawNames⟩ :=
      prepared_at real.projects inside
    rw [modAtPlan] at modAt2
    obtain rfl := Option.some.inj modAt2
    rw [mcAt] at mcAt2
    obtain rfl := Option.some.inj mcAt2
    obtain ⟨_, prep⟩ := prepared_of_projects real.projects inside
    obtain ⟨mod3, mc3, modAt3, mcAt3, -, -, -, -, backward⟩ := prepared_unfold prep
    rw [modAtPlan] at modAt3
    obtain rfl := Option.some.inj modAt3
    rw [mcAt] at mcAt3
    obtain rfl := Option.some.inj mcAt3
    have tables := projectSource_tables srcProjected
    obtain ⟨ctx, ctxRun, ctxAtom⟩ := context_of_named (moduleLiterals real.link real.beam.modules.val k) named
    obtain ⟨e, srcFound⟩ := projectSource_fun_of_mem srcProjected ctxRun feMem
    obtain ⟨fe', fe'Mem, fe'Index, -, sig⟩ := projectSource_fun srcProjected ctxRun srcFound
    have same : fe' = fe := List.inj_on_of_nodup_map tables.funIdsUnique fe'Mem feMem fe'Index
    rw [same] at sig
    rw [ctxAtom] at srcFound
    have kept : ((LiftIndirect.closureNames mod mc).map Prod.swap).lookup fe.index.val = some fe.index.val := by
      apply LiftIndirect.lookup_unique
      · rw [List.map_map]; exact backward
      · refine List.mem_map.mpr ⟨(fe.index.val, fe.index.val), ?_, rfl⟩
        unfold LiftIndirect.closureNames
        refine List.mem_filterMap.mpr ⟨fe, feMem, ?_⟩
        simp only [Option.bind_eq_bind, labelAt, Option.bind_some, realC, ↓reduceIte]
    -- the lifted signature is the FunT's, as the forward direction reads it
    obtain ⟨e'', at'', sig''⟩ := closure_entry_of_tabled real.lifts real.prepares real.decoded tabled few ranges
      modAt mcAt feMem labelAt realC (tables.funs fe feMem).2.2
    rw [← feIndex, ← mcAtom] at found
    obtain rfl := Option.some.inj (at''.symm.trans found)
    refine ⟨e, ?_, sig.trans sig''.symm⟩
    rw [foldedFuns, ← mcAtom, ← feIndex, rawNames, kept, rawFuns]
    exact srcFound

/-- **`ClosureTablesF0`** (`CALL-RESOLVES` tables on the narrow build). -/
theorem closureTablesF0 : LiftF0Sites.ClosureTablesF0 := by
  intro World runtime core _inst real lifted folded setting allowed tailBif
  obtain ⟨_, _, few, ranges⟩ := Narrow.check_narrow_ok tailBif.narrow
  obtain ⟨_, _, t, ht, tge, -⟩ := Narrow.check_narrow_ok' tailBif.narrow
  exact closureTables_of_tabled setting (DecodeProj.first_untabled_module_ok ht tge) few
    (fun m member => (ranges m member).1) tailBif.exportsNotBuiltin

end BeamcProofs.Top.LiftHopGeneric
