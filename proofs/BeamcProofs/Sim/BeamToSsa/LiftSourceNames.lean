import BeamcProofs.Sim.BeamToSsa.LiftIndirect

namespace BeamcProofs.Sim.BeamToSsa.LiftSourceNames

open Aeneas.Std BeamcCore.Opt Spec FullMachine LiftGuard LiftIndirect

abbrev Names := List (Nat × Nat)
abbrev ModuleNames := Nat → Names
abbrev Plan := BeamcCore.Lift.ssa.program.LiftPlan

/-- Install a projected source module beside the closure names from its
actual prepared module context. The two atom tables must select the same
module identifier. -/
def preparedModule (link : Frontend.Linkage) (plan : Plan)
    (literals : Nat → List (Option FullVal)) (index : Nat) :
    Option (Nat × (SourceProgram × Names)) := do
  let m ← plan.prog.modules.val[index]?
  let mc ← plan.ctx.mods.val[index]?
  let atom ← Frontend.atomId link m 0
  if atom ≠ mc.mod_atom.val then none else
    let source ← projectSource link m (literals index)
    let names := closureNames m mc
    if (names.map Prod.fst).Nodup ∧ (names.map Prod.snd).Nodup then
      some (atom, source, names)
    else none

theorem prepared_module_at {link : Frontend.Linkage} {plan : Plan}
    {literals : Nat → List (Option FullVal)} {index : Nat}
    {m : beamc_core.beam.BeamModule} {mc : ssa.program.ModCtx} {p : SourceProgram}
    (moduleAt : plan.prog.modules.val[index]? = some m)
    (contextAt : plan.ctx.mods.val[index]? = some mc)
    (named : Frontend.atomId link m 0 = some mc.mod_atom.val)
    (sourceProjected : projectSource link m (literals index) = some p)
    (forward : ((closureNames m mc).map Prod.fst).Nodup)
    (backward : ((closureNames m mc).map Prod.snd).Nodup) :
    preparedModule link plan literals index = some (mc.mod_atom.val, p, closureNames m mc) := by
  simp [preparedModule, moduleAt, contextAt, named, sourceProjected, forward, backward]

theorem prepared_module_no_alias {link : Frontend.Linkage} {plan : Plan}
    {literals : Nat → List (Option FullVal)} {index module : Nat}
    {p : SourceProgram} {names : Names}
    (row : preparedModule link plan literals index = some (module, p, names)) :
    (names.map Prod.fst).Nodup ∧ (names.map Prod.snd).Nodup := by
  unfold preparedModule at row
  obtain ⟨_, _, row⟩ := Option.bind_eq_some_iff.mp row
  obtain ⟨_, _, row⟩ := Option.bind_eq_some_iff.mp row
  obtain ⟨_, _, row⟩ := Option.bind_eq_some_iff.mp row
  split at row
  · cases row
  · obtain ⟨_, _, row⟩ := Option.bind_eq_some_iff.mp row
    dsimp only at row
    split at row
    · obtain ⟨_, _, rfl⟩ := Prod.mk.inj (Option.some.inj row)
      assumption
    · cases row

private def code (p : SourceProgram) (module : Nat) : Array SourceInstruction :=
  match p with
  | .reference old => (old.code module).map .reference
  | .extended _ rows => rows module

/-- The declared native records of every module of the plan, by module atom and record name
(each module's `Recs` chunk, as `Frontend.Context.layoutNamed` reads it).
Closed world: OTP resolves a `{M, N}` creation against the modules loaded at run time; the
reference resolves it against every module of the program, as if all of them were loaded. -/
def programRecords (link : Frontend.Linkage) (plan : Plan) (literals : Nat → List (Option FullVal))
    (modAtom nameAtom : Nat) : Option RecordLayout :=
  (List.range plan.prog.modules.val.length).findSome? fun i => do
    let m ← plan.prog.modules.val[i]?
    let ctx ← Frontend.moduleContext link m (literals i)
    if ctx.modAtom = modAtom then ctx.layoutNamed nameAtom else none

/-- Whether an instruction is a record creation still waiting for the program's declarations. -/
def isPending : SourceInstruction → Bool
  | .reference (.exec (.createRecordPending ..) ..) => true
  | _ => false

/-- Resolve a pending `{M, N}` creation against the whole program's declarations: the exported
declaration of `(M, N)`, or `none` (`{badrecord, {M, N}}`) when there is none. Every other
instruction is unchanged. -/
def resolveRecords (table : Nat → Nat → Option RecordLayout) : SourceInstruction → SourceInstruction
  | .reference (.exec (.createRecordPending m n keys) args writes fail) =>
    .reference (.exec (.createRecord (Frontend.exportedLayout (table m n)) m n keys) args writes fail)
  | other => other

theorem resolveRecords_not_pending (table : Nat → Nat → Option RecordLayout)
    (instruction : SourceInstruction) : isPending (resolveRecords table instruction) = false := by
  cases instruction with
  | reference ins =>
    cases ins with
    | exec op args writes fail => cases op <;> rfl
    | _ => rfl
  | _ => rfl

theorem resolveRecords_of_not_pending (table : Nat → Nat → Option RecordLayout)
    {instruction : SourceInstruction} (settled : isPending instruction = false) :
    resolveRecords table instruction = instruction := by
  cases instruction with
  | reference ins =>
    cases ins with
    | exec op args writes fail =>
      cases op <;> first | rfl | (simp [isPending] at settled)
    | _ => rfl
  | _ => rfl

/-- **The lifter's shadowed names on linked names** (`ssa::bifs::export_shadowed`, the same
extracted function the lifter's `visible_exports` reads, `LiftVisibleExports.ShadowedN`): the
module and function atoms `m` / `f` name an OTP BIF, a direct-BIF override, or one of the
closed-world overrides beamrt never resolves to the export (`is_override_shadowed`), arity `a`. For an
OTP BIF, OTP's loader replaces a module's stub for the name with the BIF (`erlang:get_module_info/1,2`,
`erlang:apply/2,3`, ...), so the module's own export of the name is never a call or spawn target. The
set also holds 20 names OTP runs as Erlang code (17 `DIRECT_FAST_BIFS` such as
`erlang:system_monitor/0,1,2`, and `erlang:garbage_collect/1,2`, `erlang:hibernate/0`): for those the
module's export is replaced by beamc's builtin by design (TCB `META-LOAD`). -/
def bifShadowed (link : Frontend.Linkage) (m f a : Nat) : Bool :=
  match link.names[m]?, link.names[f]? with
  | some sm, some sf =>
    if h : a < 2 ^ UScalarTy.U32.numBits then
      let r : Aeneas.Std.Result Bool := do
        let dm ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm
        let df ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf
        BeamcCore.Lift.ssa.bifs.export_shadowed_mode BeamcCore.Lift.build_mode.CERTIFIED_BUILD dm df
          (UScalar.ofNatCore (ty := .U32) a h)
      match r.match with
      | .ok b => b
      | _ => false
    else false
  | _, _ => false

private def combine (link : Frontend.Linkage) (table : Nat → Nat → Option RecordLayout)
    (entries : List (Nat × (SourceProgram × Names))) :
    SourceProgram × ModuleNames :=
  let tables : FullBeam.Program := {
    code := fun _ => #[]
    atomTable := link.names
    exports := fun m f a =>
      -- A name the lifter shadows (`bifShadowed`, `visible_exports`) is not the module's export:
      -- it resolves as for a module outside the program, as in the lifted program's link
      -- (`linkExternal`). For an OTP BIF, OTP's loader replaces such stubs by the BIF (for the 17
      -- direct-BIF overrides of Erlang code beamc's builtin replaces them, TCB `META-LOAD`); a program's `erlang`
      -- module's `apply/2,3` stubs are never entered (beamrt unwraps `erlang:apply/2,3` before any
      -- export, `exports.rs:1593`; the reference semantics in `invokeExport`).
      match entries.lookup m with
      | some (p, _) =>
        if bifShadowed link m f a then (if link.builtin m f a then .builtin else .undefined)
        else p.tables.exports m f a
      | none => if link.builtin m f a then .builtin else .undefined
    funs := fun m id => (entries.lookup m).bind fun (p, _) => p.tables.funs m id
  }
  let source : SourceProgram := .extended tables fun m =>
    (((entries.lookup m).map fun (p, _) => code p m).getD #[]).map (resolveRecords table)
  (source, fun m => ((entries.lookup m).map Prod.snd).getD [])

/-- Link all projected modules from the same plan as the lifter. Program code
and closure name tables use the same module selection and retain source PCs.
An ambiguous module atom or an ambiguous reverse closure name is rejected. -/
def projectModules (link : Frontend.Linkage) (plan : Plan)
    (literals : Nat → List (Option FullVal)) : Option (SourceProgram × ModuleNames) := do
  let entries ← (List.range plan.prog.modules.val.length).mapM (preparedModule link plan literals)
  if (entries.map Prod.fst).Nodup then some (combine link (programRecords link plan literals) entries)
  else none

/-- No pending record creation survives linking: every `{M, N}` creation of the projected
program names its declaration or raises `{badrecord, {M, N}}`. -/
theorem projectModules_no_pending {link : Frontend.Linkage} {plan : Plan}
    {literals : Nat → List (Option FullVal)} {raw : SourceProgram} {names : ModuleNames}
    (projected : projectModules link plan literals = some (raw, names))
    {point : Point} {instruction : SourceInstruction} (fetched : raw.fetch point = some instruction) :
    isPending instruction = false := by
  unfold projectModules at projected
  obtain ⟨rows, _, projected⟩ := Option.bind_eq_some_iff.mp projected
  split at projected
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj projected)
    simp only [combine, SourceProgram.fetch, Array.getElem?_map, Option.map_eq_some_iff] at fetched
    obtain ⟨original, _, rfl⟩ := fetched
    exact resolveRecords_not_pending _ original
  · cases projected

private theorem prepared_entry_lookup {link : Frontend.Linkage} {plan : Plan}
    {literals : Nat → List (Option FullVal)} {raw : SourceProgram} {names : ModuleNames}
    {i m : Nat} {source : SourceProgram} {entries : Names}
    (projected : projectModules link plan literals = some (raw, names))
    (inside : i < plan.prog.modules.val.length)
    (moduleRun : preparedModule link plan literals i = some (m, source, entries)) :
    raw.tables.funs m = source.tables.funs m ∧
      (∀ f a, raw.tables.exports m f a =
        if bifShadowed link m f a then (if link.builtin m f a then .builtin else .undefined)
        else source.tables.exports m f a) ∧ names m = entries ∧
      ∀ pc, raw.fetch ⟨m, pc⟩ =
        (source.fetch ⟨m, pc⟩).map (resolveRecords (programRecords link plan literals)) := by
  unfold projectModules at projected
  obtain ⟨rows, assembled, projected⟩ := Option.bind_eq_some_iff.mp projected
  split at projected
  · rename_i distinct
    have collected := List.mapM_eq_some_iff_forall₂.mp assembled
    have member : (m, source, entries) ∈ rows := by
      have inRange : i ∈ List.range plan.prog.modules.val.length := List.mem_range.mpr inside
      clear projected distinct assembled inside
      generalize List.range plan.prog.modules.val.length = indexes at collected inRange
      induction collected with
      | nil => simp at inRange
      | cons read _ ih =>
        rcases List.mem_cons.mp inRange with same | later
        · subst i
          rw [moduleRun] at read
          obtain rfl := Option.some.inj read
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih later)
    have found : rows.lookup m = some (source, entries) := by
      clear assembled collected projected
      induction rows with
      | nil => simp at member
      | cons row rest ih =>
        obtain ⟨atom, data⟩ := row
        simp only [List.map_cons, List.nodup_cons] at distinct
        rcases List.mem_cons.mp member with same | later
        · cases same
          simp
        · have different : m ≠ atom := by
            intro equal
            exact distinct.1 (equal ▸ List.mem_map.mpr ⟨_, later, rfl⟩)
          simp [List.lookup, beq_eq_false_iff_ne.mpr different, ih distinct.2 later]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj projected)
    refine ⟨by simp [SourceProgram.tables, found],
      fun f a => by simp [SourceProgram.tables, found], by simp [found], fun pc => ?_⟩
    cases source <;> simp [found, code, SourceProgram.fetch, Array.getElem?_map, Option.map_map]
  · cases projected

/-- The selected names and code come from the decoded module at the exact
production context index. -/
theorem project_module_at {link : Frontend.Linkage} {plan : Plan}
    {literals : Nat → List (Option FullVal)} {raw : SourceProgram} {names : ModuleNames}
    {i : Nat} {m : beamc_core.beam.BeamModule} {mc : ssa.program.ModCtx} {source : SourceProgram}
    (projected : projectModules link plan literals = some (raw, names))
    (moduleAt : plan.prog.modules.val[i]? = some m)
    (contextAt : plan.ctx.mods.val[i]? = some mc)
    (named : Frontend.atomId link m 0 = some mc.mod_atom.val)
    (sourceProjected : projectSource link m (literals i) = some source)
    (forward : ((closureNames m mc).map Prod.fst).Nodup)
    (backward : ((closureNames m mc).map Prod.snd).Nodup) :
    raw.tables.funs mc.mod_atom.val = source.tables.funs mc.mod_atom.val ∧
      (∀ f a, raw.tables.exports mc.mod_atom.val f a =
        if bifShadowed link mc.mod_atom.val f a then
          (if link.builtin mc.mod_atom.val f a then .builtin else .undefined)
        else source.tables.exports mc.mod_atom.val f a) ∧
      names mc.mod_atom.val = closureNames m mc ∧
      ∀ pc, raw.fetch ⟨mc.mod_atom.val, pc⟩ =
        (source.fetch ⟨mc.mod_atom.val, pc⟩).map (resolveRecords (programRecords link plan literals)) :=
  prepared_entry_lookup projected (List.getElem?_eq_some_iff.mp moduleAt).1
    (prepared_module_at moduleAt contextAt named sourceProjected forward backward)

def canonicalPrimitive (names : ModuleNames) : Prim → Option Prim
  | .makeFun (.local m index arity) =>
    ((names m).lookup index).map fun id => .makeFun (.local m id arity)
  | other => some other

/-- Rewrite the identity assigned by MAKE_FUN. The defining module
selects the name table, even for a closure created in another module. -/
def canonicalInstruction (names : ModuleNames) : SourceInstruction → SourceInstruction
  | .reference (.exec op args writes fail) =>
    ((canonicalPrimitive names op).map fun mapped => .reference (.exec mapped args writes fail)).getD .missingClosure
  | other => other

/-- Rebuild local function entries with the checked inverse names. -/
def canonicalModules (names : ModuleNames) (source : SourceProgram) : SourceProgram :=
  let tables : FullBeam.Program := { source.tables with
    funs := fun m id =>
      (((names m).map Prod.swap).lookup id).bind (source.tables.funs m) }
  .extended tables fun m => (code source m).map (canonicalInstruction names)

theorem canonical_fetch (names : ModuleNames) (source : SourceProgram) (point : Point) :
    (canonicalModules names source).fetch point = (source.fetch point).map (canonicalInstruction names) := by
  cases source <;> simp [canonicalModules, SourceProgram.fetch, code, Option.map_map]

theorem canonical_exports (names : ModuleNames) (source : SourceProgram) :
    (canonicalModules names source).tables.exports = source.tables.exports := rfl

theorem canonical_make_fun {source : SourceProgram} {names : ModuleNames}
    {point : Point} {m index id arity : Nat} {args : List FullBeam.Src} {dst : Nat}
    (fetched : source.fetch point = some (.reference (.exec (.makeFun (.local m index arity)) args [dst])))
    (named : (names m).lookup index = some id) :
    (canonicalModules names source).fetch point =
      some (.reference (.exec (.makeFun (.local m id arity)) args [dst])) := by
  have atCode : (code source point.modAtom)[point.pc]? =
      some (.reference (.exec (.makeFun (.local m index arity)) args [dst])) := by
    cases source <;> simpa [code, SourceProgram.fetch] using fetched
  simp [canonicalModules, canonicalInstruction, canonicalPrimitive, SourceProgram.fetch, atCode, named]

private theorem lookup_member {α : Type} {rows : List (Nat × α)} {key : Nat} {item : α}
    (found : rows.lookup key = some item) : (key, item) ∈ rows := by
  induction rows with
  | nil => simp at found
  | cons row rest ih =>
    obtain ⟨column, value⟩ := row
    simp only [List.lookup] at found
    split at found
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      obtain rfl := Option.some.inj found
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih found)

private theorem member_mapM {α β : Type} {map : α → Option β} {inputs : List α}
    {rows : List β} {row : β} (paired : List.Forall₂ (fun i o => map i = some o) inputs rows)
    (member : row ∈ rows) : ∃ i ∈ inputs, map i = some row := by
  induction paired with
  | nil => simp at member
  | cons ran _ ih =>
    rcases List.mem_cons.mp member with same | later
    · subst row
      exact ⟨_, List.mem_cons_self, ran⟩
    · obtain ⟨i, inInputs, eq⟩ := ih later
      exact ⟨i, List.mem_cons_of_mem _ inInputs, eq⟩

/-- A module outside the installed source table uses the linkage's
builtin registry. Its fallback agrees with the independently projected modules. -/
theorem project_external_export {link : Frontend.Linkage} {plan : Plan}
    {literals : Nat → List (Option FullVal)} {raw : SourceProgram} {names : ModuleNames}
    (projected : projectModules link plan literals = some (raw, names))
    {module function arity : Nat}
    (external : ∀ i < plan.prog.modules.val.length, ∀ source table,
      preparedModule link plan literals i ≠ some (module, source, table)) :
    raw.tables.exports module function arity =
      if link.builtin module function arity then .builtin else .undefined := by
  unfold projectModules at projected
  obtain ⟨rows, assembled, projected⟩ := Option.bind_eq_some_iff.mp projected
  split at projected
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj projected)
    cases found : rows.lookup module with
    | none => simp [SourceProgram.tables, found]
    | some entry =>
      obtain ⟨source, table⟩ := entry
      obtain ⟨i, inRange, row⟩ := member_mapM (List.mapM_eq_some_iff_forall₂.mp assembled) (lookup_member found)
      exact (external i (List.mem_range.mp inRange) source table row).elim
  · cases projected

theorem project_names_unambiguous {link : Frontend.Linkage} {plan : Plan}
    {literals : Nat → List (Option FullVal)} {raw : SourceProgram} {names : ModuleNames}
    (projected : projectModules link plan literals = some (raw, names)) (module : Nat) :
    ((names module).map Prod.fst).Nodup ∧ ((names module).map Prod.snd).Nodup := by
  unfold projectModules at projected
  obtain ⟨rows, assembled, projected⟩ := Option.bind_eq_some_iff.mp projected
  split at projected
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj projected)
    cases found : rows.lookup module with
    | none => simp [found]
    | some data =>
      obtain ⟨p, table⟩ := data
      have member := lookup_member found
      have collected := List.mapM_eq_some_iff_forall₂.mp assembled
      obtain ⟨_, _, row⟩ := member_mapM collected member
      simpa [found] using prepared_module_no_alias row
  · cases projected

theorem inverse_name {names : Names} {index id : Nat}
    (forward : names.lookup index = some id) (unambiguous : (names.map Prod.snd).Nodup) :
    (names.map Prod.swap).lookup id = some index := by
  have inverse : ((names.map Prod.swap).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using unambiguous
  exact LiftIndirect.lookup_unique inverse (List.mem_map.mpr ⟨(index, id), lookup_member forward, rfl⟩)

theorem canonical_fun_lookup {source : SourceProgram} {names : ModuleNames}
    {m index id : Nat} (forward : (names m).lookup index = some id)
    (unambiguous : ((names m).map Prod.snd).Nodup) :
    (canonicalModules names source).tables.funs m id = source.tables.funs m index := by
  change ((((names m).map Prod.swap).lookup id).bind (source.tables.funs m)) = _
  rw [inverse_name forward unambiguous]
  rfl

theorem canonical_fun_at {source : SourceProgram} {names : ModuleNames}
    {m index id : Nat} {entry : LocalFunEntry}
    (forward : (names m).lookup index = some id)
    (unambiguous : ((names m).map Prod.snd).Nodup)
    (atEntry : source.tables.funs m index = some entry) :
    (canonicalModules names source).tables.funs m id = some entry :=
  (canonical_fun_lookup forward unambiguous).trans atEntry

/-- Name resolution uses the same code address, arity and capture width.
The closure call event carries the identifier in the executing program's
namespace, while the call enters the identical body and arguments. -/
theorem canonical_local_call {World} {runtime : Runtime World} {source : SourceProgram}
    {names : ModuleNames} {s : State World} {m index id : Nat}
    {args captures : List FullVal} {entry : LocalFunEntry} (mode : CallMode)
    (forward : (names m).lookup index = some id)
    (unambiguous : ((names m).map Prod.snd).Nodup)
    (atEntry : source.tables.funs m index = some entry)
    (arity : entry.signature.arity = args.length)
    (width : entry.signature.captures = captures.length) :
    let canonical := (canonicalModules names source).tables
    let origin := source.tables
    let entered := enterCall (s.charge runtime 1).2 ⟨m, entry.pc⟩ (args ++ captures) mode
    callFun runtime origin.exports origin.funs s (.fn (.local m index args.length) captures) args mode =
      (entered.prepend [.evFunCall (.local m index args.length) args]).prepend (s.charge runtime 1).1 ∧
    callFun runtime canonical.exports canonical.funs s (.fn (.local m id args.length) captures) args mode =
      (entered.prepend [.evFunCall (.local m id args.length) args]).prepend (s.charge runtime 1).1 := by
  have signature : entry.signature = ⟨args.length, captures.length⟩ := by
    cases entry with
    | mk pc signature =>
      cases signature
      simp_all
  have mapped := canonical_fun_at (source := source) forward unambiguous atEntry
  exact ⟨by simp [callFun, atEntry, signature], by simp [callFun, mapped, signature]⟩

end BeamcProofs.Sim.BeamToSsa.LiftSourceNames
