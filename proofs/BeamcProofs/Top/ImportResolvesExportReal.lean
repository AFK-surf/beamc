import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.ImportResolvesExportTerm
import BeamcProofs.Top.ExportOrigin

/-!
# `ImportResolvesExport` for a real lifter output

When the link's `exportId` names a function for `m:f/n` (for an import the lifter resolves to
`Callee::Direct callee`, the narrow build's `DirectImportsExported` check), that function is named
`m:f`, both export tables of the lift hop take `m:f/n` as it (the target at the function's entry,
the source at its export PC), and so `ImportResolvesExport` holds, given that the program's exports
are no builtins (`EXPORTS-NOT-BUILTIN`, `exportsNotBuiltin_narrow` on a certified run).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink programExt programLink_exportId)

open private extendedProgram from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout findEntry)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- **The id the linker selects for a core export is a function of that name**, for the lifter's
output: the function at index `id` has id `id`, module atom `m` and function atom `n`
(`EntriesRun.export_function_of_lift` with the function atom). -/
theorem export_function_named_of_lift {beam : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    {m n a : Nat} {id : ssa.FuncId} (selected : (programLink (funIndex := none) core).exportId m n a = some id) :
    ∃ f info, core.functions.val[id.val]? = some f ∧ f.id = id ∧ f.mod_atom.val = m ∧ f.fun_atom.val = n ∧
      plan.ctx.funcs.val[id.val]? = some info := by
  obtain ⟨plan', prepared, _, functionsRun, _, _, ⟨rows, rowsRun, visibleRun⟩, _⟩ :=
    LiftProgram.lift_program_tables lifts
  have samePlan : plan' = plan := by
    rw [prepares] at prepared
    have e := Result.ok_injective prepared
    injection e with e
    exact e.symm
  subst samePlan
  obtain ⟨len, ordered⟩ := BeamcProofs.Opt.Extracted.ProgramTables.export_rows_in_order rowsRun
  rw [programLink_exportId] at selected
  obtain ⟨⟨moduleAtom, functionAtom, arity, fid⟩, member, selectedRow⟩ :=
    List.exists_of_findSome?_eq_some selected
  rw [LiftVisibleExports.visible_exports_filter visibleRun] at member
  have inRows : (moduleAtom, functionAtom, arity, fid) ∈ rows.val := by
    simpa only [BeamcProofs.Ssa.deref_val] using (List.mem_filter.mp member).1
  change (if moduleAtom.val = m ∧ functionAtom.val = n ∧ arity.val = a
    then some fid else none) = some id at selectedRow
  split at selectedRow
  case isFalse => simp at selectedRow
  rename_i requested
  cases Option.some.inj selectedRow
  obtain ⟨i, inside, atRow⟩ := List.getElem_of_mem inRows
  obtain ⟨key, fid', info, mc, _, infoAt, mcAt, row⟩ := ordered i (len ▸ inside)
  simp only [BeamcProofs.Ssa.deref_val] at infoAt mcAt
  rw [List.getElem?_eq_getElem inside, atRow] at row
  simp only [Option.some.injEq, Prod.mk.injEq] at row
  obtain ⟨hmod, hfun, -, rfl⟩ := row
  obtain ⟨width, lifted⟩ := LiftProgram.lift_program_functions_rows functionsRun
  have below : id.val < core.functions.val.length := by
    rw [width]
    exact (List.getElem?_eq_some_iff.mp infoAt).1
  let index : Usize := UScalar.cast .Usize id
  have number : index.val = id.val := BeamcProofs.Ssa.cast_usize id
  have roundtrip : UScalar.cast .U32 index = id := by
    apply UScalar.eq_of_val_eq
    simp [index]
  have fAt : core.functions.val[index.val]? = some core.functions.val[id.val] := by
    rw [number]; exact List.getElem?_eq_getElem below
  obtain ⟨_, _, run, _⟩ := lifted index _ fAt
  rw [roundtrip] at run
  obtain ⟨info', _, mc', infoAt', _, mcAt', sameId, sameModule, sameFunction, _⟩ :=
    LiftFunction.lift_function_metadata run
  rw [infoAt] at infoAt'
  cases Option.some.inj infoAt'
  rw [mcAt] at mcAt'
  cases Option.some.inj mcAt'
  refine ⟨_, info, List.getElem?_eq_getElem below, sameId, ?_, ?_, infoAt⟩
  · rw [sameModule, ← requested.1, hmod]
  · rw [sameFunction, ← requested.2.1, hfun]

/-- The linked target's export table at a name the link exports is that function's entry. -/
theorem lifted_exports_of_some {core : ssa.SsaProgram} {external : Exports} {lifted : LiftSsaExt.Program}
    (projected : LiftSsaExt.program core external funIndex = some lifted) {m n a : Nat} {id : ssa.FuncId}
    (selected : (programLink (funIndex := none) core).exportId m n a = some id) {pc : Nat}
    (entry : findEntry (moduleLayout core m) id = some pc) :
    lifted.tables.exports m n a = .function pc := by
  unfold LiftSsaExt.program at projected
  split at projected
  · rename_i old existing
    cases projected
    unfold Opt.Extracted.CoreToFullSsa.program at existing
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at existing
    obtain ⟨_, _, existing⟩ := existing
    cases existing
    simp [LiftSsaExt.Program.tables, BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_exportId_table, selected, entry]
  · unfold extendedProgram at projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨_, _, projected⟩ := projected
    cases projected
    simp [LiftSsaExt.Program.tables, BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_exportId_table, selected, entry]

/-- A row the core's export table selects is not shadowed: the table is `visible_exports`'s
(`BootExportNarrow.exportId_not_shadowed`, below the `Top.General` boundary). -/
theorem exportId_not_shadowed_of_lift {beam : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    {m n a : Nat} {id : ssa.FuncId}
    (hid : (programLink (funIndex := none) core).exportId m n a = some id) :
    ∃ q ∈ core.exports.val, q.1.val = m ∧ q.2.1.val = n ∧ q.2.2.1.val = a ∧
      ¬ LiftVisibleExports.ShadowedAt mode (alloc.vec.Vec.deref core.atom_table) q := by
  obtain ⟨plan, -, -, -, atoms, -, ⟨rows, -, visibleRun⟩, -⟩ :=
    LiftProgram.lift_program_tables lifts
  rw [programLink_exportId] at hid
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

/-- **`EXPORTS-NOT-BUILTIN` of a real output** whose modules export no unshadowed override name (`overrides`): with
the runtime's builtins exactly the BIF-first table, a name the link exports is no builtin. -/
theorem exportsNotBuiltin_of_overrides {core : ssa.SsaProgram} (real : RealLift core)
    (overrides : ∀ m ∈ real.beam.modules.val, ∀ e ∈ m.exports.val, ∀ (mn fn : String) (s1 s3 : Str),
      m.atoms.val[0]? = some mn → m.atoms.val[e.fun_atom.val]? = some fn →
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref mn = ok s1 →
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref fn = ok s3 →
      BeamcCore.Lift.ssa.program.override_unshadowed s1 s3 e.arity = ok false)
    (exact : LiftVisibleExports.BifFirstExactN real.link real.link.names) :
    ∀ m n a id, (programLink (funIndex := none) core).exportId m n a = some id → real.link.builtin m n a = false := by
  intro m n a id hid
  have modFit := LiftHopGeneric.modules_fit real.projects
  obtain ⟨plan', prepared', planProg, _⟩ := LiftProgram.lift_program_tables real.lifts
  have samePlan : plan' = real.plan := by
    rw [real.prepares] at prepared'
    have e := Result.ok_injective prepared'
    injection e with e
    exact e.symm
  subst samePlan
  rw [planProg] at modFit
  obtain ⟨k, mod, mc, modAt, mcAt, mcAtom, named0, e, eMem, named, arity⟩ :=
    BootExportNarrow.core_export_origin BootExportNarrow.labelsUniqueF0 real.lifts real.prepares real.decoded
      modFit real.linkNames (LiftFunctionCount.lift_program_ids_nodup real.lifts) hid
  obtain ⟨q, -, hm, hn, ha, notShadowed⟩ := exportId_not_shadowed_of_lift real.lifts hid
  cases builtin : real.link.builtin m n a
  · rfl
  exfalso
  obtain ⟨⟨dm, df, ua, ⟨sm, sf, uaEq, smAt, sfAt, dmRun, dfRun⟩, first⟩, -, notBoot⟩ := (exact m n a).1 builtin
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
  · rw [BeamcProofs.Ssa.deref_val, ← real.linkNames, hm]; exact smAt
  · rw [BeamcProofs.Ssa.deref_val, ← real.linkNames, hn]; exact sfAt
  · have : q.2.2.1 = e.arity := UScalar.eq_of_val_eq (by rw [ha, arity])
    rw [this]
    rcases first with resolves | override
    · exact LiftExportShadowed.export_shadowed_mode_of_shadowed
        (LiftExportShadowed.export_shadowed_of_resolves resolves)
    · -- an OTP boot export-first name stays exported, and the linkage reads it as no builtin
      rcases LiftExportShadowed.override_shadowed_of_unshadowed_false
          (overrides mod (List.mem_of_getElem? modAt)
            e eMem sm sf dm df mLocal fLocal dmRun dfRun) override with shadowed | boot
      · exact shadowed
      · exact (notBoot ⟨dm, df, e.arity, ⟨sm, sf, uaEq, smAt, sfAt, dmRun, dfRun⟩, boot⟩).elim

/-- **`EXPORTS-NOT-BUILTIN` of a real narrow output** (`exportsNotBuiltin_narrow`, stated over
`RealLift`): with the runtime's builtins exactly the BIF-first table, a name the link exports is
no builtin. -/
theorem exportsNotBuiltin_real {core : ssa.SsaProgram} (real : RealLift core) (unique : UniqueIds)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ()))
    (exact : LiftVisibleExports.BifFirstExactN real.link real.link.names) :
    ∀ m n a id, (programLink (funIndex := none) core).exportId m n a = some id → real.link.builtin m n a = false :=
  exportsNotBuiltin_of_overrides real (NarrowFacts.noOverrideExport_of_check narrow) exact

/-- **`ImportResolvesExport` of a real lifter output.** A name `m:f/n` the link exports as
`callee` is resolved by both export tables to that function, given that exported names are no
builtins. -/
theorem importResolvesExport_real (unique : UniqueIds)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    (notBuiltin : ∀ m n a id, (programLink (funIndex := none) core).exportId m n a = some id → real.link.builtin m n a = false)
    {m f n : Nat} {callee : ssa.FuncId} (selected : (programLink (funIndex := none) core).exportId m f n = some callee) :
    ∃ sourcePc targetPc, ImportResolvesExport core folded lifted m f n callee sourcePc targetPc := by
  -- the target: the export's function at its entry
  obtain ⟨g, _, gAt, gid, gMod, gFun, _⟩ := export_function_named_of_lift real.lifts real.prepares selected
  obtain ⟨tpc, calleeAt⟩ := Opt.Extracted.CoreToFullSsa.programLink_callee_of_function gAt gid
  obtain ⟨-, -, entry⟩ := programLink_callee_parts calleeAt
  rw [gMod] at entry
  -- the source: the export of the same name
  obtain ⟨spc, sourceExport⟩ := BootExportNarrow.core_export_source BootExportNarrow.labelsUniqueF0
    real.lifts real.prepares real.decoded real.projects real.linkNames (unique core real) selected
    (notBuiltin _ _ _ _ selected)
  refine ⟨spc, tpc, selected, ⟨g, calleeAt, gMod, gFun⟩, ?_, lifted_exports_of_some setting.links selected entry⟩
  rw [setting.fold]
  exact sourceExport

end BeamcProofs.Top
