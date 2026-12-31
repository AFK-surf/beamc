import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftCalleeEntry
import BeamcProofs.Top.F0.External

/-!
# The entry of an indirect callee is a callee entry (`CALLEE-ENTRY-INDIRECT`, export branch)

A closure or `apply` call resolves its callee at run time (`LiftIndirect.Resolution`): an `apply`
of `m:f` and a closure of the exported fun `fun m:f/a` both enter the export `m:f/a`'s PC
(`applyEntry`, `exportEntry`); a local closure enters its fun-table entry (`localEntry`). The
call sites of `Top/LiftB0FunCalls` take the two resolutions (source and target, the same callee and
values) and need the pair of entered frames to be a `CalleeEntry`.

For the export branch the target's export table has a function at `m:f/a` only where the link
exports it (`lifted_exports_function`: the external part has no code), so the source and target
PCs are those of `ImportResolvesExport` (`importResolvesExport_real`) and `calleeEntry_real`
(#1553) applies. `calleeEntry_of_resolutions` covers every `.enter` pair: the export branch here,
the local-closure branch through the named premise `LocalEntry` (the fun-table entry's
`CalleeEntry`).
-/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink)

open private extendedProgram from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout findEntry)

/-- **The linked target's export table has code only where the link exports.** A function at
`m:n/a` comes from the export row the link selects (the external part has no code). -/
theorem lifted_exports_function {core : ssa.SsaProgram} {external : Exports}
    {lifted : LiftSsaExt.Program} {funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (projected : LiftSsaExt.program core external funIndex = some lifted)
    (outside : BeamcProofs.Opt.Extracted.ScalarPost.ExternalWithoutCode external) {m n a pc : Nat}
    (found : lifted.tables.exports m n a = .function pc) :
    ∃ id, (programLink (funIndex := none) core).exportId m n a = some id ∧ findEntry (moduleLayout core m) id = some pc := by
  have read : ∀ (link : Opt.Extracted.CoreToFullSsa.Link),
      link = programLink core funIndex →
      (match link.exportId m n a with
        | some id => ((findEntry (moduleLayout core m) id).map Export.function).getD .undefined
        | none => external m n a) = .function pc →
      ∃ id, (programLink (funIndex := none) core).exportId m n a = some id ∧ findEntry (moduleLayout core m) id = some pc := by
    intro link e h
    subst e
    split at h
    · rename_i id selected
      cases entry : findEntry (moduleLayout core m) id with
      | none => rw [entry] at h; cases h
      | some pc' =>
        rw [entry] at h
        simp only [Option.map_some, Option.getD_some, Export.function.injEq] at h
        exact ⟨id, selected, by rw [entry, h]⟩
    · exact absurd h (outside m n a pc)
  unfold LiftSsaExt.program at projected
  split at projected
  · rename_i old existing
    cases projected
    unfold Opt.Extracted.CoreToFullSsa.program at existing
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at existing
    obtain ⟨_, _, existing⟩ := existing
    cases existing
    exact read _ rfl found
  · unfold extendedProgram at projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨_, _, projected⟩ := projected
    cases projected
    exact read _ rfl found

/-- **The export branch of an indirect call**: both tables resolve `m:f/a` (`a` the number of
`values`) to a function, so the entered frames are a `CalleeEntry` (`calleeEntry_real`). -/
theorem calleeEntry_export_resolved (exports : ExportEntryF0) (unique : UniqueIds)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (notBuiltin : ∀ m n a id, (programLink (funIndex := none) core).exportId m n a = some id →
      real.link.builtin m n a = false)
    {m f spc tpc : Nat} {values : List FullVal}
    (sourceExport : folded.tables.exports m f values.length = .function spc)
    (targetExport : lifted.tables.exports m f values.length = .function tpc) :
    LiftMixed.CalleeEntry core lifted ⟨⟨m, spc⟩, fun i => values[i]?, [], none⟩
      ⟨⟨m, tpc⟩, fun i => values[i]?, [], none⟩ := by
  obtain ⟨id, selected, -⟩ :=
    lifted_exports_function setting.links (BeamcProofs.Top.linkExternal_outside real.link) targetExport
  obtain ⟨spc', tpc', resolves⟩ := importResolvesExport_real unique setting notBuiltin selected
  have sameS : spc' = spc := by
    have := resolves.2.2.1.symm.trans sourceExport
    exact Export.function.inj this
  have sameT : tpc' = tpc := by
    have := resolves.2.2.2.symm.trans targetExport
    exact Export.function.inj this
  subst sameS sameT
  exact calleeEntry_real exports unique setting codeFits resolves values rfl

/-- **The entry of a function at a label is a `CalleeEntry`** (the second half of
`calleeEntry_real`, for any callee whose entry is a `label`: an export, or a lambda through the fun
tables). A function `g` of module `m`, linked at `tpc`, whose row `info` was registered from the
`func_info` before the label at `info_idx + 1` (the source's PC `spc` of that label), with an
arity that fits the entry setup, entered with `values` (as many as its arity). -/
theorem calleeEntry_of_label
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (unique : UniqueIds)
    {m spc tpc a : Nat} {g : ssa.SsaFunction} {info : ssa.program.FuncInfo}
    {mod : beamc_core.beam.BeamModule} {ctx : Frontend.Context}
    (calleeAt : (programLink (funIndex := none) core).callee g.id = some (g, tpc)) (gMod : g.mod_atom.val = m)
    (infoAt : real.plan.ctx.funcs.val[g.id.val]? = some info)
    (modAt : real.beam.modules.val[info.module.val]? = some mod)
    (ctxRun : Frontend.moduleContext real.link mod (moduleLiterals real.link real.beam.modules.val info.module.val) =
      some ctx)
    (ctxAtom : ctx.modAtom = g.mod_atom.val)
    (labelPc : ctx.offsets[info.info_idx.val + 1]? = some spc)
    (entryLabelOp : ∃ ins : beamc_core.beam.BeamInstr, mod.code.val[info.info_idx.val + 1]? = some ins ∧
      ins.opcode = beamc_core.beam.opcodes.OP_LABEL)
    (arity : info.arity.val = a) (small : a ≤ 1026) (values : List FullVal) (width : values.length = a) :
    LiftMixed.CalleeEntry core lifted ⟨⟨m, spc⟩, fun i => values[i]?, [], none⟩
      ⟨⟨m, tpc⟩, fun i => values[i]?, [], none⟩ := by
  obtain ⟨gAt, -, -⟩ := programLink_callee_parts calleeAt
  obtain ⟨linked, entry, initialized, params, args, before, scheduled, total, allocated, arguments, installed,
    planned, jump, stopEq, info', infoAt', readyFi, moduleAt'⟩ := LiftMixed.real_linked_lift setting gAt
  obtain rfl : info = info' := Option.some.inj (infoAt.symm.trans infoAt')
  obtain rfl : linked.input.m = mod := Option.some.inj (moduleAt'.symm.trans modAt)
  have small' : linked.ready.fi.arity.val ≤ 1026 := by
    rw [readyFi, arity]; exact small
  obtain ⟨argsLen, argsWidth, regsEmpty⟩ :=
    entryLift_setup_arity linked small' allocated arguments installed planned
  have mem := linked_module_mem setting linked
  have paramsDistinct := entryLift_paramsDistinct linked (by
    have h := linked.fits.1
    have max : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    omega)
  have placed := LiftSsaExt.module_function_at_of_callee (unique core real) calleeAt
  have nextPc : ctx.offsets[linked.ready.fi.info_idx.val + 2]? = some (spc + 1) := by
    obtain ⟨insL, atL, opL⟩ := entryLabelOp
    have atLabel := labelPc
    rw [moduleContext_offsets ctxRun] at atLabel ⊢
    rw [readyFi]
    exact offsets_label_next atLabel atL opL
  obtain ⟨reached, ⟨count, landing⟩, pending⟩ := LiftMixed.boot_pending linked allocated arguments installed
    planned jump stopEq linked.rows setting.links calleeAt placed (moduleContext_module ctxRun)
    ctxAtom
    (fun src named => by
      rw [setting.prog] at named
      obtain rfl := Option.some.inj named
      exact ⟨info.module.val, modAt, ctxRun⟩)
    (by rw [readyFi]; exact labelPc) nextPc
    (entryLift_entryBlock (fun _ _ h => Frontend.check_labels_defs h) setting codeFits linked
      (by rw [readyFi]; exact entryLabelOp))
    (entryLift_width linked (codeFits _ mem))
    (entryLift_sized linked allocated arguments installed planned jump) paramsDistinct
    argsWidth regsEmpty values (by rw [argsLen, readyFi, arity, width])
  rw [gMod] at landing pending
  exact ⟨reached, count, landing, .inr pending, fun _ none => by cases none⟩

/-- The local-closure branch, as a named premise: a local fun both fun tables resolve (the source
at `spc`, the target at `tpc`), entered with its explicit values and captures (`arity + free`
values, as `Resolution.localEntry` passes them), is a callee entry.
-/
def LocalEntry (core : ssa.SsaProgram) [LiftMixed.ProgOf core] (lifted : LiftSsaExt.Program)
    (folded : LiftGuard.SourceProgram) : Prop :=
  ∀ (m index spc tpc arity free : Nat) (args : List FullVal), args.length = arity + free →
    folded.tables.funs m index = some ⟨spc, ⟨arity, free⟩⟩ →
    lifted.tables.funs m index = some ⟨tpc, ⟨arity, free⟩⟩ →
    LiftMixed.CalleeEntry core lifted ⟨⟨m, spc⟩, fun i => args[i]?, [], none⟩
      ⟨⟨m, tpc⟩, fun i => args[i]?, [], none⟩

/-- **`CALLEE-ENTRY-INDIRECT`**: the frames two resolutions of one indirect call enter (the source
in the folded program's tables, the target in the lifted program's, the same callee and values)
are a `CalleeEntry`. The export branches (`apply`, exported fun) are proved; the local-closure
branch is `LocalEntry`. -/
theorem calleeEntry_of_resolutions (exports : ExportEntryF0) (unique : UniqueIds)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (notBuiltin : ∀ m n a id, (programLink (funIndex := none) core).exportId m n a = some id →
      real.link.builtin m n a = false)
    (localEntry : LocalEntry core lifted folded)
    {values : List FullVal} {callee : LiftIndirect.Callee} {entry targetEntry : Point}
    {passed : List FullVal}
    (sourceResolves : LiftIndirect.Resolution runtime folded.tables.exports folded.tables.funs values callee
      (.enter entry passed))
    (targetResolves : LiftIndirect.Resolution runtime lifted.tables.exports lifted.tables.funs values callee
      (.enter targetEntry passed)) :
    LiftMixed.CalleeEntry core lifted ⟨entry, fun i => passed[i]?, [], none⟩
      ⟨targetEntry, fun i => passed[i]?, [], none⟩ := by
  cases sourceResolves with
  | applyEntry _ hs =>
    cases targetResolves with
    | applyEntry _ ht => exact calleeEntry_export_resolved exports unique setting codeFits notBuiltin hs ht
  | exportEntry _ hs =>
    cases targetResolves with
    | exportEntry _ ht => exact calleeEntry_export_resolved exports unique setting codeFits notBuiltin hs ht
  | localEntry hs =>
    cases targetResolves with
    | localEntry ht => exact localEntry _ _ _ _ _ _ _ (List.length_append ..) hs ht

/-- `calleeEntry_of_resolutions` for a call both sides unwrap as `erlang:apply/2,3` into an entry
(`APPLY-VIA-CALLFUN`): `unwrapApply` reads only the runtime and the values, so both sides unwrap
to the same call; its export or local fun entry is a callee entry as a resolved one is. -/
theorem calleeEntry_of_unwraps (exports : ExportEntryF0) (unique : UniqueIds)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (notBuiltin : ∀ m n a id, (programLink (funIndex := none) core).exportId m n a = some id →
      real.link.builtin m n a = false)
    (localEntry : LocalEntry core lifted folded)
    {m f cost cost' : Nat} {evs evs' : Trace} {values : List FullVal} {entry targetEntry : Point}
    {passed : List FullVal}
    (hs : LiftIndirect.Unwraps runtime folded.tables.exports folded.tables.funs m f values cost evs
      (.enter entry passed))
    (ht : LiftIndirect.Unwraps runtime lifted.tables.exports lifted.tables.funs m f values cost' evs'
      (.enter targetEntry passed)) :
    LiftMixed.CalleeEntry core lifted ⟨entry, fun i => passed[i]?, [], none⟩
      ⟨targetEntry, fun i => passed[i]?, [], none⟩ := by
  generalize hOut : (LiftIndirect.Outcome.enter entry passed) = out at hs
  generalize hOut' : (LiftIndirect.Outcome.enter targetEntry passed) = out' at ht
  cases hs with
  | function us fs =>
    cases hOut
    cases ht with
    | function ut ft =>
      cases hOut'
      rw [us] at ut
      cases ut
      exact calleeEntry_export_resolved exports unique setting codeFits notBuiltin fs ft
    | localEntry ut _ _ _ => rw [us] at ut; cases ut
    | builtin _ _ => cases hOut'
    | undefined _ _ => cases hOut'
    | localBadArity _ _ => cases hOut'
    | raise _ => cases hOut'
    | localUnresolved _ _ _ => cases hOut'
  | @localEntry funVal m' index ar c captures xs ev e us arity es sig =>
    cases hOut
    cases ht with
    | function ut _ => rw [us] at ut; cases ut
    | @localEntry funVal2 m2 index2 ar2 c2 captures2 xs2 ev2 e' ut arity' et sig' =>
      rw [us] at ut
      cases ut
      cases hOut'
      have shape : e = ⟨e.pc, ⟨ar, captures.length⟩⟩ := by
        cases e; simp only at sig; rw [sig]
      have shape' : e' = ⟨e'.pc, ⟨ar, captures.length⟩⟩ := by
        cases e'; simp only at sig'; rw [sig']
      rw [shape] at es
      rw [shape'] at et
      exact localEntry _ _ _ _ _ _ _ (by simp [arity]) es et
    | builtin _ _ => cases hOut'
    | undefined _ _ => cases hOut'
    | localBadArity _ _ => cases hOut'
    | raise _ => cases hOut'
    | localUnresolved _ _ _ => cases hOut'
  | builtin _ _ => cases hOut
  | undefined _ _ => cases hOut
  | localBadArity _ _ => cases hOut
  | raise _ => cases hOut
  | localUnresolved _ _ _ => cases hOut

/-- `calleeEntry_of_unwraps` on the two resolutions. -/
theorem calleeEntry_of_unwrapped (exports : ExportEntryF0) (unique : UniqueIds)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (notBuiltin : ∀ m n a id, (programLink (funIndex := none) core).exportId m n a = some id →
      real.link.builtin m n a = false)
    (localEntry : LocalEntry core lifted folded)
    {values : List FullVal} {callee : LiftIndirect.Callee} {entry targetEntry : Point}
    {passed : List FullVal} {cost cost' : Nat} {evs evs' : Trace}
    (sourceResolves : LiftIndirect.Resolution runtime folded.tables.exports folded.tables.funs values callee
      (.unwrapped cost evs (.enter entry passed)))
    (targetResolves : LiftIndirect.Resolution runtime lifted.tables.exports lifted.tables.funs values callee
      (.unwrapped cost' evs' (.enter targetEntry passed))) :
    LiftMixed.CalleeEntry core lifted ⟨entry, fun i => passed[i]?, [], none⟩
      ⟨targetEntry, fun i => passed[i]?, [], none⟩ := by
  cases sourceResolves with
  | appliedUnwrap _ hs =>
    cases targetResolves with
    | appliedUnwrap _ ht =>
      exact calleeEntry_of_unwraps exports unique setting codeFits notBuiltin localEntry hs ht
  | closureUnwrap _ hs =>
    cases targetResolves with
    | closureUnwrap _ ht =>
      exact calleeEntry_of_unwraps exports unique setting codeFits notBuiltin localEntry hs ht

end BeamcProofs.Top.LiftHopGeneric
