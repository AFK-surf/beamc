import BeamcProofs.Top.LiftHopF0EntryAgree
import BeamcProofs.Top.ImportResolvesExportReal

/-!
# A called export's entry is a callee entry (`CalleeEntry`, F0)

A call that enters the program's export `m:f/a` (a tail `call_ext_only` resolved to a function of
the program, `IMPORT-RESOLVES-F0`'s export branch; an external call `call_ext` to another module,
Front B's L10) passes its values as the callee's X registers. The source enters the export's PC
`spc`, the target the linked function's entry `tpc`. As at the boot (`entryAgreeF0_of`), the
target runs the synthetic entry row into the block of the function's entry label, which is a
pending label placement of the source's entry (`LiftMixed.boot_pending`): a `CalleeEntry` of no
fixed width.
-/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcCore.Lift.ssa.lift (FnLift)

/-- **The entry of a function of the program is a `CalleeEntry`.** A function `g`, linked at `tpc`,
whose row `info` was registered from the `func_info` before the label at `info_idx + 1` of its module
(the source's PC `spc` of that label), entered with `values` (as many as its arity) in the X
registers. -/
theorem calleeEntry_of_function (facts : EntryLiftF0) (unique : UniqueIds)
    {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) (codeFits : F0CodeFits real)
    {g : BeamcCore.Opt.ssa.SsaFunction} {tpc spc a : Nat} {info : BeamcCore.Opt.ssa.program.FuncInfo}
    {mod : beamc_core.beam.BeamModule} {ctx : Frontend.Context}
    (calleeAt : (Opt.Extracted.CoreToFullSsa.programLink core).callee g.id = some (g, tpc))
    (infoAt : real.plan.ctx.funcs.val[g.id.val]? = some info)
    (modAt : real.beam.modules.val[info.module.val]? = some mod)
    (ctxRun : Frontend.moduleContext real.link mod (moduleLiterals real.link real.beam.modules.val info.module.val) =
      some ctx)
    (ctxAtom : ctx.modAtom = g.mod_atom.val)
    (labelPc : ctx.offsets[info.info_idx.val + 1]? = some spc)
    (infoInside : info.info_idx.val + 1 < mod.code.val.length)
    (entryLabelOp : ∃ ins : beamc_core.beam.BeamInstr, mod.code.val[info.info_idx.val + 1]? = some ins ∧
      ins.opcode = beamc_core.beam.opcodes.OP_LABEL)
    (arity : info.arity.val = a) (values : List FullVal) (width : values.length = a) :
    LiftMixed.CalleeEntry core lifted ⟨⟨g.mod_atom.val, spc⟩, fun i => values[i]?, [], none⟩
      ⟨⟨g.mod_atom.val, tpc⟩, fun i => values[i]?, [], none⟩ := by
  obtain ⟨gAt, -, -⟩ := programLink_callee_parts calleeAt
  obtain ⟨linked, entry, initialized, params, args, before, scheduled, total, allocated, arguments, installed,
    planned, jump, stopEq, info', infoAt', readyFi, moduleAt'⟩ := LiftMixed.real_linked_lift setting gAt
  obtain rfl : info = info' := Option.some.inj (infoAt.symm.trans infoAt')
  obtain rfl : linked.input.m = mod := Option.some.inj (moduleAt'.symm.trans modAt)
  have shape := facts runtime core real lifted folded setting allowed codeFits g linked
  obtain ⟨argsLen, argsWidth, regsEmpty⟩ := shape.setup entry initialized params args before scheduled total
    allocated arguments installed planned jump
  have placed := LiftSsaExt.module_function_at_of_callee (unique core real) calleeAt
  have codeF0 : ∀ ins ∈ linked.input.m.code.val, LiftF0Rows.F0Instr ins :=
    allowed _ (List.mem_of_getElem? modAt)
  have offsets := moduleContext_offsets ctxRun
  have spcEq : spc = info.info_idx.val + 1 := by
    rw [offsets, f0_offsets codeF0 (by omega)] at labelPc
    exact (Option.some.inj labelPc).symm
  have nextPc : ctx.offsets[linked.ready.fi.info_idx.val + 2]? = some (spc + 1) := by
    rw [offsets, readyFi, f0_offsets codeF0 (by omega), spcEq]
  obtain ⟨entryIns, entryAt, entryOp⟩ := entryLabelOp
  obtain ⟨reached, ⟨count, landing⟩, pending⟩ := LiftMixed.boot_pending linked allocated arguments installed
    planned jump stopEq shape.fits setting.links calleeAt placed (moduleContext_module ctxRun)
    ctxAtom
    (fun src named => by
      rw [setting.prog] at named
      obtain rfl := Option.some.inj named
      exact ⟨info.module.val, modAt, ctxRun⟩)
    (by rw [readyFi]; exact labelPc) nextPc (shape.entryBlock (by rw [readyFi]; exact ⟨entryIns, entryAt, entryOp⟩))
    shape.width
    (shape.sized _ _ _ _ _ _ _ allocated arguments installed planned jump) shape.paramsDistinct
    argsWidth regsEmpty values (by rw [argsLen, readyFi, arity, width])
  exact ⟨reached, count, landing, .inr pending, fun _ none => by cases none⟩

/-- **The entry of a called export is a `CalleeEntry`.** An export `m:f/a` both tables resolve to
`callee` (`ImportResolvesExport`, the source at `spc`, the target at `tpc`), entered with `values`
(as many as the arity) in the X registers (`calleeEntry_of_function`). -/
theorem calleeEntry_f0 (exports : ExportEntryF0) (facts : EntryLiftF0) (unique : UniqueIds)
    {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) (codeFits : F0CodeFits real)
    {m f a spc tpc : Nat} {callee : BeamcCore.Opt.ssa.FuncId}
    (resolves : ImportResolvesExport core folded lifted m f a callee spc tpc)
    (values : List FullVal) (width : values.length = a) :
    LiftMixed.CalleeEntry core lifted ⟨⟨m, spc⟩, fun i => values[i]?, [], none⟩
      ⟨⟨m, tpc⟩, fun i => values[i]?, [], none⟩ := by
  obtain ⟨hid, ⟨g, calleeAt, gMod, -⟩, sourceExport, -⟩ := resolves
  obtain ⟨gAt, gidVal, -⟩ := programLink_callee_parts calleeAt
  have gid : g.id = callee := UScalar.eq_of_val_eq gidVal
  obtain ⟨-, info, -, -, -, -, infoAt⟩ := export_function_named_of_lift real.lifts real.prepares hid
  have canonicalExport : real.canonical.tables.exports m f a = .function spc := by
    rw [setting.fold] at sourceExport
    exact sourceExport
  obtain ⟨arity, mod, ctx, modAt, ctxRun, ctxAtom, labelPc, infoInside, entryLabelOp⟩ :=
    exports core real _ _ _ spc callee info (unique core real) hid infoAt canonicalExport
  have linkedAt : (Opt.Extracted.CoreToFullSsa.programLink core).callee g.id = some (g, tpc) := by
    rw [gid]; exact calleeAt
  rw [← gid] at infoAt
  have entered := calleeEntry_of_function facts unique setting allowed codeFits linkedAt infoAt modAt ctxRun
    (ctxAtom.trans gMod.symm) labelPc infoInside entryLabelOp arity values width
  rw [gMod] at entered
  exact entered

end BeamcProofs.Top.LiftHopGeneric
