import BeamcProofs.Top.LiftHopF0BootEntry
import BeamcProofs.Top.LiftHopF0Assembly
import BeamcProofs.Top.LiftHopF0Decodes

/-! **`ENTRY-AGREE-F0` (Front C, G2b).** The booted pair agrees after the target's quiet landing
prefix: the source export and the linked export name the same function's entry label
(`EXPORT-ENTRY-F0`), the linked entry runs the synthetic entry row into that label's block
(`LiftMixed.boot_pending`), and the function's lift has the shape the boot placement reads
(`ENTRY-LIFT-F0`). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcCore.Lift.ssa.lift (FnLift)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- **`EXPORT-ENTRY-F0` (Front C).** A function export of the source and the linked export of the
same name, module and arity name the same function: the source PC is that of the instruction after
the function's `func_info` (its entry label), in the reference context of its module, and the
arity is the function's. Follows from the decoder's export checks (`validate.rs`: exports name
their function, are unique per module and point to a function entry of that arity) and
`lift_prepare`'s export rows. -/
def ExportEntryF0 : Prop :=
  ∀ (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] (real : RealLift core) (m n a spc : Nat)
    (id : BeamcCore.Opt.ssa.FuncId) (info : BeamcCore.Opt.ssa.program.FuncInfo),
    (core.functions.val.map (·.id.val)).Nodup →
    (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id →
    real.plan.ctx.funcs.val[id.val]? = some info →
    real.canonical.tables.exports m n a = .function spc →
    info.arity.val = a ∧ ∃ (mod : beamc_core.beam.BeamModule) (ctx : Frontend.Context),
      real.beam.modules.val[info.module.val]? = some mod ∧
      Frontend.moduleContext real.link mod (moduleLiterals real.link real.beam.modules.val info.module.val) =
        some ctx ∧
      ctx.modAtom = m ∧ ctx.offsets[info.info_idx.val + 1]? = some spc ∧
      info.info_idx.val + 1 < mod.code.val.length ∧
      ∃ ins : beamc_core.beam.BeamInstr, mod.code.val[info.info_idx.val + 1]? = some ins ∧
        ins.opcode = beamc_core.beam.opcodes.OP_LABEL

/-- The shape of a linked lift the boot placement reads. -/
structure EntryLiftFacts {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {f : BeamcCore.Opt.ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f) : Prop where
  fits : lifted.emitted.blocks.val.length < BeamcCore.Opt.ssa.verify.NONE.val
  width : lifted.start.bstart.val.length ≤ U32.max
  sized : ∀ (entry : U32) (initialized params : FnLift) (args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
      (before scheduled : FnLift) (total : U32),
    LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized) →
    FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity BeamcCore.Opt.ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args) →
    LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len lifted.ready.bstart) = ok before →
    LiftLiteral.entrySchedule before (alloc.vec.Vec.len lifted.ready.bstart) total 0#usize =
      ok (LiftLiteral.entryScheduleFields scheduled) →
    LiftLiteral.EntryJump lifted.input entry args scheduled lifted.start →
    ∀ blockIn b start, LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, b) →
      LiftLiteral.BlockStarts blockIn b start → LiftFrame.RegistersSized start.1
  paramsDistinct : ∀ (r : Nat) row, lifted.emitted.blocks.val[r]? = some row → row.params.val.Nodup
  entryBlock : (∃ ins : beamc_core.beam.BeamInstr, lifted.input.m.code.val[lifted.ready.fi.info_idx.val + 1]? =
      some ins ∧ ins.opcode = beamc_core.beam.opcodes.OP_LABEL) →
    ∀ label b, LiftLiteral.readEntryLabel lifted.input lifted.ready.fi.info_idx = ok label →
    LiftHandlerAnalysis.LabelBlock lifted.ready label b →
    ∃ index : Usize, lifted.ready.bstart.val[b.val]? = some index ∧
      index.val = lifted.ready.fi.info_idx.val + 1
  setup : ∀ (entry : U32) (initialized params : FnLift) (args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
      (before scheduled : FnLift) (total : U32),
    LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized) →
    FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity BeamcCore.Opt.ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args) →
    LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len lifted.ready.bstart) = ok before →
    LiftLiteral.entrySchedule before (alloc.vec.Vec.len lifted.ready.bstart) total 0#usize =
      ok (LiftLiteral.entryScheduleFields scheduled) →
    LiftLiteral.EntryJump lifted.input entry args scheduled lifted.start →
    args.val.length = lifted.ready.fi.arity.val ∧ args.val.length ≤ scheduled.lay.nx.val ∧
      ∀ (i : Nat) (id : BeamcCore.Opt.ssa.ValId), scheduled.regs.val[i]? ≠ some (some id)

/-- **`ENTRY-LIFT-F0` (Front C).** Every linked lift of a real F0 output has the boot shape. -/
def EntryLiftF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram),
    Setting runtime core real lifted folded → F0Only real → F0CodeFits real →
    ∀ (f : BeamcCore.Opt.ssa.SsaFunction) (linked : LiftMixed.LinkedLift core f), EntryLiftFacts linked

/-- Offsets of an F0 module: every instruction is one PC wide. -/
theorem f0_offsets {m : beamc_core.beam.BeamModule} (code : ∀ ins ∈ m.code.val, LiftAdmit.Admitted ins)
    {j : Nat} (inside : j ≤ m.code.val.length) : (Frontend.instructionOffsets m)[j]? = some j := by
  simp only [Frontend.instructionOffsets, List.getElem?_toArray]
  rw [scanl_unit _ _ (fun ins member => width_f0 (code ins member)) 0 j inside, Nat.zero_add]

/-- **`ENTRY-AGREE-F0`.** -/
theorem entryAgreeF0_of (exports : ExportEntryF0) (facts : EntryLiftF0) (unique : UniqueIds) : EntryAgreeF0 := by
  intro World runtime core _ real lifted folded setting allowed codeFits input built call process start s boot entryAt
  obtain ⟨spc, sourceExport, rfl, -⟩ := boot
  obtain ⟨tpc, targetExport, rfl⟩ : ∃ tpc, input.exports call.modAtom call.funAtom call.args.length =
      .function tpc ∧ s = ⟨call.modAtom, tpc⟩ := by
    unfold ExportedCall.entry at entryAt
    split at entryAt
    · cases hexp : input.exports call.modAtom call.funAtom call.args.length with
      | function tpc =>
        rw [hexp] at entryAt
        exact ⟨tpc, rfl, (Option.some.inj entryAt).symm⟩
      | builtin => rw [hexp] at entryAt; cases entryAt
      | undefined => rw [hexp] at entryAt; cases entryAt
    · cases entryAt
  -- the linked export names a lifted function at its base
  obtain ⟨id, g, info, gAt, gid, hid, calleeAt, gMod, infoAt⟩ :=
    LiftMixed.real_export_callee built targetExport
  obtain ⟨arity, mod, ctx, modAt, ctxRun, ctxAtom, labelPc, infoInside, entryLabelOp⟩ :=
    exports core real _ _ _ spc id info (unique core real) hid infoAt sourceExport
  obtain ⟨linked, entry, initialized, params, args, before, scheduled, total, allocated, arguments, installed,
    planned, jump, stopEq, info', infoAt', readyFi, moduleAt'⟩ := LiftMixed.real_linked_lift setting gAt
  rw [gid] at infoAt'
  obtain rfl : info = info' := Option.some.inj (infoAt.symm.trans infoAt')
  obtain rfl : linked.input.m = mod := Option.some.inj (moduleAt'.symm.trans modAt)
  have shape := facts runtime core real lifted folded setting allowed codeFits g linked
  obtain ⟨argsLen, argsWidth, regsEmpty⟩ := shape.setup entry initialized params args before scheduled total
    allocated arguments installed planned jump
  have linkedAt : (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).callee g.id = some (g, tpc) := by
    rw [gid]; exact calleeAt
  have placed := LiftSsaExt.module_function_at_of_callee (unique core real) linkedAt
  have codeF0 : ∀ ins ∈ linked.input.m.code.val, LiftAdmit.Admitted ins :=
    allowed _ (List.mem_of_getElem? modAt)
  have offsets := moduleContext_offsets ctxRun
  have spcEq : spc = info.info_idx.val + 1 := by
    rw [offsets, f0_offsets codeF0 (by omega)] at labelPc
    exact (Option.some.inj labelPc).symm
  have nextPc : ctx.offsets[linked.ready.fi.info_idx.val + 2]? = some (spc + 1) := by
    rw [offsets, readyFi, f0_offsets codeF0 (by omega), spcEq]
  obtain ⟨reached, landing, pending⟩ := LiftMixed.boot_pending linked allocated arguments installed planned jump
    stopEq shape.fits setting.links linkedAt placed (moduleContext_module ctxRun) (ctxAtom.trans gMod.symm)
    (fun src named => by
      rw [setting.prog] at named
      obtain rfl := Option.some.inj named
      exact ⟨info.module.val, modAt, ctxRun⟩)
    (by rw [readyFi]; exact labelPc) nextPc (shape.entryBlock (by rw [readyFi]; exact entryLabelOp)) shape.width
    (shape.sized _ _ _ _ _ _ _ allocated arguments installed planned jump) shape.paramsDistinct
    argsWidth regsEmpty call.args (by rw [argsLen, readyFi, arity])
  obtain ⟨events, landed, steps, quiet, frameEq, stackEq, processEq⟩ :=
    landing.run runtime (State.initial ⟨call.modAtom, tpc⟩ process call.args) (by
      simp [State.initial, gMod])
  refine ⟨events, landed, steps, quiet, ⟨.inr (.inr (.inl ?_)), ?_, ?_⟩⟩
  · rw [frameEq]
    simpa [State.initial, gMod] using pending
  · rw [stackEq]
    exact .nil
  · rw [processEq]
    rfl

end BeamcProofs.Top.LiftHopGeneric
