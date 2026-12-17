import BeamcProofs.Top.LiftHopF0EntryAgree
import BeamcProofs.Top.ImportResolvesExportReal
import BeamcProofs.Top.LiftHopF0EntryLift
import BeamcProofs.Top.LiftHopSharedFacts
import BeamcProofs.Top.LiftHopF0EntrySetup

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

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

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
    (calleeAt : (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).callee g.id = some (g, tpc))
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
  have codeF0 : ∀ ins ∈ linked.input.m.code.val, LiftAdmit.Admitted ins :=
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

/-- The arity of an export the program's link selects fits a byte: the export rows keep it in the
key's low byte (`programLink_export_source_visible`). -/
theorem exportId_arity_le {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core)) {m n a : Nat}
    {id : BeamcCore.Opt.ssa.FuncId}
    (hid : (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id) : a ≤ 255 := by
  obtain ⟨_, -, -, -, -, -, ⟨_, exportsRun, visibleRun⟩, -⟩ := LiftProgram.lift_program_tables lifts
  obtain ⟨_, key, _, _, _, _, _, _, _, low⟩ :=
    LiftVisibleExports.programLink_export_source_visible exportsRun visibleRun hid
  rw [← low, UScalar.cast_val_eq]
  have byte : (key &&& 255#u64).val ≤ 255 :=
    le_trans (by simp only [UScalar.val_and]; exact Nat.and_le_right) (by decide)
  exact le_trans (Nat.mod_le _ _) byte

/-- `compute_layout` starts the X area at the arity (at least three), only raises it, and caps it at
`MAX_REG + 2`: an arity below the cap fits the X area. -/
theorem compute_layout_arity {self : FnLift} {input : BeamcCore.Lift.ssa.lift.LiftInput} {out : FnLift}
    (run : FnLift.compute_layout self input = ok out) (small : self.fi.arity.val ≤ 1026) :
    self.fi.arity.val ≤ out.lay.nx.val := by
  unfold FnLift.compute_layout at run
  obtain ⟨mx, mxRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  have start : self.fi.arity.val ≤ mx.val := by
    split at mxRun <;> (obtain rfl := (Result.ok_injective mxRun).symm) <;> scalar_tac
  obtain ⟨⟨mx1, my, mf⟩, loopRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨grown, -⟩ := SharedRegisters.compute_layout_loop_spec _ _ _ _ _ _ _ loopRun
  have raised : mx.val ≤ mx1.val := grown.1
  obtain ⟨cap, capRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  have capVal : cap.val = 1026 := by
    have := UScalar.add_equiv beamc_core.beam.MAX_REG 2#u32
    rw [capRun] at this
    simp [beamc_core.beam.MAX_REG] at this
    omega
  obtain ⟨nx, nxRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨ny, nyRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  have wide : self.fi.arity.val ≤ nx.val := by
    split at nxRun <;> (obtain rfl := (Result.ok_injective nxRun).symm) <;> omega
  split at run <;> (obtain rfl := (Result.ok_injective run).symm) <;> exact wide

/-- **`EntryLiftFacts.setup` on any code.** The synthetic entry binds the arity's parameters, as many
as the X area holds when the arity is below the cap (`compute_layout_arity`), into an empty register
file. -/
theorem entryLift_setup_arity {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {f : BeamcCore.Opt.ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    (small : lifted.ready.fi.arity.val ≤ 1026)
    {entry : U32} {initialized params : FnLift} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {before scheduled : FnLift} {total : U32}
    (allocated : LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized))
    (arguments : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity BeamcCore.Opt.ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args))
    (installed : LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len lifted.ready.bstart) = ok before)
    (planned : LiftLiteral.entrySchedule before (alloc.vec.Vec.len lifted.ready.bstart) total 0#usize =
      ok (LiftLiteral.entryScheduleFields scheduled)) :
    args.val.length = lifted.ready.fi.arity.val ∧ args.val.length ≤ scheduled.lay.nx.val ∧
      ∀ (i : Nat) (id : BeamcCore.Opt.ssa.ValId), scheduled.regs.val[i]? ≠ some (some id) := by
  obtain ⟨info, prepared⟩ := lifted.prepared
  obtain ⟨_, _, _, _, _, _, _, _, _, _, readyRegs⟩ := LiftF0Split.prepared_frame prepared
  obtain ⟨unbound, initLay, initFi⟩ := LiftLiteral.allocate_unbound readyRegs allocated
  obtain ⟨argsLen, paramsRegs, paramsLay⟩ := LiftLiteral.entry_loop_shape arguments
  obtain ⟨beforeRegs, beforeLay⟩ := LiftLiteral.install_frame installed
  have schedRegs := LiftLiteral.entry_schedule_regs planned
  have schedLay : scheduled.lay = before.lay :=
    congrArg (fun x => x.2.2.2.2.2.2) (LiftStartTables.entry_schedule_effects planned)
  have regsEq : scheduled.regs = initialized.regs := schedRegs.trans (beforeRegs.trans paramsRegs)
  have layEq : scheduled.lay = lifted.ready.lay := schedLay.trans (beforeLay.trans (paramsLay.trans initLay))
  obtain ⟨split, layout, splitFi, layoutRun, readyLay⟩ := linked_lay lifted
  have wide := compute_layout_arity layoutRun (by rw [splitFi]; exact small)
  rw [splitFi] at wide
  have count : args.val.length = lifted.ready.fi.arity.val := by rw [argsLen, initFi]
  refine ⟨count, ?_, fun i id => by rw [regsEq]; exact unbound i id⟩
  rw [layEq, readyLay, count]
  exact wide

/-- The PC after a `label` is the label's PC plus one, in any module (a label is one PC wide). -/
theorem offsets_label_next {m : beamc_core.beam.BeamModule} {j p : Nat} {ins : beamc_core.beam.BeamInstr}
    (atJ : (Frontend.instructionOffsets m)[j]? = some p) (insAt : m.code.val[j]? = some ins)
    (label : ins.opcode = beamc_core.beam.opcodes.OP_LABEL) :
    (Frontend.instructionOffsets m)[j + 1]? = some (p + 1) := by
  have width : Frontend.instructionWidth m ins = 1 := by
    have op : ins.opcode.val = 1 := by
      rw [label, beamc_core.beam.opcodes.OP_LABEL]; rfl
    unfold Frontend.instructionWidth
    split <;> simp_all
  simp only [Frontend.instructionOffsets, List.getElem?_toArray] at atJ ⊢
  have next := scanl_next _ m.code.val 0 j p ins atJ insAt
  rw [width] at next
  exact next
where
  scanl_next {α β : Type} (g : β → α → β) : ∀ (l : List α) (b : β) (j : Nat) (p : β) (x : α),
      (l.scanl g b)[j]? = some p → l[j]? = some x → (l.scanl g b)[j + 1]? = some (g p x)
    | [], _, _, _, _, _, hx => by simp at hx
    | y :: ys, b, 0, p, x, hp, hx => by
        simp only [List.scanl_cons, List.getElem?_cons_zero, Option.some.injEq,
          List.getElem?_cons_succ] at hp hx ⊢
        subst hp; subst hx
        cases ys <;> simp [List.scanl]
    | y :: ys, b, j + 1, p, x, hp, hx => by
        simp only [List.scanl_cons, List.getElem?_cons_succ] at hp hx ⊢
        exact scanl_next g ys (g b y) j p x hp hx

/-- **The entry of a called export is a `CalleeEntry`**, in any module of the real program. An export
`m:f/a` both tables resolve to `callee` (`ImportResolvesExport`, the source at `spc`, the target at
`tpc`), entered with `values` (as many as the arity) in the X registers. -/
theorem calleeEntry_real (exports : ExportEntryF0) (unique : UniqueIds)
    {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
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
  obtain ⟨arity, mod, ctx, modAt, ctxRun, ctxAtom, labelPc, -, entryLabelOp⟩ :=
    exports core real _ _ _ spc callee info (unique core real) hid infoAt canonicalExport
  obtain ⟨linked, entry, initialized, params, args, before, scheduled, total, allocated, arguments, installed,
    planned, jump, stopEq, info', infoAt', readyFi, moduleAt'⟩ := LiftMixed.real_linked_lift setting gAt
  rw [gid] at infoAt'
  obtain rfl : info = info' := Option.some.inj (infoAt.symm.trans infoAt')
  obtain rfl : linked.input.m = mod := Option.some.inj (moduleAt'.symm.trans modAt)
  -- the entry setup: the arity fits a byte
  have small : linked.ready.fi.arity.val ≤ 1026 := by
    rw [readyFi, arity]
    have := exportId_arity_le real.lifts hid
    omega
  obtain ⟨argsLen, argsWidth, regsEmpty⟩ :=
    entryLift_setup_arity linked small allocated arguments installed planned
  have mem := linked_module_mem setting linked
  have paramsDistinct := entryLift_paramsDistinct linked (by
    have h := linked.fits.1
    have max : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    omega)
  have linkedAt : (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).callee g.id = some (g, tpc) := by
    rw [gid]; exact calleeAt
  have placed := LiftSsaExt.module_function_at_of_callee (unique core real) linkedAt
  -- the PC after the entry label
  have nextPc : ctx.offsets[linked.ready.fi.info_idx.val + 2]? = some (spc + 1) := by
    obtain ⟨insL, atL, opL⟩ := entryLabelOp
    have atLabel := labelPc
    rw [moduleContext_offsets ctxRun] at atLabel ⊢
    rw [readyFi]
    exact offsets_label_next atLabel atL opL
  obtain ⟨reached, ⟨count, landing⟩, pending⟩ := LiftMixed.boot_pending linked allocated arguments installed
    planned jump stopEq linked.rows setting.links linkedAt placed (moduleContext_module ctxRun)
    (ctxAtom.trans gMod.symm)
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

/-- **`CalleeEntry` in the shape of an external call site's `entry` premise** (Front B's
`LiftB0CallExt.ext_call_site`): the values the source reads from the caller's X registers
`0 … arity - 1`, at whichever PCs both tables resolve `m:f/arity` to. -/
theorem calleeEntry_of_resolves (exports : ExportEntryF0) (unique : UniqueIds)
    {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {m f arity : Nat} {callee : BeamcCore.Opt.ssa.FuncId} (regs : Nat → Option FullVal) :
    ∀ (sourcePc targetPc : Nat) (values : List FullVal),
      ImportResolvesExport core folded lifted m f arity callee sourcePc targetPc →
      ((List.range arity).map FullBeam.Src.reg).mapM (FullBeam.Src.read regs) = some values →
      LiftMixed.CalleeEntry core lifted ⟨⟨m, sourcePc⟩, fun i => values[i]?, [], none⟩
        ⟨⟨m, targetPc⟩, fun i => values[i]?, [], none⟩ := by
  intro sourcePc targetPc values resolves read
  have width : values.length = arity := by
    have := (List.mapM_eq_some_iff_forall₂.mp read).length_eq
    simpa using this.symm
  exact calleeEntry_real exports unique setting codeFits resolves values width

end BeamcProofs.Top.LiftHopGeneric
