import BeamcProofs.Top.LiftHopF0PlacedOrLabel
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftHopF0EntryLift
import BeamcProofs.Sim.BeamToSsa.LiftPreparedLabels
import BeamcProofs.Sim.BeamToSsa.LiftFunctionCount

/-! # `LOCAL-CALL-F0`: the narrow non-tail local call site

A placed `call Arity Label` (4) of an F0 program lowers to `callLocal Entry Xs (.keep 0)`; the
lifter emits `CallDirect [d] callee args none` on the open row (no handler is open on F0 code) and
continues the row. The general direct-call cursor (`DirectCallCursor.placed`) pairs the two calls and
relates the suspended callers for every value the callee may return (`call_resume`), and the callee
entries are paired by `LOCAL-ENTRY-F0`. This file fills the cursor's fields at an F0 placement:

* the module's label rows name functions of the module (`LocalLabels.of_program`);
* the value count leaves room for the call's result: the call allocates one value and the lift's
  values fit `u32` (`LinkedLift.emitsIn_kept`, `EntryTypesF0`);
* the call reads its arguments inside the X bank (`X-ARGS-BELOW`), and the next bytecode starts one
  source PC on (`InBlockF0`);
* the source frame catches nothing and has no handler (`f0_uncaught`, `f0Unhandled`). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- `x_args` returns what `collect_call_args` collected. -/
theorem x_args_of_collected {state : FnLift} {input : LiftInput} {count : U32} {index : Usize}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (collected : BeamcCore.Opt.ssa.lift.collect_call_args (alloc.vec.Vec.deref state.regs) count = ok (core.result.Result.Ok args)) :
    FnLift.x_args state input count index = ok (.Ok args) := by
  unfold FnLift.x_args
  simp only [collected, bind_ok]
  rfl

/-- A label row naming a function resolves through `local_callee`. -/
theorem local_callee_of_row {state : FnLift} {input : LiftInput} {lab : U32} {index : Usize}
    {callee : BeamcCore.Opt.ssa.FuncId} (labelAt : input.mc.label_func.val[lab.val]? = some callee)
    (named : callee ≠ BeamcCore.Lift.ssa.program.NONE) :
    FnLift.local_callee state input lab index = ok (.Ok callee) := by
  have inside := (List.getElem?_eq_some_iff.mp labelAt).1
  have cv := BeamcProofs.Ssa.cast_usize lab
  unfold FnLift.local_callee
  simp only [lift, bind_ok]
  have small : ¬ (UScalar.cast .Usize lab ≥ alloc.vec.Vec.len input.mc.label_func) := by
    have h1 : (alloc.vec.Vec.len input.mc.label_func).val = input.mc.label_func.val.length := by simp
    simp only [ge_iff_le, not_le]
    scalar_tac
  rw [if_neg small, LiftRegisters.indexed_of_getElem? input.mc.label_func _ callee (by rw [cv]; exact labelAt),
    bind_ok, if_neg named]
  simp

/-- The label rows of a placement's module name functions of that module. -/
theorem placement_local_labels {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : Frame}
    (site : FramePlacement core s t) :
    LocalLabels core site.lifted.input.mc.label_func.val site.fn.mod_atom.val := by
  obtain ⟨plan, info0, prep, _, _, atMc, -⟩ := site.lifted.origin _ setting.prog
  have planEq : plan = real.plan := by
    have h : BeamcCore.Lift.ssa.program.lift_prepare real.beam = ok (.Ok plan) := prep
    rw [real.prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  obtain ⟨-, -, ctxAtom, -⟩ := placement_module_pieces setting site
  have fnMod : site.fn.mod_atom.val = site.lifted.input.mc.mod_atom.val := site.functionMod.symm.trans ctxAtom
  rw [fnMod]
  exact LiftReachableFrames.LocalLabels.of_program real.lifts real.prepares
    (LiftFunctionCount.lift_program_ids_nodup real.lifts) atMc info0.module.hBounds

/-- The lifter's run on a placed `call`: the emitted row, and room for its number and its result. -/
theorem local_call_emission {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (fits : PlacementFits) (types : EntryTypesF0) (setting : Setting runtime core real lifted folded) {s t : Frame}
    (site : FramePlacement core s t) {ins : beamc_core.beam.BeamInstr} {n : U64} {lab : U32} {stop : Usize}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode16 : ins.opcode = 4#u16)
    (operands : ins.args.val = [.Unsigned n, .Label lab])
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    ∃ skip after, FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) ∧
      Nonempty (LocalCallRun site.state after site.lifted.input n lab) ∧ site.state.blocks.val.length < 2 ^ 32 ∧
      site.state.val_types.val.length + 1 < 2 ^ 32 := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨-, ⟨run⟩⟩ := local_call_run found opcode16 operands dispatch
  have retained := site.lifted.emitsIn_retained site.emission
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : BeamcCore.Opt.ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    have fitsRows := fits runtime core real lifted folded s t setting site
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  have valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32 := by
    have grow := run.values_grow rowsFit
    obtain ⟨_, _, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
    have kept := (site.lifted.emitsIn_kept emission).1.length_le
    have total := types site.lifted
    have hmax : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    rw [hmax] at total
    omega
  exact ⟨skip, after, dispatch, ⟨run⟩, rowsFit, valuesFit⟩

/-- **The site of a placed `call`, in any program**, given that a protected row's edge names a handler of the kind of
the source's active one (`landing`). -/
theorem local_call_site (inside : LiftF0Sites.PlacementInsideF0) (unique : UniqueIds) (fits : PlacementFits)
    (wide : LayoutWide) (types : EntryTypesF0)
    (localEntry : LiftF0Sites.LocalCalleeEntryF0) (xArgs : LiftF0Sites.XArgsBelow)
    {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t s' : State World}
    {events : Trace} (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame) {ins : beamc_core.beam.BeamInstr} {n : U64} {lab : U32} {spc : Nat}
    (caught : s.frame.caught = none)
    (landing : ∀ handler outer dsts id args edge target, s.frame.handlers = handler :: outer →
      site.row.instrs.val[site.offset]? = some (.CallDirect dsts id args (some edge)) →
      LiftSsaExt.exceptionTarget site.fn site.base edge = some target →
      HandlersMeet core lifted handler outer target.handler s.frame t.frame)
    (resumePc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 4)
    (operands : ins.args.val = [.Unsigned n, .Label lab]) (decoded : LocalCallDecoded site.context n lab spc)
    (byte : n.val ≤ 255)
    (ref : Frontend.lowerInstruction site.context s.frame.point.pc ins =
      some [.callLocal spc ((List.range n.val).map FullBeam.Src.reg) (.keep 0)])
    (fetched : folded.fetch s.frame.point =
      some (.reference (.callLocal spc ((List.range n.val).map FullBeam.Src.reg) (.keep 0))))
    (step : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have opcode16 : ins.opcode = 4#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨stop, stopAt, within⟩ := inside runtime core real lifted folded s t setting site ins found
    (by rw [opcode16]; with_unfolding_all decide)
  obtain ⟨skip, after, dispatch, ⟨run⟩, rowsFit, valuesFit⟩ :=
    local_call_emission fits types setting site found opcode16 operands stopAt within
  -- the X bank
  have wideX := wide runtime core real lifted folded s.frame t.frame setting site
  have xRun := x_args_of_collected (input := site.lifted.input) (index := site.bytecode) run.collected
  have xBelow := xArgs runtime core real lifted folded s.frame t.frame site n run.args ins stop _ setting
    found stopAt within (ImplicitX.implicit_x_first (n := n) (.inl opcode16) (by simp [operands]))
    (by rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega)
    (by rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega) xRun byte
  let cursor : DirectCallCursor folded lifted (s := s) (t := t) site :=
    { external := linkExternal real.link
      funIndex := real.funTable
      projected := setting.links
      boxed := BoxedFunctions.of_program real.lifts
      uniqueFunctionIds := unique core real
      labels := placement_local_labels setting site
      fits := fits runtime core real lifted folded s.frame t.frame setting site
      valuesFit := valuesFit
      ins := ins
      arity := n
      label := lab
      operation := .callLocal spc ((List.range n.val).map FullBeam.Src.reg) (.keep 0)
      bytecode := found
      opcode := opcode16
      shape := operands
      decoded := ref
      sourceAt := fetched
      resumePc := resumePc
      stop := stop
      stopAt := stopAt
      within := within
      xBank := ⟨by omega, xBelow⟩
      uncaught := caught
      landing := landing }
  obtain ⟨call, id, callee, labelAt, linked, placed⟩ := cursor.placed step
  -- the callee entries
  obtain ⟨args', operands', sourceAt', _, sourceRead, _⟩ := placed.rows
  rw [fetched] at sourceAt'
  simp only [Option.some.injEq, LiftGuard.SourceInstruction.reference.injEq, FullBeam.Instr.callLocal.injEq]
    at sourceAt'
  obtain ⟨sourcePc, rfl, -⟩ := sourceAt'
  have resolved : FnLift.local_callee site.state site.lifted.input lab site.bytecode = ok (.Ok id) :=
    local_callee_of_row labelAt (by
      obtain rfl := Option.some.inj (labelAt.symm.trans run.labelAt)
      exact run.named)
  obtain ⟨g, tpc, calleeAt, gMod, boxed, params, entered⟩ := localEntry runtime core real lifted folded
    s.frame t.frame site lab id n spc setting codeFits resolved decoded byte
  rw [calleeAt] at linked
  obtain ⟨-, targetPc⟩ := Prod.mk.inj (Option.some.inj linked)
  have width : call.arguments.length = n.val := by
    rw [LiftF0Sites.mapM_some_length sourceRead]
    simp
  have sMod : s.currentModule = site.fn.mod_atom.val := site.sourceMod.trans site.functionMod
  have tMod : t.currentModule = site.fn.mod_atom.val := by
    change t.frame.point.modAtom = _
    rw [site.targetPc]
  have entry' : CalleeEntry core lifted (call.sourceState runtime s).frame (call.targetState runtime t).frame none := by
    change CalleeEntry core lifted ⟨⟨s.currentModule, call.sourcePc⟩, fun i => call.arguments[i]?, [], none⟩
      ⟨⟨t.currentModule, call.targetPc⟩, fun i => call.arguments[i]?, [], none⟩ none
    rw [sMod, tMod, ← sourcePc, ← targetPc]
    exact entered call.arguments width
  exact ⟨none, placed.continuing site entry' (.inr rfl)⟩

/-- **`LOCAL-CALL-F0`.** No handler is open on F0 code. -/
theorem localCallSiteF0_of (inside : LiftF0Sites.PlacementInsideF0) (inBlock : LiftF0Sites.InBlockF0)
    (unique : UniqueIds) (fits : PlacementFits) (wide : LayoutWide) (types : EntryTypesF0)
    (localEntry : LiftF0Sites.LocalCalleeEntryF0) (xArgs : LiftF0Sites.XArgsBelow) :
    LiftF0Sites.LocalCallSiteF0 := by
  intro World runtime core _ real lifted folded entry s t s' events site ins n lab spc setting allowed
    codeFits noHandlers uncaught empty reached found opcode operands decoded byte lowered fetched step
  obtain ⟨clear, -⟩ := f0Unhandled runtime core real lifted folded entry setting allowed noHandlers empty s reached
  have caught := f0_uncaught setting allowed noHandlers uncaught empty reached
  obtain ⟨is, ref, image⟩ := f0_lowered_reference (by simp [LiftAdmit.opcodes_eq, opcode])
    (by simp [LiftAdmit.dataOpcodes, opcode]) lowered
  obtain rfl : is = [.callLocal spc ((List.range n.val).map FullBeam.Src.reg) (.keep 0)] := by
    cases is with
    | nil => simp at image
    | cons a rest =>
      simp only [List.map_cons, List.cons.injEq] at image
      obtain ⟨head, tail⟩ := image
      injection head with head
      subst head
      cases rest with
      | nil => rfl
      | cons _ _ => simp at tail
  exact local_call_site inside unique fits wide types localEntry xArgs setting codeFits site caught
    (fun handler outer _ _ _ _ _ active => by rw [clear] at active; cases active)
    (inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered) found opcode operands decoded
    byte ref fetched step

end BeamcProofs.Top.LiftHopGeneric
