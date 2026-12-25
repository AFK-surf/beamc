import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0Badmatch
import BeamcProofs.Top.LiftEffectSite
import BeamcProofs.Top.LiftHop.BsMatchGet
import BeamcProofs.Sim.BeamToSsa.LiftReferenceNoHandler

/-! # The target of a raise at a placed site (F-family `try`)

The lifter closes a raising instruction in one of two ways, after the rows that read its operands:

* `raise_error`: with no handler open the row ends in the terminator `Raise error reason`; under a handler it
  appends the primitive `Raise error` with the exception edge and ends in `Unreachable`;
* `re_raise` appends its primitive in both cases (with the edge or without) and ends in `Unreachable`.

`guarded_prim_target` and `raise_error_target` say that the target raises there: into the open handler when there is
one, and out of the frame when there is none (`LiftMixed.RaiseTarget`). -/

namespace BeamcProofs.Top.LiftRaiseTarget

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.LiftFloatSites (set_instr_edge_prim_none set_instr_edge_prim_some)
open private exception_edge_fields from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
open private primitiveBlock continuation_none from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

variable {World : Type}

/-! ## How a raise primitive lowers -/

/-- The primitives a raising row uses, with the linked primitive of each. -/
inductive RaisePrim : ssa.PrimOp → LiftSsaExt.Primitive → Prop
  | error : RaisePrim (.Raise beamc_core.abi.EXC_ERROR) (.raise .error)
  | reRaise : RaisePrim .ReRaise (.reference .reRaise)
  | rawRaise : RaisePrim .RawRaise (.reference .rawRaise)

/-- **A raise row in the extended program**: with no edge the ordinary primitive row, with an edge to a handler the
caught primitive row. As `LiftSsaExt.float_prim_instr`. -/
theorem raise_prim_instr {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {dsts args : alloc.vec.Vec ssa.ValId}
    {op : ssa.PrimOp} {top : LiftSsaExt.Primitive} {fail : Option ssa.BlockId} {body : LiftSsaExt.Block}
    (raise : RaisePrim op top)
    (lowered : LiftSsaExt.instr names f base entry (.Prim dsts op args fail) link = some body) :
    (fail = none → LiftSsaExt.PrimitiveBlock top (args.val.map (CoreToFullSsa.operand entry))
      (dsts.val.map (CoreToFullSsa.slot entry)) none body) ∧
    (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget f base edge = some handler →
      body = .caughtPrimitive top (args.val.map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  have shape : ∀ a, CoreToFullSsa.Internal.continuation f base fail = some a →
      LiftSsaExt.instr names f base entry (.Prim dsts op args fail) link =
        some (primitiveBlock f base top (args.val.map (CoreToFullSsa.operand entry))
          (dsts.val.map (CoreToFullSsa.slot entry)) fail a) := by
    intro a hc
    cases raise <;> cases fail <;>
      simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim,
        LiftSsaExt.primitiveWithOperands, LiftSsaExt.prim, LiftSsaExt.exceptionClass, beamc_core.abi.EXC_ERROR, hc,
        LiftSsaExt.rawFailure]
  refine ⟨?_, ?_⟩
  · intro hf
    subst hf
    rw [shape none (continuation_none f base)] at lowered
    obtain rfl := Option.some.inj lowered
    cases raise <;> simp only [primitiveBlock, Option.bind_none] <;> constructor
  · intro edge handler hf caught
    subst hf
    cases hc : CoreToFullSsa.Internal.continuation f base (some edge) with
    | none =>
      exfalso
      cases raise <;>
        simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim,
          LiftSsaExt.primitiveWithOperands, LiftSsaExt.prim, LiftSsaExt.exceptionClass, beamc_core.abi.EXC_ERROR,
          hc] at lowered
    | some a =>
      rw [shape _ hc] at lowered
      obtain rfl := Option.some.inj lowered
      simp [primitiveBlock, caught]

/-- **A raise row at a placed function**: plain, or caught (only in an extended program). -/
theorem lower_raise {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {program : LiftSsaExt.Program}
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program source) {s t : Frame} (site : FramePlacement core s t)
    {op : ssa.PrimOp} {top : LiftSsaExt.Primitive} (raise : RaisePrim op top) {args : alloc.vec.Vec ssa.ValId}
    (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block)
    (lowered : program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
      (.Prim dsts op args fail) (CoreToFullSsa.programLink core real.funTable) = some rowBody) :
    (fail = none → LiftSsaExt.PrimitiveBlock top
      (args.val.map (CoreToFullSsa.operand site.entry.params.val))
      (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) none rowBody) ∧
    (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget site.fn site.base edge = some handler →
      rowBody = .caughtPrimitive top
        (args.val.map (CoreToFullSsa.operand site.entry.params.val))
        (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) handler) := by
  cases program with
  | extended tables code => exact raise_prim_instr raise lowered
  | reference old =>
    refine ⟨fun hf => ?_, fun edge handler _ caught => (LiftSsaExt.reference_no_handler setting.links
      site.lifted.installed (LiftSsaExt.module_function_at_of_callee (uniqueIds core real) site.linked)
      caught).elim⟩
    subst hf
    cases raise <;>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim,
        CoreToFullSsa.Internal.continuation] at lowered <;>
      (subst lowered; exact .reference _ _ _ _)

/-! ## The raise -/

/-- What the rows before the raise leave: the target stands after the rows of `readState`, and the operands `args` hold
`values`. No register has moved. -/
def Reads (runtime : Runtime World) (program : LiftSsaExt.Program) {core : ssa.SsaProgram} [ProgOf core]
    {s t : State World} (site : FramePlacement core s.frame t.frame) (readState : FnLift)
    (args : List ssa.ValId) (values : List FullVal) : Prop :=
  ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
    readRow.instrs.val <+: site.original.instrs.val →
    readState.val_types.val <+: site.fn.val_types.val →
    readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
    ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
      ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
        (readRow.instrs.val.length - site.prefixRow.instrs.val.length) } ∧
      (args.map (CoreToFullSsa.operand site.entry.params.val)).mapM
        (FullSsa.Operand.read ready.frame.regs) = some values ∧
      LiftFrame.RegistersAgree site.state site.entry.params.val s.frame.regs ready.frame.regs

/-- **A raise primitive that closes its row.** The lifter resolves the exception edge, appends the primitive on it
and ends the row in `Unreachable`. The primitive always fails, so the target raises: into the handler the edge names
when the source has one open, and out of the frame otherwise. -/
theorem guarded_prim_target {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame) (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    {op : ssa.PrimOp} {top : LiftSsaExt.Primitive} (raise : RaisePrim op top) {args : alloc.vec.Vec ssa.ValId}
    {edge : Option ssa.BlockId} {edged raised : FnLift} {index : Usize}
    (excRun : FnLift.exc_edge readState site.lifted.input index = ok (.Ok edge, edged))
    (primRun : FnLift.prim0 edged op args edge = ok raised)
    (closed : FnLift.terminate raised .Unreachable = ok after)
    {values : List FullVal} {exc : Exception}
    (fails : ∀ q : Process World, top.eval runtime t.currentModule q values = .failed exc q [])
    (reads : Reads runtime program site readState args.val values) :
    LiftMixed.RaiseTarget runtime program core s t exc := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  -- growth through the dispatch
  have rowsFinal := LiftB0BifCaught.dispatch_rows_le site stopAt within dispatch
  obtain ⟨_, typesKept, litsKept, _⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have emittedFits : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have growsEdge : LiftEmissionGrowth.Grows readState edged := LiftEmissionGrowth.grows_of_keeps fun _ held =>
    (LiftEmissionGrowth.Worker.exc_edge _ _ _ held _ excRun).1
  have growsPrim : LiftEmissionGrowth.Grows edged raised := LiftEmissionGrowth.grows_of_keeps fun _ held =>
    (LiftEmissionGrowth.Worker.prim0 _ _ _ _ held _ primRun).1
  have growsClose : LiftEmissionGrowth.Grows raised after := LiftEmissionGrowth.grows_of_keeps fun _ held =>
    (LiftEmissionGrowth.Worker.terminate _ _ held _ closed).1
  have growsTail := growsPrim.trans growsClose
  have growsAll := growsEdge.trans growsTail
  have readyRows : readState.blocks.val.length < 2 ^ 32 := by
    have := growsAll.rows.length_le
    omega
  obtain ⟨edgedShape, _, _, rowsKept, noneIff⟩ := exception_edge_fields excRun readyRows
  obtain ⟨regsR, _, curR, _, hstackR, _⟩ := mono.fields
  have readyActive : readState.cur = some site.current := curR.trans site.active
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ site.prefixAt
  -- the row
  have edgedCur : edged.cur = some site.current := by rw [edgedShape]; exact readyActive
  obtain ⟨nextRow, raisedCur, nextAt, instrsVal, _⟩ :=
    LiftMixed.prim0_shape primRun edgedCur (rowsKept _ _ rowAtF)
  generalize dstsEq : alloc.vec.Vec.new ssa.ValId = dsts at instrsVal
  obtain ⟨closedAt, _, _, _⟩ := LiftMixed.terminate_row closed raisedCur nextAt
  -- the row in the retained function
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ closedAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have finalBody : nextRow.instrs.val <+: site.original.instrs.val := finalBody
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  have grown := grownF.length_le
  have primAtJ : site.original.instrs.val[rowF.instrs.val.length]? = some (.Prim dsts op args edge) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [← complete, instrsVal]
    simp
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim dsts op args edge) := by
    rw [Nat.add_sub_cancel' grown]; exact primAtJ
  have laterF : rowF.instrs.val <+: site.original.instrs.val :=
    (show rowF.instrs.val <+: nextRow.instrs.val by
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  obtain ⟨ready, events, setup, done, targetRead, registers⟩ :=
    reads rowF rowAtF laterF (growsAll.types.trans typesKept) (growsAll.lits.trans litsKept)
  obtain ⟨ids, updated, rowBody, step, keptPrim, lowered, atCode⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at site projected located fits primAt
  have targetAtPc : program.fetch ready.frame.point = some rowBody := by
    rw [done]; exact atCode
  have failed : top.eval runtime ready.currentModule ready.process values = .failed exc ready.process [] := by
    have sameModule : ready.currentModule = t.currentModule := by
      show ready.frame.point.modAtom = t.frame.point.modAtom
      rw [done]
    rw [sameModule]; exact fails _
  -- the handler stack decides the edge
  cases edge with
  | none =>
    have emptyStack : site.state.hstack.val = [] := by rw [← hstackR]; exact noneIff.mp rfl
    have sourceClear : s.frame.handlers = [] := by
      have h := site.handlers.1
      rw [uncaught, emptyStack] at h
      simpa using h
    obtain rfl := set_instr_edge_prim_none step
    exact .saved setup sourceClear site.handlers.2.1
      (.primitive targetAtPc ((lower_raise setting site raise _ _ _ lowered).1 rfl) targetRead failed)
  | some old =>
    obtain ⟨handler, outer, sourceHandler⟩ : ∃ handler outer, s.frame.handlers = handler :: outer := by
      cases hs : s.frame.handlers with
      | cons handler outer => exact ⟨handler, outer, rfl⟩
      | nil =>
        exfalso
        have h := site.handlers.1
        rw [uncaught, hs] at h
        have empty : site.state.hstack.val = [] := by
          simpa using (List.forall₂_nil_left_iff.mp h)
        exact absurd (noneIff.mpr (by rw [hstackR]; exact empty)) (by simp)
    obtain ⟨new, rfl⟩ := set_instr_edge_prim_some step
    have excOp : ExcEdgeOp site (site.offset + (rowF.instrs.val.length - site.prefixRow.instrs.val.length)) :=
      ⟨readState, edged, after, index, site.block, next, old, rowF.instrs.val.length, _, excRun,
        growsRead, regsR, hstackR, labelsR, readyActive, growsTail, emission, primAtJ, rfl,
        by rw [site.offsetEq]; omega⟩
    obtain ⟨target, caught, -, meet⟩ := exc_edge_row_meets setting codeFits site excOp keptPrim (edge := new) rfl
      sourceHandler (tgt := ready.frame) (by have moved := congrArg Point.modAtom done; exact moved) registers
    have rowEq := (lower_raise setting site raise _ _ _ lowered).2 new target rfl caught
    exact .current setup sourceHandler site.handlers.2.1
      (.caught (by rw [targetAtPc, rowEq]) targetRead failed) meet

/-- **The target of `raise_error`.** After the rows that build the reason, the target raises it with the class
`error`: into the open handler, or out of the frame by the terminator. -/
theorem raise_error_target {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame) (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    {reason : ssa.ValId} {index : Usize}
    (run : FnLift.raise_error readState site.lifted.input reason index = ok (.Ok (), after))
    {value : FullVal} (reads : Reads runtime program site readState [reason] [value]) :
    LiftMixed.RaiseTarget runtime program core s t ⟨.error, value, .nil⟩ := by
  obtain ⟨edge, edged, excRun, rest⟩ := LiftLiteral.raise_error_parts run
  cases edge with
  | some target =>
    obtain ⟨raised, primRun, closed⟩ := rest
    exact guarded_prim_target setting codeFits site uncaught stopAt within dispatch mono growsRead labelsR .error
      excRun primRun closed (values := [value]) (fun _ => rfl) reads
  | none =>
    have closed : FnLift.terminate edged (.Raise beamc_core.abi.EXC_ERROR reason) = ok after := rest
    have projected := setting.links
    have fits := site.lifted.rows
    have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
    have rowsFinal := LiftB0BifCaught.dispatch_rows_le site stopAt within dispatch
    obtain ⟨_, typesKept, litsKept, _⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
    have emittedFits : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
      have := fits
      rw [BeamcProofs.Ssa.none_val] at this
      simp [U32.max, U32.numBits] at this
      omega
    have growsEdge : LiftEmissionGrowth.Grows readState edged := LiftEmissionGrowth.grows_of_keeps fun _ held =>
      (LiftEmissionGrowth.Worker.exc_edge _ _ _ held _ excRun).1
    have growsClose : LiftEmissionGrowth.Grows edged after := LiftEmissionGrowth.grows_of_keeps fun _ held =>
      (LiftEmissionGrowth.Worker.terminate _ _ held _ closed).1
    have growsAll := growsEdge.trans growsClose
    have readyRows : readState.blocks.val.length < 2 ^ 32 := by
      have := growsAll.rows.length_le
      omega
    obtain ⟨edgedShape, _, _, rowsKept, noneIff⟩ := exception_edge_fields excRun readyRows
    obtain ⟨_, _, curR, _, hstackR, _⟩ := mono.fields
    obtain ⟨rowF, rowAtF, extra, grownF⟩ := mono.row _ site.prefixAt
    have edgedCur : edged.cur = some site.current := by
      rw [edgedShape]; exact curR.trans site.active
    obtain ⟨closedAt, finished, _, _⟩ :=
      LiftMixed.terminate_row closed edgedCur (rowsKept _ _ rowAtF)
    obtain ⟨rawBody, tail, lowered, tailAt⟩ := LiftB0Badmatch.closed_rows_target site projected unique fits stopAt
      within dispatch finished closedAt (extra := extra) grownF.symm rfl (fun _ => rfl)
    have laterF : rowF.instrs.val <+: site.original.instrs.val := by
      rw [rawBody, grownF]
    obtain ⟨ready, events, setup, done, targetRead, _⟩ :=
      reads rowF rowAtF laterF (growsAll.types.trans typesKept) (growsAll.lits.trans litsKept)
    have tailShape : tail = .reference (.control (.throwException .error
        (CoreToFullSsa.operand site.entry.params.val reason) (.constant .nil))) := by
      simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.exceptionClass, beamc_core.abi.EXC_ERROR] at lowered
      exact lowered.symm
    have throwAt : program.fetch ready.frame.point = some (.reference (.control (.throwException .error
        (CoreToFullSsa.operand site.entry.params.val reason) (.constant .nil)))) := by
      have width : rowF.instrs.val.length - site.prefixRow.instrs.val.length = extra.length := by
        rw [← grownF]; simp
      rw [done, width, ← tailShape]; exact tailAt
    have reasonRead : (CoreToFullSsa.operand site.entry.params.val reason).read ready.frame.regs = some value := by
      cases read : (CoreToFullSsa.operand site.entry.params.val reason).read ready.frame.regs with
      | none => simp [read] at targetRead
      | some found => simpa [read] using targetRead
    have emptyStack : site.state.hstack.val = [] := by rw [← hstackR]; exact noneIff.mp rfl
    have sourceClear : s.frame.handlers = [] := by
      have h := site.handlers.1
      rw [uncaught, emptyStack] at h
      simpa using h
    exact .saved setup sourceClear site.handlers.2.1 (.terminal throwAt reasonRead rfl)

end BeamcProofs.Top.LiftRaiseTarget
