import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftRecordSites
import BeamcProofs.Top.LiftB0MapSite
import BeamcProofs.Top.LiftB0BifTrampoline
import BeamcProofs.Top.LiftB0TypeTests

/-! # Native record operations, lift side (M1 native-records: 187–191)

Every placed native record operation is a continuing site at its lifted row (`update_record` 181 is
`LiftRecordSites`, `is_any_native_record` 186 `LiftB0TypeTests`).

* The primitive on `fail_edge`, one destination register: `handler_prim_site` (failure label `0`,
  the handler edge: returns, raises with no handler, raises into the handler landing, as
  `LiftFloatSites.float_prim_site`), `label_prim_site` (a nonzero label: returns, or fails to the
  label through its trampoline, as `LiftB0MapSite.getMap_local_step`), `fail_prim_site` (either).
* `get_record_field` 191: `record_field_raise_site`, `record_field_jump_site`.
* `put_record` 189: `put_record_update_site`, `put_record_create_site` (a local creation; an external
  `{M, N}` creation names a literal).
* `get_record_elements` 188: `get_record_elements_site` (the keys are atoms, the destinations fresh
  ids: `read_record_keys_shape`).
* `is_native_record` 187, `is_record_accessible` 190: `native_record_site`, `record_accessible_site`
  over `subject_guard_site` (the shape of `LiftB0TypeTests.unary_guard_site`).

The decoded record references, field keys and test atoms are the lifter's (`named`, `keyOf`,
`layoutOf`, `scopeOf`): site facts, as `keysAt` of `LiftRecordSites.update_record_site`.
-/

namespace BeamcProofs.Top.LiftRecordFamily

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftRecordSites (record_loop_mono record_loop_prefix)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput Eff)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open BeamcProofs.Top.LiftFloatSites (reprocess set_instr_edge_prim_none set_instr_edge_prim_some
  not_malformed_of_step)
open private exception_edge_fields from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
open private recordFieldGet lift_record_field_get_eq putRecord putRecordFields bindFields bind_fields_success
  isRecordCreation lift_put_record_eq dispatch_put_record dispatch_get_elements from BeamcProofs.Sim.BeamToSsa.LiftRelocData
open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private evalIndependent from BeamcProofs.Spec.FullPrim
open private extended_guard_dispatch_fields extendGuard readGuardArg readGuardAtom recordAccessibleGuard
  badRecordScope from BeamcProofs.Sim.BeamToSsa.LiftLiteral
open private continuation_none from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private singletonArgument_values from BeamcProofs.Sim.BeamToSsa.LiftGuard

variable {World : Type}

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

private theorem valId_lt (id : ssa.ValId) : id.val < 2 ^ 32 := by scalar_tac

/-- A source step that is not stuck did not hit a `malformed` primitive (any failure label). -/
theorem not_malformed_of_step_at {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s : State World} {op : Prim} {srcs : List FullBeam.Src} {dsts : List Nat}
    {fail : Option Nat} {values : List FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.exec op srcs dsts fail)))
    (read : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (step : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    op.eval runtime s.currentModule s.process values ≠ .malformed := by
  intro bad
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at step
  cases fail <;> simp [FullBeam.exec, read, bad] at step

/-! ### A primitive on two processes that agree -/

/-- Two runs of one primitive on processes that differ in the reduction count only: the same `n`
results or the same exception, no events, and processes that again differ in the count only. -/
inductive OutcomeAgree (n : Nat) : PrimOutcome World → PrimOutcome World → Prop
  | values (results : List FullVal) (p q : Process World) :
      results.length = n → { p with reds := 0 } = { q with reds := 0 } →
      OutcomeAgree n (.values results p []) (.values results q [])
  | failed (exc : Exception) (p q : Process World) :
      { p with reds := 0 } = { q with reds := 0 } → OutcomeAgree n (.failed exc p []) (.failed exc q [])
  | malformed : OutcomeAgree n .malformed .malformed

theorem OutcomeAgree.cases_one {left right : PrimOutcome World} (agree : OutcomeAgree 1 left right) :
    (∃ v p q, left = .values [v] p [] ∧ right = .values [v] q [] ∧
      ({ p with reds := 0 } : Process World) = { q with reds := 0 }) ∨
    (∃ exc p q, left = .failed exc p [] ∧ right = .failed exc q [] ∧
      ({ p with reds := 0 } : Process World) = { q with reds := 0 }) ∨ left = .malformed := by
  cases agree with
  | values results p q len same =>
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp len
    exact .inl ⟨v, p, q, rfl, rfl, same⟩
  | failed exc p q same => exact .inr (.inl ⟨exc, p, q, rfl, rfl, same⟩)
  | malformed => exact .inr (.inr rfl)

/-- A primitive that neither reads nor changes the process. -/
theorem OutcomeAgree.of_reprocess {eval : Process World → PrimOutcome World} {p : Process World}
    (reproc : ∀ p q : Process World, eval q = reprocess q (eval p))
    (outcomes : (∀ results proc trace, eval p = .values results proc trace → ∃ v, results = [v] ∧ trace = []) ∧
      (∀ exc proc trace, eval p = .failed exc proc trace → trace = []))
    (q : Process World) (same : { p with reds := 0 } = { q with reds := 0 }) :
    OutcomeAgree 1 (eval p) (eval q) := by
  have own := reproc p p
  rw [reproc p q]
  cases run : eval p with
  | values results proc trace =>
    obtain ⟨v, rfl, rfl⟩ := outcomes.1 _ _ _ run
    rw [run] at own
    simp only [reprocess, PrimOutcome.values.injEq, true_and, and_true] at own
    subst own
    exact .values [v] _ q rfl same
  | failed exc proc trace =>
    obtain rfl := outcomes.2 _ _ _ run
    rw [run] at own
    simp only [reprocess, PrimOutcome.failed.injEq, true_and, and_true] at own
    subst own
    exact .failed exc _ q same
  | malformed => exact .malformed

/-! ### A primitive on the handler edge -/

/-- Compaction keeps a primitive row, whatever its edge. -/
theorem set_instr_edge_prim_shape {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {edge : Option ssa.BlockId} {ids : Slice U32} {updated : ssa.SsaInstr}
    (step : ssa.verify.set_instr_edge (.Prim dsts op args edge) ids = ok updated) :
    ∃ new, updated = .Prim dsts op args new := by
  cases edge with
  | none => exact ⟨none, set_instr_edge_prim_none step⟩
  | some old =>
    obtain ⟨new, same⟩ := set_instr_edge_prim_some step
    exact ⟨some new, same⟩

/-- **A primitive with failure label `0` at a frame placement.** After the operand reads (`reads`,
ending at `readState`), `fail_edge 0` is the handler edge and `primitiveWrite` emits the primitive
row on it and writes `dst`. The source runs `sop` (`fetched`) with no failure label. The primitive may change
the process when it returns (`agrees`): a bit read moves the match context. A failure keeps it (`failKeeps`).
The linked row may hold another primitive `top` on operands `tops` of its own, which read values the source does not
have (`Good` says which): the source of `bs_create_bin` has no size for an appended binary, the linked row has one. -/
theorem handler_prim_site_rel
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {operands : Slice beam.BeamArg} {destIndex : Usize} {dstArg : beam.BeamArg}
    {dst : LiftFrame.Register} (argD : Slice.index_usize operands destIndex = ok dstArg)
    (names : LiftDstNames.Names dstArg dst)
    (body : LiftLiteral.continueLift (FnLift.fail_edge readState site.lifted.input (.Label 0#u32) site.bytecode)
      (fun edge ready => LiftLiteral.primitiveWrite ready site.lifted.input operands destIndex op args edge
        site.bytecode) = ok (.Ok (), after))
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop top : Prim} {tops : List FullSsa.Operand}
    (lowerOf : ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args fail) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference top) tops
        (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget site.fn site.base edge = some handler →
        rowBody = .caughtPrimitive (.reference top) tops
          (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) handler))
    {srcs : List FullBeam.Src} {values : List FullVal} {Good : List FullVal → Prop}
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] none)))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (agrees : ∀ tvalues, Good tvalues → ∀ q : Process World, { s.process with reds := 0 } = { q with reds := 0 } →
      OutcomeAgree 1 (sop.eval runtime s.currentModule s.process values) (top.eval runtime s.currentModule q tvalues))
    (failKeeps : ∀ tvalues, Good tvalues → ∀ (q : Process World) exc proc trace,
      sop.eval runtime s.currentModule q values = .failed exc proc trace ∨
        top.eval runtime s.currentModule q tvalues = .failed exc proc trace → proc = q)
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      (∃ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
        program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
          (.Prim dsts op args fail) (CoreToFullSsa.programLink core real.funTable) = some rowBody) →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        ∃ tvalues, tops.mapM (FullSsa.Operand.read ready.frame.regs) = some tvalues ∧ Good tvalues)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (safe : sop.eval runtime s.currentModule s.process values ≠ .malformed) :
    ExecOutcome runtime source program core s t := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨edge, edged, excRun0, rest⟩ := LiftLiteral.lift_continue_success body
  have excRun := LiftB0BifCaught.fail_edge_zero excRun0
  unfold LiftLiteral.primitiveWrite at rest
  obtain ⟨⟨dRes, emittedRes⟩, primRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
  unfold LiftLiteral.writeResult at rest
  simp only [argD, bind_ok] at rest
  unfold LiftLiteral.writeOperand at rest
  obtain ⟨⟨⟩, final, writeRun, finished⟩ := LiftLiteral.lift_continue_success rest
  rw [names.write] at writeRun
  obtain ⟨_, finalEq⟩ := Prod.mk.inj (Result.ok_injective finished)
  subst final
  -- the primitive, as `new_val` then one row
  unfold FnLift.prim1 at primRun
  obtain ⟨⟨d, allocated⟩, allocate, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨instruction, made, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨emitted, emitRun', primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective primRun)
  obtain ⟨dsts, rfl, dstsVal⟩ := LiftControl.result_primitive_spec made
  -- growth through the dispatch
  have rowsFinal := LiftB0BifCaught.dispatch_rows_le site stopAt within dispatch
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have emittedFits : site.lifted.emitted.blocks.val.length < 2 ^ 32 - 1 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have wideOf : ∀ st : FnLift, LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count st) st.regs.val := by
    intro st _ v _
    have : v.val < 2 ^ 32 := valId_lt v
    omega
  have heldOf : ∀ st : FnLift, LiftEmissionGrowth.Keeps (2 ^ 32) st st := fun st =>
    ⟨rfl, le_refl _, .refl _, ⟨wideOf st, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have excPost := LiftEmissionGrowth.Worker.exc_edge _ _ _ (heldOf readState) _ excRun
  have allocPost := LiftEmissionGrowth.Worker.new_val _ _ excPost.1 _ allocate
  have emitPost := LiftEmissionGrowth.Worker.emit _ _ allocPost.2.1 _ emitRun'
  have writePost := LiftEmissionGrowth.Worker.write _ _ _ _ _ emitPost.1
    (show d.val < max (2 ^ 32) _ by have : d.val < 2 ^ 32 := valId_lt d
                                    omega) _ writeRun
  have readyRows : readState.blocks.val.length < 2 ^ 32 := by
    have r0 := excPost.2.2
    have r1 := allocPost.2.2.2
    have r2 := emitPost.2.2
    have r3 := writePost.2.2
    simp only [LiftEmissionGrowth.rows] at r0 r1 r2 r3
    omega
  obtain ⟨edgedShape, typesLe, _, rowsKept, noneIff⟩ := exception_edge_fields excRun readyRows
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := mono.fields
  have readyActive : readState.cur = some site.current := curR.trans site.active
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ site.prefixAt
  -- the value, the row and the write
  have allocFields : allocated = { edged with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun'
  have allocCur : allocated.cur = some site.current := by
    rw [allocFields]; change edged.cur = _; rw [edgedShape]; exact readyActive
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsEq⟩ := emitRow
  have rowAEq : rowA = rowF := by
    have blocksEq : allocated.blocks = edged.blocks := by rw [allocFields]
    rw [blocksEq, rowsKept _ _ rowAtF] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have emittedLay : emitted.lay = site.state.lay := by
    rw [emitShape, allocFields]; change edged.lay = _; rw [edgedShape]; exact layR
  have emittedRegs : emitted.regs = site.state.regs := by
    rw [emitShape, allocFields]; change edged.regs = _; rw [edgedShape]; exact regsR
  have sizedE : LiftFrame.RegistersSized emitted := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [emittedRegs, emittedLay]; exact w
  have dstRangeE : dst.inRange emitted := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  obtain ⟨writeShape, writeRegs⟩ := LiftF0Sites.write_register dstRangeE sizedE writeRun
  have edgedBelow : edged.val_types.val.length < 2 ^ 32 := by
    have c2 := emitPost.2.1
    have c3 := writePost.2.1
    have c1 := allocPost.2.2.1
    simp only [LiftEmissionGrowth.count] at c1 c2 c3
    omega
  obtain ⟨_, allocTypes, dVal⟩ := LiftReadPrefix.new_val_shape allocate edgedBelow
  -- the row the dispatch leaves
  let nextRow : ssa.SsaBlock := { rowF with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < allocated.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [writeShape]
    change emitted.blocks.val[site.current.val]? = _
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    rw [writeShape]; change emitted.cur = _; rw [emitShape]; exact allocCur
  have instrsVal : instrsN.val = rowF.instrs.val ++
      [.Prim dsts op args edge] := instrsEq
  -- the row in the retained function
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  have grown := grownF.length_le
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim dsts op args edge) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_sub_cancel' grown, ← complete]
    change (instrsN.val ++ suffix)[rowF.instrs.val.length]? = _
    rw [instrsVal]
    simp
  have laterF : rowF.instrs.val <+: site.original.instrs.val :=
    (show rowF.instrs.val <+: nextRow.instrs.val by
      change rowF.instrs.val <+: instrsN.val
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  have keptAfter := writePost.1
  have typesF : readState.val_types.val <+: site.fn.val_types.val :=
    keptAfter.2.2.2.2.2.2.2.1.trans typesKept
  have litsF : readState.new_lits.val <+: site.lifted.emitted.new_lits.val :=
    keptAfter.2.2.2.2.2.2.2.2.trans litsKept
  obtain ⟨ids, updated, rowBody, step, keptPrim, lowered, atCode⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at site projected located fits primAt
  obtain ⟨newEdge, keptShape⟩ := set_instr_edge_prim_shape step
  obtain ⟨ready, events, setup, done, tvalues, targetRead, good⟩ := reads rowF rowAtF laterF typesF litsF
    ⟨dsts, newEdge, rowBody, keptShape ▸ lowered⟩
  -- the source and target primitives, and their outcome
  have sameModule : s.currentModule = ready.currentModule := by
    show s.frame.point.modAtom = ready.frame.point.modAtom
    rw [done.point, site.sourceMod, site.functionMod, site.targetPc]
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, setup.process]
  have writes : dsts.val.map (CoreToFullSsa.slot site.entry.params.val) =
      [CoreToFullSsa.slot site.entry.params.val d] := by rw [dstsVal]; rfl
  have targetAtPc : program.fetch ready.frame.point = some rowBody := by
    rw [done.point]; exact atCode
  have evalT : (LiftSsaExt.Primitive.reference top).eval runtime ready.currentModule ready.process tvalues =
      top.eval runtime s.currentModule ready.process tvalues := by
    simp only [LiftSsaExt.Primitive.eval]
    rw [← sameModule]
  have agreed := (agrees _ good ready.process processReady).cases_one
  -- a value resumes at the next bytecode
  have layoutA : after.lay = site.state.lay := by rw [writeShape]; exact emittedLay
  have liftSame : dst.liftSlot emitted = dst.liftSlot site.state := by
    cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
  have writtenRegs : after.regs.val = readState.regs.val.set (dst.liftSlot site.state) (some d) := by
    rw [writeRegs, emittedRegs, liftSame, regsR]
  have stackA : after.hstack = site.state.hstack := by
    rw [writeShape]; change emitted.hstack = _
    rw [emitShape, allocFields]; change edged.hstack = _; rw [edgedShape]; exact hstackR
  have targetPcA : ready.advance.frame.point =
      { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have lenN : nextRow.instrs.val.length = rowF.instrs.val.length + 1 := by
      change instrsN.val.length = _; rw [instrsVal]; simp
    show { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
    rw [done.point, lenN]
    simp only
    congr 1
    omega
  have freshD : readState.val_types.val.length ≤ d.val := by
    rw [dVal]; exact typesLe
  have handlersReady : FrameHandlersAgree site.context site.state s.frame ready.frame :=
    LiftB0MapSite.handlers_of_same site.handlers done.handlersTarget.1 done.handlersTarget.2
  have resume : ∀ value : FullVal, FrameSite core
      (s.advance.withRegs (s.frame.regs.write dst.beamSlot value)).frame
      (ready.advance.withRegs (ready.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d) value)).frame :=
    fun value => LiftPrimDispatchSites.FramePlacement.prim_write_successor (value := value) site done
      stopAt within dispatch nextIdx afterActive nextAt (by rw [nextIdx, skipZero]; exact nextPc) targetPcA
      dstRange aliasFree layoutA writtenRegs stackA freshD handlersReady
  have clearT : ready.frame.handlers = [] := by rw [done.handlersTarget.1]; exact site.handlers.2.1
  -- the handler stack decides the edge
  cases edge with
  | none =>
    have emptyStack : site.state.hstack.val = [] := by rw [← hstackR]; exact noneIff.mp rfl
    have sourceClear : s.frame.handlers = [] := by
      have h := site.handlers.1
      rw [uncaught, emptyStack] at h
      simpa using h
    obtain rfl := set_instr_edge_prim_none step
    have shape := (lowerOf _ _ _ lowered).1 rfl
    rw [writes] at shape
    rcases agreed with ⟨v, p, q, outcome, ran, same⟩ | ⟨exc, p, q, outcome, ran, _⟩ | bad
    · exact .ofValues fetched srcsRead outcome rfl ⟨_, .placed site (.fallibleValues fetched srcsRead outcome rfl
        setup targetAtPc (.inl ⟨none, shape⟩) targetRead (evalT.trans ran) rfl same (by simp [FullSsa.bindResults])
        (resume v))⟩
    · obtain rfl := failKeeps _ good _ _ _ _ (.inl outcome)
      obtain rfl := failKeeps _ good _ _ _ _ (.inr ran)
      exact .raises (LiftBranchTrace.RaiseSource.primitive fetched srcsRead outcome)
        (LiftMixed.RaiseTarget.saved setup sourceClear site.handlers.2.1
          (LiftBranchTrace.RaiseInstruction.primitive targetAtPc shape targetRead (evalT.trans ran)))
    · exact absurd bad safe
  | some old =>
    -- a handler is active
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
    have growsTail : LiftEmissionGrowth.Grows edged after := LiftEmissionGrowth.grows_of_keeps fun _ held => by
      have a := LiftEmissionGrowth.Worker.new_val _ _ held _ allocate
      have e := LiftEmissionGrowth.Worker.emit _ _ a.2.1 _ emitRun'
      exact (LiftEmissionGrowth.Worker.write _ _ _ _ _ e.1 (lt_of_lt_of_le a.1 (max_le_max (le_refl _) e.2.1))
        _ writeRun).1
    have primAtJ : site.original.instrs.val[rowF.instrs.val.length]? =
        some (.Prim dsts op args (some old)) := by
      rw [← Nat.add_sub_cancel' grown]; exact primAt
    have excOp : ExcEdgeOp site (site.offset + (rowF.instrs.val.length - site.prefixRow.instrs.val.length)) :=
      ⟨readState, edged, after, site.bytecode, site.block, next, old, rowF.instrs.val.length, _, excRun,
        growsRead, regsR, hstackR, labelsR, readyActive, growsTail, emission, primAtJ, rfl,
        by rw [site.offsetEq]; omega⟩
    obtain ⟨target, caught, -, meet⟩ := exc_edge_row_meets setting codeFits site excOp keptPrim (edge := new) rfl
      sourceHandler (tgt := ready.frame)
      (by have moved := congrArg Point.modAtom done.point; exact moved) done.startRegisters
    have rowEq := (lowerOf _ _ _ lowered).2 new target rfl caught
    rw [writes] at rowEq
    have caughtAt : program.fetch ready.frame.point = some (.caughtPrimitive (.reference top) tops
        [CoreToFullSsa.slot site.entry.params.val d] target) := by
      rw [targetAtPc, rowEq]
    rcases agreed with ⟨v, p, q, outcome, ran, same⟩ | ⟨exc, p, q, outcome, ran, _⟩ | bad
    · exact .ofValues fetched srcsRead outcome rfl ⟨_, .placed site (.fallibleValues fetched srcsRead outcome rfl
        setup caughtAt (.inr ⟨target, rfl⟩) targetRead (evalT.trans ran) rfl same (by simp [FullSsa.bindResults])
        (resume v))⟩
    · obtain rfl := failKeeps _ good _ _ _ _ (.inl outcome)
      obtain rfl := failKeeps _ good _ _ _ _ (.inr ran)
      exact .raises (LiftBranchTrace.RaiseSource.primitive fetched srcsRead outcome)
        (LiftMixed.RaiseTarget.current setup sourceHandler site.handlers.2.1
          (LiftBranchTrace.RaiseInstruction.caught caughtAt targetRead (evalT.trans ran)) meet)
    · exact absurd bad safe

/-- `handler_prim_site_rel` for a row that holds the source primitive on operands that read the source values. -/
theorem handler_prim_site_process
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {operands : Slice beam.BeamArg} {destIndex : Usize} {dstArg : beam.BeamArg}
    {dst : LiftFrame.Register} (argD : Slice.index_usize operands destIndex = ok dstArg) (names : LiftDstNames.Names dstArg dst)
    (body : LiftLiteral.continueLift (FnLift.fail_edge readState site.lifted.input (.Label 0#u32) site.bytecode)
      (fun edge ready => LiftLiteral.primitiveWrite ready site.lifted.input operands destIndex op args edge
        site.bytecode) = ok (.Ok (), after))
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop : Prim}
    (lowerOf : ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args fail) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference sop)
        (args.val.map (CoreToFullSsa.operand site.entry.params.val))
        (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget site.fn site.base edge = some handler →
        rowBody = .caughtPrimitive (.reference sop)
          (args.val.map (CoreToFullSsa.operand site.entry.params.val))
          (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) handler))
    {srcs : List FullBeam.Src} {values : List FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] none)))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (agrees : ∀ q : Process World, { s.process with reds := 0 } = { q with reds := 0 } →
      OutcomeAgree 1 (sop.eval runtime s.currentModule s.process values) (sop.eval runtime s.currentModule q values))
    (failKeeps : ∀ (q : Process World) exc proc trace,
      sop.eval runtime s.currentModule q values = .failed exc proc trace → proc = q)
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        (args.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some values)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (safe : sop.eval runtime s.currentModule s.process values ≠ .malformed) :
    ExecOutcome runtime source program core s t :=
  handler_prim_site_rel setting codeFits site uncaught stopAt within dispatch skipZero mono growsRead labelsR
    argD names body dstRange aliasFree lowerOf fetched srcsRead
    (Good := (· = values)) (fun _ same => by cases same; exact agrees)
    (fun _ same q exc proc trace run => by cases same; exact failKeeps q exc proc trace (run.elim id id))
    (fun readRow h1 h2 h3 h4 _ => by
      obtain ⟨ready, events, a, b, c⟩ := reads readRow h1 h2 h3 h4
      exact ⟨ready, events, a, b, _, c, rfl⟩)
    nextPc process safe

/-- `handler_prim_site_process` for a primitive that neither reads nor changes the process. -/
theorem handler_prim_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {operands : Slice beam.BeamArg} {destIndex : Usize} {dstArg : beam.BeamArg}
    {dst : LiftFrame.Register} (argD : Slice.index_usize operands destIndex = ok dstArg) (names : LiftDstNames.Names dstArg dst)
    (body : LiftLiteral.continueLift (FnLift.fail_edge readState site.lifted.input (.Label 0#u32) site.bytecode)
      (fun edge ready => LiftLiteral.primitiveWrite ready site.lifted.input operands destIndex op args edge
        site.bytecode) = ok (.Ok (), after))
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop : Prim}
    (lowerOf : ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args fail) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference sop)
        (args.val.map (CoreToFullSsa.operand site.entry.params.val))
        (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget site.fn site.base edge = some handler →
        rowBody = .caughtPrimitive (.reference sop)
          (args.val.map (CoreToFullSsa.operand site.entry.params.val))
          (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) handler))
    {srcs : List FullBeam.Src} {values : List FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] none)))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (reproc : ∀ p q : Process World, sop.eval runtime s.currentModule q values =
      reprocess q (sop.eval runtime s.currentModule p values))
    (outcomes : (∀ results proc trace, sop.eval runtime s.currentModule s.process values = .values results proc trace →
        ∃ v, results = [v] ∧ trace = []) ∧
      (∀ exc proc trace, sop.eval runtime s.currentModule s.process values = .failed exc proc trace → trace = []))
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        (args.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some values)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (safe : sop.eval runtime s.currentModule s.process values ≠ .malformed) :
    ExecOutcome runtime source program core s t :=
  handler_prim_site_process setting codeFits site uncaught stopAt within dispatch skipZero mono growsRead labelsR
    argD names body dstRange aliasFree lowerOf fetched srcsRead
    (OutcomeAgree.of_reprocess (eval := fun p => sop.eval runtime s.currentModule p values) reproc outcomes)
    (fun q exc proc trace run => by
      have own := reproc q q
      rw [run] at own
      simpa only [reprocess, PrimOutcome.failed.injEq, true_and, and_true] using own)
    reads nextPc process safe

/-! ### The opcodes -/


/-! ### A primitive on a failure label -/

/-- **A primitive with a nonzero failure label at a frame placement.** After the operand reads
(`reads`, ending at `readState`), `fail_edge` is the label's trampoline and `primitiveWrite` emits
the primitive row on it and writes `dst`. The source runs `sop` with the failure label resolved to
`pc` (`fetched`). The primitive returns (`fallibleValues`), or fails to the label (`fallibleJump`,
through the trampoline's landing path). The primitive may change the process (`agrees`): a bit read
moves the match context. `notTry`: `LABEL-NOT-TRY`: `site_label_not_try`. -/
theorem label_prim_site_rel (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (siteOther : LiftEffectFields.handlerOpcode ins.opcode = false)
    (siteBif : LiftBifFields.bifOpcode ins.opcode = false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {label : U32} (nonzero : label ≠ 0#u32)
    (listed : ∀ (st : FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) → label ∈ e0.edges.val)
    (notTry : LabelNotTry site label) -- `LABEL-NOT-TRY`: `site_label_not_try`
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    (tables : LiftEmissionEffects.effectTable readState = LiftEmissionEffects.effectTable site.state)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {operands : Slice beam.BeamArg} {destIndex : Usize} {dstArg : beam.BeamArg}
    {dst : LiftFrame.Register} (argD : Slice.index_usize operands destIndex = ok dstArg)
    (names : LiftDstNames.Names dstArg dst)
    (body : LiftLiteral.continueLift (FnLift.fail_edge readState site.lifted.input (.Label label) site.bytecode)
      (fun edge ready => LiftLiteral.primitiveWrite ready site.lifted.input operands destIndex op args edge
        site.bytecode) = ok (.Ok (), after))
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop top : Prim} {tops : List FullSsa.Operand}
    (lowerLabel : ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      site.fn.blocks.val[new.val]? = some row → row.params.val = [] →
      LiftSsaExt.exceptionTarget site.fn site.base new = none →
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args (some new)) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      rowBody = .reference (.prim ⟨top, tops,
          dsts.val.map (CoreToFullSsa.slot site.entry.params.val),
          some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩))
    {srcs : List FullBeam.Src} {values : List FullVal} {Good : List FullVal → Prop} {pc : Nat}
    (failPc : site.context.pc label.val = some pc)
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] (some pc))))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (agrees : ∀ tvalues, Good tvalues → ∀ q : Process World, { s.process with reds := 0 } = { q with reds := 0 } →
      OutcomeAgree 1 (sop.eval runtime s.currentModule s.process values) (top.eval runtime s.currentModule q tvalues))
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      (∃ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
        program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
          (.Prim dsts op args fail) (CoreToFullSsa.programLink core real.funTable) = some rowBody) →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        (∃ tvalues, tops.mapM (FullSsa.Operand.read ready.frame.regs) = some tvalues ∧ Good tvalues) ∧
        ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (safe : sop.eval runtime s.currentModule s.process values ≠ .malformed) :
    ExecOutcome runtime source program core s t := by
  have fits := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  -- the lifter's steps: the trampoline, the primitive, the write
  obtain ⟨edge, post, failRun, rest⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨failBlock, rfl, trampRun⟩ := LiftB0BifTrampoline.fail_edge_label nonzero failRun
  unfold LiftLiteral.primitiveWrite at rest
  obtain ⟨⟨dRes, emittedRes⟩, primRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
  unfold LiftLiteral.writeResult at rest
  simp only [argD, bind_ok] at rest
  unfold LiftLiteral.writeOperand at rest
  obtain ⟨⟨⟩, final, writeRun, finished⟩ := LiftLiteral.lift_continue_success rest
  rw [names.write] at writeRun
  obtain ⟨_, finalEq⟩ := Prod.mk.inj (Result.ok_injective finished)
  subst final
  unfold FnLift.prim1 at primRun
  obtain ⟨⟨d, allocated⟩, allocate, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨instruction, made, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨emitted, emitRun, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective primRun)
  obtain ⟨dsts, rfl, dstsVal⟩ := LiftControl.result_primitive_spec made
  -- the states along the dispatch
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := mono.fields
  have readyActive : readState.cur = some site.current := curR.trans site.active
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ site.prefixAt
  have preRows : site.state.blocks.val.length ≤ readState.blocks.val.length := growsRead.rows.length_le
  have rowsFinal := LiftB0BifCaught.dispatch_rows_le site stopAt within dispatch
  have trampGrow := LiftMixed.trampoline_rows_grow trampRun
  have allocFields : allocated = { post with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  obtain ⟨emitShape, emitBlocks⟩ := LiftLiteral.emit_fields emitRun
  have afterFrame := LiftB0MapSite.write_frame writeRun
  have emitLen : emitted.blocks.val.length = allocated.blocks.val.length := by
    revert emitBlocks
    cases allocated.cur with
    | none => intro h; rw [h]
    | some c => rintro ⟨_, _, _, h, _⟩; rw [h, List.length_set]
  have allocBlocks : allocated.blocks = post.blocks := by rw [allocFields]
  have afterBlocks : after.blocks = emitted.blocks := by rw [afterFrame]
  have readyFits : readState.blocks.val.length < 2 ^ 32 := by
    have : after.blocks.val.length = post.blocks.val.length := by rw [afterBlocks, emitLen, allocBlocks]
    omega
  obtain ⟨dest, id, edgeArgs, namedPre, numberedPre, present, edgePre, failVal, postShape, trow, postRows,
    trowParams, trowInstrs, trowTerm⟩ := LiftMixed.trampoline_shape trampRun readyFits
  have postActive : post.cur = some site.current := by rw [postShape]; exact readyActive
  have allocCur : allocated.cur = some site.current := by rw [allocFields]; exact postActive
  rw [allocCur] at emitBlocks
  obtain ⟨rowA, instrs, rowAAt, emittedBlocks, instrsVal⟩ := emitBlocks
  have readInside := (List.getElem?_eq_some_iff.mp rowAtF).1
  have postRowAt : post.blocks.val[site.current.val]? = some rowF := by
    rw [postRows, List.getElem?_append_left readInside]; exact rowAtF
  have rowSame : rowA = rowF := by
    rw [allocBlocks, postRowAt] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have nextAt : after.blocks.val[site.current.val]? = some { rowF with instrs } := by
    rw [afterBlocks, emittedBlocks, List.getElem?_set_self (by rw [allocBlocks, postRows]; simp; omega)]
  have afterActive : after.cur = some site.current := by
    rw [afterFrame]; change emitted.cur = _; rw [emitShape]; exact allocCur
  -- the row the dispatch leaves is a prefix of the placed row
  obtain ⟨next, nextWidth, afterEmission⟩ :=
    site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have retainedRows := site.lifted.emitsIn_retained afterEmission
  obtain ⟨finalRow, finalAt, _, finalGrows⟩ := retainedRows.1 _ _ nextAt
  obtain rfl := Option.some.inj (finalAt.symm.trans site.originalAt)
  have rowShape : instrs.val = rowF.instrs.val ++ [.Prim dsts op args (some failBlock)] := instrsVal
  have laterF : rowF.instrs.val <+: site.original.instrs.val := by
    have := finalGrows
    change instrs.val <+: _ at this
    rw [rowShape] at this
    exact (List.prefix_append _ _).trans this
  have primAt : site.original.instrs.val[rowF.instrs.val.length]? =
      some (.Prim dsts op args (some failBlock)) := by
    obtain ⟨tail, whole⟩ := finalGrows
    change instrs.val ++ tail = _ at whole
    rw [← whole, rowShape, List.append_assoc]
    simp
  -- value types and literals: the primitive's value is fresh after the trampoline
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have wideOf : ∀ st : FnLift, LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count st) st.regs.val := by
    intro st _ v _
    have : v.val < 2 ^ 32 := valId_lt v
    omega
  have heldOf : ∀ st : FnLift, LiftEmissionGrowth.Keeps (2 ^ 32) st st := fun st =>
    ⟨rfl, le_refl _, .refl _, ⟨wideOf st, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have allocPost := LiftEmissionGrowth.Worker.new_val _ _ (heldOf post) _ allocate
  have emitPost := LiftEmissionGrowth.Worker.emit _ _ allocPost.2.1 _ emitRun
  have writePost := LiftEmissionGrowth.Worker.write _ _ _ _ _ emitPost.1
    (show d.val < max (2 ^ 32) _ by have : d.val < 2 ^ 32 := valId_lt d
                                    omega) _ writeRun
  have postBelow : post.val_types.val.length < 2 ^ 32 := by
    have c2 := emitPost.2.1
    have c3 := writePost.2.1
    have c1 := allocPost.2.2.1
    simp only [LiftEmissionGrowth.count] at c1 c2 c3
    omega
  obtain ⟨_, allocTypes, dVal⟩ := LiftReadPrefix.new_val_shape allocate postBelow
  have postTypes : post.val_types = readState.val_types := by rw [postShape]
  have postLits : post.new_lits = readState.new_lits := by rw [postShape]
  have keptAfter := writePost.1
  have typesF : readState.val_types.val <+: site.fn.val_types.val := by
    rw [← postTypes]; exact keptAfter.2.2.2.2.2.2.2.1.trans typesKept
  have litsF : readState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← postLits]; exact keptAfter.2.2.2.2.2.2.2.2.trans litsKept
  have freshD : readState.val_types.val.length ≤ d.val := by rw [dVal, postTypes]
  -- the frame fields the reads keep
  have preParams : readState.param_regs = site.state.param_regs := congrArg (fun x => x.2.2.2.2.1) tables
  have preNumbers : readState.ssa_of = site.state.ssa_of := congrArg (fun x => x.2.2.2.2.2.1) tables
  -- the operand reads
  obtain ⟨_, _, linkedBody, keptStep, _, linkedRow, _⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at site setting.links
      (LiftSsaExt.module_function_at_of_callee unique site.linked) fits
      (i := rowF.instrs.val.length - site.prefixRow.instrs.val.length)
      (by rw [Nat.add_sub_cancel' grownF.length_le]; exact primAt)
  obtain ⟨newEdge, keptShape⟩ := set_instr_edge_prim_shape keptStep
  obtain ⟨ready, events, setup, done, ⟨tvalues, targetRead, good⟩, readKept⟩ :=
    reads rowF rowAtF laterF typesF litsF ⟨dsts, newEdge, linkedBody, keptShape ▸ linkedRow⟩
  -- the trampoline and the label it lands on
  have member := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ member)
  obtain ⟨st0, entered⟩ := placementEntered core site
  have listedFinal := listed_final_of_listed site width entered stopAt within found siteBif listed
  have failNe : site.current.val ≠ failBlock.val := by
    have := (List.getElem?_eq_some_iff.mp rowAtF).1
    omega
  have postAfter : post.blocks.val.length ≤ after.blocks.val.length := by
    rw [afterBlocks, emitLen, allocBlocks]
  have closedRow : after.blocks.val[failBlock.val]? = post.blocks.val[failBlock.val]? := by
    rw [afterBlocks, emittedBlocks, List.getElem?_set_ne failNe, allocBlocks]
  have away : after.cur ≠ some failBlock := by
    rw [afterActive]
    intro same
    exact failNe (congrArg UScalar.val (Option.some.inj same))
  have edgeOf : ssa.verify.instr_edge (.Prim dsts op args (some failBlock)) = ok (some failBlock) := rfl
  have failEdge := site.instr_edge_successor primAt edgeOf
  obtain ⟨pc', dense, landing, count, pcAt, rankDense, ⟨trowE, trowAt, _⟩, reachedT, ⟨rowD, rowDAt, rowDParams⟩,
    plainOf, landingPath, pending⟩ := trampoline_landing argsRead setting codeFits site stopAt within
      found siteOther listedFinal regsR preParams preNumbers labelsR preRows trampRun dispatch postAfter
      closedRow away failEdge ready.frame.regs readKept
  obtain rfl := Option.some.inj (pcAt.symm.trans failPc)
  -- the primitive at the read point
  have grown := done.grows.length_le
  obtain ⟨ids, updated, new, rowBody, step, newAt, newRank, lowered, atCode⟩ :=
    site.fetch_edge_instruction setting.links (LiftSsaExt.module_function_at_of_callee unique site.linked) fits
      (i := rowF.instrs.val.length - site.prefixRow.instrs.val.length)
      (by rw [Nat.add_sub_cancel' grown]; exact primAt) trowAt reachedT
  have updatedEq := LiftMixed.set_instr_edge_prim step (new := new) (by simpa using newAt)
  subst updatedEq
  have newDense : new = dense := UScalar.eq_of_val_eq (by rw [newRank, rankDense])
  subst newDense
  obtain rfl := lowerLabel dsts new rowD rowBody rowDAt rowDParams (plainOf notTry) lowered
  have writes : dsts.val.map (CoreToFullSsa.slot site.entry.params.val) =
      [CoreToFullSsa.slot site.entry.params.val d] := by rw [dstsVal]; rfl
  have readyAt : program.fetch ready.frame.point = some (.reference (.prim ⟨top, tops,
      dsts.val.map (CoreToFullSsa.slot site.entry.params.val),
      some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩)) := by
    rw [done.point]; exact atCode
  have sameModule : s.currentModule = ready.currentModule := by
    show s.frame.point.modAtom = ready.frame.point.modAtom
    rw [done.point, site.sourceMod, site.functionMod, site.targetPc]
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, setup.process]
  have agreed := agrees _ good ready.process processReady
  have evalT : (LiftSsaExt.Primitive.reference top).eval runtime ready.currentModule ready.process tvalues =
      top.eval runtime s.currentModule ready.process tvalues := by
    simp only [LiftSsaExt.Primitive.eval]
    rw [← sameModule]
  rcases agreed.cases_one with ⟨v, p, q, outcome, targetOutcome, processOut⟩ |
    ⟨exc, p, q, outcome, targetOutcome, processOut⟩ | outcome
  · -- the primitive returns: the destination is written
    rw [targetOutcome] at evalT
    have emittedLay : emitted.lay = site.state.lay := by
      rw [emitShape, allocFields]; change post.lay = _; rw [postShape]; exact layR
    have emittedRegs : emitted.regs = site.state.regs := by
      rw [emitShape, allocFields]; change post.regs = _; rw [postShape]; exact regsR
    have dstRangeE : dst.inRange emitted := by
      cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
    have sizedE : LiftFrame.RegistersSized emitted := by
      have w := site.registerWidth
      unfold LiftFrame.RegistersSized at w ⊢
      rw [emittedRegs, emittedLay]; exact w
    obtain ⟨writeShape, writeRegs⟩ := LiftF0Sites.write_register dstRangeE sizedE writeRun
    have layoutA : after.lay = site.state.lay := by rw [writeShape]; exact emittedLay
    have liftSame : dst.liftSlot emitted = dst.liftSlot site.state := by
      cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
    have writtenRegs : after.regs.val = readState.regs.val.set (dst.liftSlot site.state) (some d) := by
      rw [writeRegs, emittedRegs, liftSame, regsR]
    have stackA : after.hstack = site.state.hstack := by
      rw [writeShape]; change emitted.hstack = _
      rw [emitShape, allocFields]; change post.hstack = _; rw [postShape]; exact hstackR
    have targetPcA : ready.advance.frame.point =
        { t.frame.point with pc := t.frame.point.pc +
          (({ rowF with instrs } : ssa.SsaBlock).instrs.val.length - site.prefixRow.instrs.val.length) } := by
      have lenN : ({ rowF with instrs } : ssa.SsaBlock).instrs.val.length = rowF.instrs.val.length + 1 := by
        change instrs.val.length = _; rw [rowShape]; simp
      show { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
      rw [done.point, lenN]
      simp only
      congr 1
      omega
    have handlersReady : FrameHandlersAgree site.context site.state s.frame ready.frame :=
      LiftB0MapSite.handlers_of_same site.handlers done.handlersTarget.1 done.handlersTarget.2
    have resume := LiftPrimDispatchSites.FramePlacement.prim_write_successor (value := v) site done
      stopAt within dispatch nextWidth afterActive nextAt (by rw [nextWidth, skipZero]; exact nextPc) targetPcA
      dstRange aliasFree layoutA writtenRegs stackA freshD handlersReady
    exact .ofValues fetched srcsRead outcome rfl ⟨_, .placed site (.fallibleValues fetched srcsRead outcome rfl setup readyAt
      (.inl ⟨_, .reference _ _ _ _⟩) targetRead evalT rfl processOut
      (by simp [FullSsa.bindResults, writes]) resume)⟩
  · -- the primitive fails: the fail label
    rw [targetOutcome] at evalT
    let failPoint : Point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base new.val⟩
    have frameEq : (ready.atPc (CoreToFullSsa.blockPc site.fn site.base new.val)).frame =
        { t.frame with point := failPoint, regs := ready.frame.regs } := by
      have modEq : ready.frame.point.modAtom = site.fn.mod_atom.val := by rw [done.point, site.targetPc]
      obtain ⟨hh, hc⟩ := done.handlersTarget
      simp only [State.atPc]
      revert hh hc modEq
      generalize ready.frame = rf
      intro hh hc modEq
      obtain ⟨⟨m, q⟩, r, h, c⟩ := rf
      simp only at hh hc modEq
      subst hh hc modEq
      rfl
    exact .ofJump fetched srcsRead outcome ⟨_, .placed site (.fallibleJump fetched srcsRead outcome setup readyAt
      (.reference _ _ _ _) targetRead evalT rfl processOut (frameEq ▸ landingPath) (.inr pending))⟩
  · exact absurd outcome safe

/-- `label_prim_site_rel` for a row that holds the source primitive on operands that read the source values. -/
theorem label_prim_site_process (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (siteOther : LiftEffectFields.handlerOpcode ins.opcode = false)
    (siteBif : LiftBifFields.bifOpcode ins.opcode = false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {label : U32} (nonzero : label ≠ 0#u32)
    (listed : ∀ (st : FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) → label ∈ e0.edges.val)
    (notTry : LabelNotTry site label) -- `LABEL-NOT-TRY`: `site_label_not_try`
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    (tables : LiftEmissionEffects.effectTable readState = LiftEmissionEffects.effectTable site.state)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {operands : Slice beam.BeamArg} {destIndex : Usize} {dstArg : beam.BeamArg}
    {dst : LiftFrame.Register} (argD : Slice.index_usize operands destIndex = ok dstArg) (names : LiftDstNames.Names dstArg dst)
    (body : LiftLiteral.continueLift (FnLift.fail_edge readState site.lifted.input (.Label label) site.bytecode)
      (fun edge ready => LiftLiteral.primitiveWrite ready site.lifted.input operands destIndex op args edge
        site.bytecode) = ok (.Ok (), after))
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop : Prim}
    (lowerLabel : ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      site.fn.blocks.val[new.val]? = some row → row.params.val = [] →
      LiftSsaExt.exceptionTarget site.fn site.base new = none →
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args (some new)) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      rowBody = .reference (.prim ⟨sop, args.val.map (CoreToFullSsa.operand site.entry.params.val),
          dsts.val.map (CoreToFullSsa.slot site.entry.params.val),
          some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩))
    {srcs : List FullBeam.Src} {values : List FullVal} {pc : Nat}
    (failPc : site.context.pc label.val = some pc)
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] (some pc))))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (agrees : ∀ q : Process World, { s.process with reds := 0 } = { q with reds := 0 } →
      OutcomeAgree 1 (sop.eval runtime s.currentModule s.process values) (sop.eval runtime s.currentModule q values))
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        (args.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some values ∧
        ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (safe : sop.eval runtime s.currentModule s.process values ≠ .malformed) :
    ExecOutcome runtime source program core s t :=
  label_prim_site_rel argsRead setting codeFits site stopAt within found siteOther siteBif dispatch skipZero
    nonzero listed notTry mono growsRead labelsR tables argD names body dstRange aliasFree lowerLabel failPc fetched
    srcsRead
    (Good := (· = values)) (fun _ same => by cases same; exact agrees)
    (fun readRow h1 h2 h3 h4 _ => by
      obtain ⟨ready, events, a, b, c, d⟩ := reads readRow h1 h2 h3 h4
      exact ⟨ready, events, a, b, ⟨_, c, rfl⟩, d⟩)
    nextPc process safe

/-- `label_prim_site_process` for a primitive that neither reads nor changes the process. -/
theorem label_prim_site (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (siteOther : LiftEffectFields.handlerOpcode ins.opcode = false)
    (siteBif : LiftBifFields.bifOpcode ins.opcode = false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {label : U32} (nonzero : label ≠ 0#u32)
    (listed : ∀ (st : FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) → label ∈ e0.edges.val)
    (notTry : LabelNotTry site label) -- `LABEL-NOT-TRY`: `site_label_not_try`
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    (tables : LiftEmissionEffects.effectTable readState = LiftEmissionEffects.effectTable site.state)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {operands : Slice beam.BeamArg} {destIndex : Usize} {dstArg : beam.BeamArg}
    {dst : LiftFrame.Register} (argD : Slice.index_usize operands destIndex = ok dstArg) (names : LiftDstNames.Names dstArg dst)
    (body : LiftLiteral.continueLift (FnLift.fail_edge readState site.lifted.input (.Label label) site.bytecode)
      (fun edge ready => LiftLiteral.primitiveWrite ready site.lifted.input operands destIndex op args edge
        site.bytecode) = ok (.Ok (), after))
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop : Prim}
    (lowerLabel : ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      site.fn.blocks.val[new.val]? = some row → row.params.val = [] →
      LiftSsaExt.exceptionTarget site.fn site.base new = none →
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args (some new)) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      rowBody = .reference (.prim ⟨sop, args.val.map (CoreToFullSsa.operand site.entry.params.val),
          dsts.val.map (CoreToFullSsa.slot site.entry.params.val),
          some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩))
    {srcs : List FullBeam.Src} {values : List FullVal} {pc : Nat}
    (failPc : site.context.pc label.val = some pc)
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] (some pc))))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (reproc : ∀ p q : Process World, sop.eval runtime s.currentModule q values =
      reprocess q (sop.eval runtime s.currentModule p values))
    (outcomes : (∀ results proc trace, sop.eval runtime s.currentModule s.process values =
        .values results proc trace → ∃ v, results = [v] ∧ trace = []) ∧
      (∀ exc proc trace, sop.eval runtime s.currentModule s.process values = .failed exc proc trace → trace = []))
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        (args.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some values ∧
        ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (safe : sop.eval runtime s.currentModule s.process values ≠ .malformed) :
    ExecOutcome runtime source program core s t :=
  label_prim_site_process argsRead setting codeFits site stopAt within found siteOther siteBif dispatch skipZero
    nonzero listed notTry mono growsRead labelsR tables argD names body dstRange aliasFree lowerLabel failPc fetched
    srcsRead (OutcomeAgree.of_reprocess (eval := fun p => sop.eval runtime s.currentModule p values) reproc outcomes)
    reads nextPc process safe

/-! ### `get_record_field` (191) -/

/-- `getRecordField` neither reads nor changes the process. -/
theorem record_field_reprocess (runtime : Runtime World) (ref : RecordRef) (field : Nat)
    (args : List FullVal) (caller : Nat) (p q : Process World) :
    (Prim.getRecordField ref field).eval runtime caller q args =
      reprocess q ((Prim.getRecordField ref field).eval runtime caller p args) := by
  rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp [Prim.eval, evalIndependent, reprocess]
  · cases x
    case record modAtom nameAtom visibility fields =>
      simp only [Prim.eval, evalIndependent]
      by_cases adm : ref.admits modAtom nameAtom visibility = true
      · cases hf : fields.find? (fun x => x.1 == field) with
        | none => simp [adm, hf, reprocess]
        | some pair => obtain ⟨a, b⟩ := pair; simp [adm, hf, reprocess]
      · simp [adm, reprocess]
    all_goals simp [Prim.eval, evalIndependent, reprocess]
  · simp [Prim.eval, evalIndependent, reprocess]

/-- `getRecordField` answers one value and no events, or raises with no events. -/
theorem record_field_shape (runtime : Runtime World) (ref : RecordRef) (field : Nat)
    (args : List FullVal) (caller : Nat) (p : Process World) :
    (∀ results proc trace, (Prim.getRecordField ref field).eval runtime caller p args =
        .values results proc trace → ∃ v, results = [v] ∧ trace = []) ∧
    (∀ exc proc trace, (Prim.getRecordField ref field).eval runtime caller p args =
        .failed exc proc trace → trace = []) := by
  rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp [Prim.eval, evalIndependent]
  · cases x
    case record modAtom nameAtom visibility fields =>
      simp only [Prim.eval, evalIndependent]
      by_cases adm : ref.admits modAtom nameAtom visibility = true
      · cases hf : fields.find? (fun x => x.1 == field) with
        | none => simp [adm, hf]
        | some pair =>
          obtain ⟨a, b⟩ := pair
          simp only [adm, hf, if_true]
          refine ⟨fun results proc trace h => ?_, fun exc proc trace h => ?_⟩
          · cases h; exact ⟨b, rfl, rfl⟩
          · cases h
      · simp [adm]
    all_goals simp [Prim.eval, evalIndependent]
  · simp [Prim.eval, evalIndependent]

/-- The `GetRecordField` row lowers to its reference primitive (only in an extended program): with
no edge the ordinary primitive row, with an edge to a handler landing the caught primitive row. -/
theorem lower_get_record_field_of {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {argsV : alloc.vec.Vec ssa.ValId} {ref : ssa.RecordRef} {field : U32} :
    ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.GetRecordField ref field) argsV fail)
        (CoreToFullSsa.programLink core funIndex) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference (.getRecordField (CoreToFullSsa.recordRef ref) field.val))
        (argsV.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget f base edge = some handler →
        rowBody = .caughtPrimitive (.reference (.getRecordField (CoreToFullSsa.recordRef ref) field.val))
          (argsV.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  intro dsts fail rowBody lowered
  cases program with
  | reference old =>
    exfalso
    cases fail <;> simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    refine ⟨fun hf => ?_, fun edge handler hf caught => ?_⟩
    · subst hf
      simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
        CoreToFullSsa.Internal.continuation, primitiveBlock, LiftSsaExt.rawFailure] at lowered
      subst lowered
      exact .reference _ _ _ _
    · subst hf
      cases hc : CoreToFullSsa.Internal.continuation f base (some edge) with
      | none =>
        simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
          hc] at lowered
      | some a =>
        simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
          hc, LiftSsaExt.rawFailure] at lowered
        subst lowered
        simp [primitiveBlock, caught]

/-- The lifter's `get_record_field`, its parts: the record read, the reference and field atoms, then
`fail_edge` and the primitive write. -/
theorem record_field_get_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg}
    {index : Usize} (run : recordFieldGet input operands index st = ok (.Ok (), after)) :
    ∃ (container : beam.BeamArg) (v : ssa.ValId) (ready : FnLift) (recordArg : beam.BeamArg)
      (ref : ssa.RecordRef) (fieldArg : beam.BeamArg) (field : U32) (failure : beam.BeamArg),
      Slice.index_usize operands 1#usize = ok container ∧
      FnLift.read st input container index = ok (.Ok v, ready) ∧
      Slice.index_usize operands 2#usize = ok recordArg ∧
      FnLift.record_ref ready input recordArg index = ok (.Ok ref) ∧
      Slice.index_usize operands 3#usize = ok fieldArg ∧
      FnLift.global_atom ready input fieldArg index = ok (.Ok field) ∧
      Slice.index_usize operands 0#usize = ok failure ∧
      LiftLiteral.continueLift (FnLift.fail_edge ready input failure index)
        (fun edge ready' => LiftLiteral.primitiveWrite ready' input operands 4#usize (.GetRecordField ref field)
          (LiftGuard.singletonArgument v) edge index) = ok (.Ok (), after) := by
  unfold recordFieldGet at run
  obtain ⟨container, cAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, ready, readRun, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨recordArg, rAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ref, ready1, refRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.checkedStep at refRun
  obtain ⟨status, refRead, refRun⟩ := (bind_eq_ok _ _ _).mp refRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective refRun)
  obtain ⟨fieldArg, fAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨field, ready2, fieldRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.checkedStep at fieldRun
  obtain ⟨status', fieldRead, fieldRun⟩ := (bind_eq_ok _ _ _).mp fieldRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fieldRun)
  obtain ⟨failure, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨container, v, ready, recordArg, ref, fieldArg, field, failure, cAt, readRun, rAt, refRead, fAt,
    fieldRead, failAt, run⟩

/-- **`get_record_field` (191) with failure label `0`, at a frame placement.** The source reads the
record and runs `getRecordField` (`fetched`, no failure label); the target reads the record and runs
the linked `GetRecordField` row on the handler edge. `named`: the decoded reference and field are the
lifter's (`record_ref`, `global_atom`). -/
theorem record_field_raise_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 191#u16)
    {srcArg : beam.BeamArg} {dst : LiftFrame.Register}
    (argF : Slice.index_usize ins.args.deref 0#usize = ok (.Label 0#u32))
    (argS : Slice.index_usize ins.args.deref 1#usize = ok srcArg)
    {dstArg : beam.BeamArg} (argD : Slice.index_usize ins.args.deref 4#usize = ok dstArg) (names : LiftDstNames.Names dstArg dst)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (inRange : LiftReadPrefix.ArgInRange site.state srcArg)
    {src : FullBeam.Src} {x : FullVal}
    (decoded : site.context.src srcArg = some src) (value : src.read s.frame.regs = some x)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {ref : RecordRef} {field : Nat}
    (named : ∀ (st : FnLift) (recordArg fieldArg : beam.BeamArg) (r : ssa.RecordRef) (f : U32),
      Slice.index_usize ins.args.deref 2#usize = ok recordArg →
      Slice.index_usize ins.args.deref 3#usize = ok fieldArg →
      FnLift.record_ref st site.lifted.input recordArg site.bytecode = ok (.Ok r) →
      FnLift.global_atom st site.lifted.input fieldArg site.bytecode = ok (.Ok f) →
      CoreToFullSsa.recordRef r = ref ∧ f.val = field)
    (fetched : source.fetch s.frame.point = some (.reference (.exec (.getRecordField ref field) [src]
      [dst.beamSlot] none)))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ExecOutcome runtime source program core s t := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨mapped, skipZero⟩ := LiftLiteral.data_dispatch_parts (kind := .getRecordField) found opcode dispatch
  change FnLift.lift_map_or_record _ _ _ 191#u16 _ = _ at mapped
  rw [lift_record_field_get_eq] at mapped
  obtain ⟨container, v, readState, recordArg, r, fieldArg, f, failure, cAt, readRun, rAt, refRun, fAt,
    fieldRun, failAt, body⟩ := record_field_get_parts mapped
  obtain rfl := Result.ok_injective (argS.symm.trans cAt)
  obtain rfl := Result.ok_injective (argF.symm.trans failAt)
  obtain ⟨rfl, rfl⟩ := named _ _ _ _ _ rAt fAt refRun fieldRun
  have growsRead : LiftEmissionGrowth.Grows site.state readState :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1
  have labelsR : readState.label_block = site.state.label_block :=
    congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun)
  have srcsRead : [src].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
    rw [List.mapM_cons, value]; rfl
  have argsVal : (LiftGuard.singletonArgument v).val = [v] := by
    simp [LiftGuard.singletonArgument, alloc.slice.Slice.into_vec, alloc.vec.Vec.val]
  exact handler_prim_site setting codeFits site uncaught stopAt within dispatch skipZero
    (LiftReadPrefix.read_mono readRun site.active) growsRead labelsR argD names body dstRange aliasFree
    lower_get_record_field_of fetched srcsRead
    (fun p q => record_field_reprocess runtime _ _ [x] _ p q)
    (record_field_shape runtime _ _ [x] _ _)
    (fun readRow rowAt later typesP litsP => by
      let events : Trace := []
      obtain ⟨ready, run, done, operandRead⟩ := LiftReadPrefix.read_prefix site projected unique fits
        readRun decoded value inRange linked litsP rowAt later typesP
      refine ⟨ready, events, run, done, ?_⟩
      rw [argsVal]
      simp [operandRead])
    nextPc process (not_malformed_of_step fetched srcsRead moves)

/-- The `effect_of` of a `get_record_field` lists its nonzero fail label. -/
theorem record_field_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (isField : ins.opcode = 191#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {label : U32} (failArg : ins.args.val[0]? = some (.Label label)) (nonzero : label ≠ 0#u32) :
    label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [isField] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, failed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e2, used, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e3, defined, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  have same : a0 = .Label label := by
    obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
    have hh : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
    change ins.args.val[0]? = some a0 at hh
    rw [hh] at failArg
    exact Option.some.inj failArg
  subst same
  rw [LiftB0MapSite.def_arg_edges defined, LiftB0MapSite.use_arg_edges used]
  exact LiftB0BifTrampoline.fail_arg_label nonzero failed

/-- The `GetRecordField` row on a plain label edge lowers to its reference primitive with that
failure block. -/
theorem lower_get_record_field_label {program : LiftSsaExt.Program} {core : ssa.SsaProgram}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {argsV : alloc.vec.Vec ssa.ValId}
    {ref : ssa.RecordRef} {field : U32} :
    ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      f.blocks.val[new.val]? = some row → row.params.val = [] → LiftSsaExt.exceptionTarget f base new = none →
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.GetRecordField ref field) argsV (some new))
        (CoreToFullSsa.programLink core funIndex) = some rowBody →
      rowBody = .reference (.prim ⟨.getRecordField (CoreToFullSsa.recordRef ref) field.val,
        argsV.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry),
        some (CoreToFullSsa.blockPc f base new.val)⟩) := by
  intro dsts new row rowBody found empty plain lowered
  have next := LiftSsaExt.continuation_some (base := base) found empty
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.prim, primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain] at lowered
    exact lowered.symm

/-- **`get_record_field` (191) with a nonzero failure label, at a frame placement.** The source
reads the record and runs `getRecordField` with the label resolved to `pc`; the target reads the
record and runs the linked `GetRecordField` row on the label's trampoline. `named` as in
`record_field_raise_site`. -/
theorem record_field_jump_site (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 191#u16)
    {label : U32} (nonzero : label ≠ 0#u32) (notTry : LabelNotTry site label)
      -- `LABEL-NOT-TRY`: `site_label_not_try`
    {srcArg : beam.BeamArg} {dst : LiftFrame.Register}
    (argF : Slice.index_usize ins.args.deref 0#usize = ok (.Label label))
    (argS : Slice.index_usize ins.args.deref 1#usize = ok srcArg)
    {dstArg : beam.BeamArg} (argD : Slice.index_usize ins.args.deref 4#usize = ok dstArg) (names : LiftDstNames.Names dstArg dst)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (inRange : LiftReadPrefix.ArgInRange site.state srcArg)
    {src : FullBeam.Src} {x : FullVal}
    (decoded : site.context.src srcArg = some src) (value : src.read s.frame.regs = some x)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {ref : RecordRef} {field : Nat}
    (named : ∀ (st : FnLift) (recordArg fieldArg : beam.BeamArg) (r : ssa.RecordRef) (f : U32),
      Slice.index_usize ins.args.deref 2#usize = ok recordArg →
      Slice.index_usize ins.args.deref 3#usize = ok fieldArg →
      FnLift.record_ref st site.lifted.input recordArg site.bytecode = ok (.Ok r) →
      FnLift.global_atom st site.lifted.input fieldArg site.bytecode = ok (.Ok f) →
      CoreToFullSsa.recordRef r = ref ∧ f.val = field)
    {pc : Nat} (failPc : site.context.pc label.val = some pc)
    (fetched : source.fetch s.frame.point = some (.reference (.exec (.getRecordField ref field) [src]
      [dst.beamSlot] (some pc))))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ExecOutcome runtime source program core s t := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨mapped, skipZero⟩ := LiftLiteral.data_dispatch_parts (kind := .getRecordField) found opcode dispatch
  change FnLift.lift_map_or_record _ _ _ 191#u16 _ = _ at mapped
  rw [lift_record_field_get_eq] at mapped
  obtain ⟨container, v, readState, recordArg, r, fieldArg, f, failure, cAt, readRun, rAt, refRun, fAt,
    fieldRun, failAt, body⟩ := record_field_get_parts mapped
  obtain rfl := Result.ok_injective (argS.symm.trans cAt)
  obtain rfl := Result.ok_injective (argF.symm.trans failAt)
  obtain ⟨rfl, rfl⟩ := named _ _ _ _ _ rAt fAt refRun fieldRun
  have readMono := LiftReadPrefix.read_mono readRun site.active
  have growsRead : LiftEmissionGrowth.Grows site.state readState :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1
  have labelsR : readState.label_block = site.state.label_block :=
    congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun)
  have tables := LiftEmissionEffects.Worker.read _ _ _ _ _ readRun
  have srcsRead : [src].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
    rw [List.mapM_cons, value]; rfl
  have argsVal : (LiftGuard.singletonArgument v).val = [v] := by
    simp [LiftGuard.singletonArgument, alloc.slice.Slice.into_vec, alloc.vec.Vec.val]
  have failArg0 : ins.args.val[0]? = some (.Label label) := by
    obtain ⟨inside, h⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ argF
    simp only [BeamcProofs.Ssa.deref_val] at inside h
    change ins.args.val[(0#usize).val]? = _
    rw [List.getElem?_eq_getElem inside, h]
  exact label_prim_site argsRead setting codeFits site stopAt within found (by rw [opcode]; decide)
    (by rw [opcode]; decide) dispatch skipZero nonzero
    (fun st e0 run => record_field_edges found opcode run failArg0 nonzero) notTry
    readMono growsRead labelsR tables argD names body dstRange aliasFree
    lower_get_record_field_label failPc fetched srcsRead
    (fun p q => record_field_reprocess runtime _ _ [x] _ p q)
    (record_field_shape runtime _ _ [x] _ _)
    (fun readRow rowAt later typesP litsP => by
      have typesKept1 : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
          site.fn.val_types.val[id.val]? = some ty := by
        intro id ty found'
        obtain ⟨more, whole⟩ := typesP
        rw [← whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found').1]; exact found'
      let events : Trace := []
      obtain ⟨ready, run, done, operandRead, grows⟩ := LiftReadPrefix.read_step (runtime := runtime) site
        projected unique fits (LiftReadPrefix.ReadDone.start site) readRun decoded value inRange linked litsP rowAt
        later typesKept1 site.lifted.fits.2 (site.lifted.values_fit typesP |> fun h => by
          have := readMono.types.length_le; omega)
      refine ⟨ready, events, run, done, ?_, fun a small => grows.kept a small⟩
      rw [argsVal]
      simp [operandRead])
    nextPc process (not_malformed_of_step_at fetched srcsRead moves)

/-! ### Either failure route -/

/-- **A primitive on `fail_edge` at a frame placement**, either route: label `0`
(`handler_prim_site`) or a nonzero label (`label_prim_site`). `failOf` says how the source decoded
the failure label. -/
theorem fail_prim_site (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (siteOther : LiftEffectFields.handlerOpcode ins.opcode = false)
    (siteBif : LiftBifFields.bifOpcode ins.opcode = false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {label : U32}
    (listed : label ≠ 0#u32 → ∀ (st : FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) → label ∈ e0.edges.val)
    (notTry : label ≠ 0#u32 → LabelNotTry site label) -- `LABEL-NOT-TRY`: `site_label_not_try`
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    (tables : LiftEmissionEffects.effectTable readState = LiftEmissionEffects.effectTable site.state)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {operands : Slice beam.BeamArg} {destIndex : Usize} {dstArg : beam.BeamArg}
    {dst : LiftFrame.Register} (argD : Slice.index_usize operands destIndex = ok dstArg) (names : LiftDstNames.Names dstArg dst)
    (body : LiftLiteral.continueLift (FnLift.fail_edge readState site.lifted.input (.Label label) site.bytecode)
      (fun edge ready => LiftLiteral.primitiveWrite ready site.lifted.input operands destIndex op args edge
        site.bytecode) = ok (.Ok (), after))
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop : Prim}
    (lowerOf : ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args fail) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference sop)
        (args.val.map (CoreToFullSsa.operand site.entry.params.val))
        (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget site.fn site.base edge = some handler →
        rowBody = .caughtPrimitive (.reference sop)
          (args.val.map (CoreToFullSsa.operand site.entry.params.val))
          (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) handler))
    (lowerLabel : ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      site.fn.blocks.val[new.val]? = some row → row.params.val = [] →
      LiftSsaExt.exceptionTarget site.fn site.base new = none →
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args (some new)) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      rowBody = .reference (.prim ⟨sop, args.val.map (CoreToFullSsa.operand site.entry.params.val),
          dsts.val.map (CoreToFullSsa.slot site.entry.params.val),
          some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩))
    {srcs : List FullBeam.Src} {values : List FullVal} {fail : Option Nat}
    (failOf : (label = 0#u32 ∧ fail = none) ∨
      (label ≠ 0#u32 ∧ ∃ pc, fail = some pc ∧ site.context.pc label.val = some pc))
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] fail)))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (reproc : ∀ p q : Process World, sop.eval runtime s.currentModule q values =
      reprocess q (sop.eval runtime s.currentModule p values))
    (outcomes : (∀ results proc trace, sop.eval runtime s.currentModule s.process values =
        .values results proc trace → ∃ v, results = [v] ∧ trace = []) ∧
      (∀ exc proc trace, sop.eval runtime s.currentModule s.process values = .failed exc proc trace → trace = []))
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        (args.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some values ∧
        ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ExecOutcome runtime source program core s t := by
  have safe := not_malformed_of_step_at fetched srcsRead moves
  rcases failOf with ⟨rfl, rfl⟩ | ⟨nonzero, pc, rfl, failPc⟩
  · exact handler_prim_site setting codeFits site uncaught stopAt within dispatch skipZero mono growsRead
      labelsR argD names body dstRange aliasFree lowerOf fetched srcsRead reproc outcomes
      (fun readRow h1 h2 h3 h4 => by
        obtain ⟨ready, events, a, b, c, _⟩ := reads readRow h1 h2 h3 h4
        exact ⟨ready, events, a, b, c⟩)
      nextPc process safe
  · exact label_prim_site argsRead setting codeFits site stopAt within found siteOther siteBif dispatch skipZero
      nonzero (listed nonzero) (notTry nonzero) mono growsRead labelsR tables argD names body dstRange aliasFree
      lowerLabel failPc fetched srcsRead reproc outcomes reads nextPc process safe

/-- `fail_prim_site` for a row that may hold another primitive on operands of its own (`handler_prim_site_rel`,
`label_prim_site_rel`). -/
theorem fail_prim_site_rel (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (siteOther : LiftEffectFields.handlerOpcode ins.opcode = false)
    (siteBif : LiftBifFields.bifOpcode ins.opcode = false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {label : U32}
    (listed : label ≠ 0#u32 → ∀ (st : FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) → label ∈ e0.edges.val)
    (notTry : label ≠ 0#u32 → LabelNotTry site label) -- `LABEL-NOT-TRY`: `site_label_not_try`
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    (tables : LiftEmissionEffects.effectTable readState = LiftEmissionEffects.effectTable site.state)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {operands : Slice beam.BeamArg} {destIndex : Usize} {dstArg : beam.BeamArg}
    {dst : LiftFrame.Register} (argD : Slice.index_usize operands destIndex = ok dstArg)
    (names : LiftDstNames.Names dstArg dst)
    (body : LiftLiteral.continueLift (FnLift.fail_edge readState site.lifted.input (.Label label) site.bytecode)
      (fun edge ready => LiftLiteral.primitiveWrite ready site.lifted.input operands destIndex op args edge
        site.bytecode) = ok (.Ok (), after))
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop top : Prim} {tops : List FullSsa.Operand}
    (lowerOf : ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args fail) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference top) tops
        (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget site.fn site.base edge = some handler →
        rowBody = .caughtPrimitive (.reference top) tops
          (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) handler))
    (lowerLabel : ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      site.fn.blocks.val[new.val]? = some row → row.params.val = [] →
      LiftSsaExt.exceptionTarget site.fn site.base new = none →
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args (some new)) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      rowBody = .reference (.prim ⟨top, tops,
          dsts.val.map (CoreToFullSsa.slot site.entry.params.val),
          some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩))
    {srcs : List FullBeam.Src} {values : List FullVal} {Good : List FullVal → Prop} {fail : Option Nat}
    (failOf : (label = 0#u32 ∧ fail = none) ∨
      (label ≠ 0#u32 ∧ ∃ pc, fail = some pc ∧ site.context.pc label.val = some pc))
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] fail)))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (agrees : ∀ tvalues, Good tvalues → ∀ q : Process World, { s.process with reds := 0 } = { q with reds := 0 } →
      OutcomeAgree 1 (sop.eval runtime s.currentModule s.process values) (top.eval runtime s.currentModule q tvalues))
    (failKeeps : ∀ tvalues, Good tvalues → ∀ (q : Process World) exc proc trace,
      sop.eval runtime s.currentModule q values = .failed exc proc trace ∨
        top.eval runtime s.currentModule q tvalues = .failed exc proc trace → proc = q)
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      (∃ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
        program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
          (.Prim dsts op args fail) (CoreToFullSsa.programLink core real.funTable) = some rowBody) →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        (∃ tvalues, tops.mapM (FullSsa.Operand.read ready.frame.regs) = some tvalues ∧ Good tvalues) ∧
        ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ExecOutcome runtime source program core s t := by
  have safe := not_malformed_of_step_at fetched srcsRead moves
  rcases failOf with ⟨rfl, rfl⟩ | ⟨nonzero, pc, rfl, failPc⟩
  · exact handler_prim_site_rel setting codeFits site uncaught stopAt within dispatch skipZero mono growsRead
      labelsR argD names body dstRange aliasFree lowerOf fetched srcsRead agrees failKeeps
      (fun readRow h1 h2 h3 h4 h5 => by
        obtain ⟨ready, events, a, b, c, _⟩ := reads readRow h1 h2 h3 h4 h5
        exact ⟨ready, events, a, b, c⟩)
      nextPc process safe
  · exact label_prim_site_rel argsRead setting codeFits site stopAt within found siteOther siteBif dispatch skipZero
      nonzero (listed nonzero) (notTry nonzero) mono growsRead labelsR tables argD names body dstRange aliasFree
      lowerLabel failPc fetched srcsRead agrees reads nextPc process safe

/-- `fail_prim_site` for a primitive that may change the process when it returns. -/
theorem fail_prim_site_process (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (siteOther : LiftEffectFields.handlerOpcode ins.opcode = false)
    (siteBif : LiftBifFields.bifOpcode ins.opcode = false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {label : U32}
    (listed : label ≠ 0#u32 → ∀ (st : FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) → label ∈ e0.edges.val)
    (notTry : label ≠ 0#u32 → LabelNotTry site label) -- `LABEL-NOT-TRY`: `site_label_not_try`
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    (tables : LiftEmissionEffects.effectTable readState = LiftEmissionEffects.effectTable site.state)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {operands : Slice beam.BeamArg} {destIndex : Usize} {dstArg : beam.BeamArg}
    {dst : LiftFrame.Register} (argD : Slice.index_usize operands destIndex = ok dstArg) (names : LiftDstNames.Names dstArg dst)
    (body : LiftLiteral.continueLift (FnLift.fail_edge readState site.lifted.input (.Label label) site.bytecode)
      (fun edge ready => LiftLiteral.primitiveWrite ready site.lifted.input operands destIndex op args edge
        site.bytecode) = ok (.Ok (), after))
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop : Prim}
    (lowerOf : ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args fail) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference sop)
        (args.val.map (CoreToFullSsa.operand site.entry.params.val))
        (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget site.fn site.base edge = some handler →
        rowBody = .caughtPrimitive (.reference sop)
          (args.val.map (CoreToFullSsa.operand site.entry.params.val))
          (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) handler))
    (lowerLabel : ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      site.fn.blocks.val[new.val]? = some row → row.params.val = [] →
      LiftSsaExt.exceptionTarget site.fn site.base new = none →
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args (some new)) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      rowBody = .reference (.prim ⟨sop, args.val.map (CoreToFullSsa.operand site.entry.params.val),
          dsts.val.map (CoreToFullSsa.slot site.entry.params.val),
          some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩))
    {srcs : List FullBeam.Src} {values : List FullVal} {fail : Option Nat}
    (failOf : (label = 0#u32 ∧ fail = none) ∨
      (label ≠ 0#u32 ∧ ∃ pc, fail = some pc ∧ site.context.pc label.val = some pc))
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] fail)))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (agrees : ∀ q : Process World, { s.process with reds := 0 } = { q with reds := 0 } →
      OutcomeAgree 1 (sop.eval runtime s.currentModule s.process values) (sop.eval runtime s.currentModule q values))
    (failKeeps : ∀ (q : Process World) exc proc trace,
      sop.eval runtime s.currentModule q values = .failed exc proc trace → proc = q)
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        (args.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some values ∧
        ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ExecOutcome runtime source program core s t :=
  fail_prim_site_rel argsRead setting codeFits site uncaught stopAt within found siteOther siteBif dispatch
    skipZero listed notTry mono growsRead labelsR tables argD names body dstRange aliasFree lowerOf lowerLabel failOf
    fetched srcsRead
    (Good := (· = values)) (fun _ same => by cases same; exact agrees)
    (fun _ same q exc proc trace run => by cases same; exact failKeeps q exc proc trace (run.elim id id))
    (fun readRow h1 h2 h3 h4 _ => by
      obtain ⟨ready, events, a, b, c, d⟩ := reads readRow h1 h2 h3 h4
      exact ⟨ready, events, a, b, ⟨_, c, rfl⟩, d⟩)
    nextPc process moves

/-! ### `put_record` (189) -/

/-- `putRecord` neither reads nor changes the process. -/
theorem put_record_reprocess (runtime : Runtime World) (layout : RecordLayout) (create : Bool)
    (keys : List Nat) (args : List FullVal) (caller : Nat) (p q : Process World) :
    (Prim.putRecord layout create keys).eval runtime caller q args =
      reprocess q ((Prim.putRecord layout create keys).eval runtime caller p args) := by
  cases create
  · rcases args with _ | ⟨x, rest⟩
    · simp [Prim.eval, reprocess]
    · cases x <;> simp only [Prim.eval] <;> (try split_ifs) <;> (try split) <;> simp [reprocess]
  · simp only [Prim.eval]
    split_ifs
    · simp [reprocess]
    · split <;> simp [reprocess]
    · simp [reprocess]

/-- `putRecord` answers one value and no events, or raises with no events. -/
theorem put_record_shape (runtime : Runtime World) (layout : RecordLayout) (create : Bool)
    (keys : List Nat) (args : List FullVal) (caller : Nat) (p : Process World) :
    (∀ results proc trace, (Prim.putRecord layout create keys).eval runtime caller p args =
        .values results proc trace → ∃ v, results = [v] ∧ trace = []) ∧
    (∀ exc proc trace, (Prim.putRecord layout create keys).eval runtime caller p args =
        .failed exc proc trace → trace = []) := by
  constructor
  · intro results proc trace h
    cases create
    · rcases args with _ | ⟨x, rest⟩
      · simp [Prim.eval] at h
      · cases x <;> simp only [Prim.eval] at h <;> (try split_ifs at h) <;> (try split at h) <;>
          (try cases h) <;> exact ⟨_, rfl, rfl⟩
    · simp only [Prim.eval] at h
      split_ifs at h <;> (try split at h) <;> (try cases h) <;> exact ⟨_, rfl, rfl⟩
  · intro exc proc trace h
    cases create
    · rcases args with _ | ⟨x, rest⟩
      · simp [Prim.eval] at h
      · cases x <;> simp only [Prim.eval] at h <;> (try split_ifs at h) <;> (try split at h) <;>
          (try cases h) <;> rfl
    · simp only [Prim.eval] at h
      split_ifs at h <;> (try split at h) <;> (try cases h) <;> rfl

/-- `updateNativeRecord` neither reads nor changes the process. -/
theorem update_native_reprocess (runtime : Runtime World) (keys : List Nat)
    (args : List FullVal) (caller : Nat) (p q : Process World) :
    (Prim.updateNativeRecord keys).eval runtime caller q args =
      reprocess q ((Prim.updateNativeRecord keys).eval runtime caller p args) := by
  rcases args with _ | ⟨x, rest⟩
  · simp [Prim.eval, evalIndependent, reprocess]
  · cases x <;> simp only [Prim.eval, evalIndependent] <;> (try split_ifs) <;> (try split) <;> simp [reprocess]

/-- `updateNativeRecord` answers one value and no events, or raises with no events. -/
theorem update_native_shape (runtime : Runtime World) (keys : List Nat)
    (args : List FullVal) (caller : Nat) (p : Process World) :
    (∀ results proc trace, (Prim.updateNativeRecord keys).eval runtime caller p args =
        .values results proc trace → ∃ v, results = [v] ∧ trace = []) ∧
    (∀ exc proc trace, (Prim.updateNativeRecord keys).eval runtime caller p args =
        .failed exc proc trace → trace = []) := by
  constructor
  · intro results proc trace h
    rcases args with _ | ⟨x, rest⟩
    · simp [Prim.eval, evalIndependent] at h
    · cases x <;> simp only [Prim.eval, evalIndependent] at h <;> (try split_ifs at h) <;> (try split at h) <;>
        (try cases h) <;> exact ⟨_, rfl, rfl⟩
  · intro exc proc trace h
    rcases args with _ | ⟨x, rest⟩
    · simp [Prim.eval, evalIndependent] at h
    · cases x <;> simp only [Prim.eval, evalIndependent] at h <;> (try split_ifs at h) <;> (try split at h) <;>
        (try cases h) <;> rfl

/-- `putRecordExt`'s primitives produce no Boolean, so their results have one representation. -/
theorem put_record_rep {names : CoreToFullSsa.ExtCtx} {ref : ssa.RecordRef} {create : Bool}
    {keys : List Nat} {sop : Prim} (ext : CoreToFullSsa.putRecordExt names ref create keys = some sop)
    (f : ssa.SsaFunction) (dsts : List ssa.ValId) : CoreToFullSsa.resultRep f dsts sop = sop := by
  cases sop
  case isFloat =>
    exfalso
    cases create <;> cases ref <;> simp [CoreToFullSsa.putRecordExt, Option.bind_eq_some_iff] at ext
  case bsEnsureAtLeast =>
    exfalso
    cases create <;> cases ref <;> simp [CoreToFullSsa.putRecordExt, Option.bind_eq_some_iff] at ext
  all_goals rfl

/-- The `PutRecord` row lowers to the primitive `putRecordExt` names (only in an extended program):
with no edge the ordinary primitive row, with an edge to a handler landing the caught row. -/
theorem lower_put_record_of {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {argsV : alloc.vec.Vec ssa.ValId} {ref : ssa.RecordRef}
    {create : Bool} {keys : alloc.vec.Vec U32} {sop : Prim}
    (ext : CoreToFullSsa.putRecordExt (.ofProgram core) ref create (keys.val.map (·.val)) = some sop) :
    ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.PutRecord ref create keys) argsV fail)
        (CoreToFullSsa.programLink core funIndex) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference sop)
        (argsV.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget f base edge = some handler →
        rowBody = .caughtPrimitive (.reference sop)
          (argsV.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  intro dsts fail rowBody lowered
  cases program with
  | reference old =>
    exfalso
    cases fail <;> simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    refine ⟨fun hf => ?_, fun edge handler hf caught => ?_⟩
    · subst hf
      simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
        CoreToFullSsa.Internal.continuation, primitiveBlock, ext, put_record_rep ext,
        -CoreToFullSsa.resultRep] at lowered
      subst lowered
      exact .reference _ _ _ _
    · subst hf
      cases hc : CoreToFullSsa.Internal.continuation f base (some edge) with
      | none =>
        simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
          hc, ext] at lowered
      | some a =>
        simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
          hc, ext, put_record_rep ext, -CoreToFullSsa.resultRep] at lowered
        subst lowered
        simp [primitiveBlock, caught]

/-- The `PutRecord` row on a plain label edge lowers to its primitive with that failure block. -/
theorem lower_put_record_label {program : LiftSsaExt.Program} {core : ssa.SsaProgram}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {argsV : alloc.vec.Vec ssa.ValId}
    {ref : ssa.RecordRef} {create : Bool} {keys : alloc.vec.Vec U32} {sop : Prim}
    (ext : CoreToFullSsa.putRecordExt (.ofProgram core) ref create (keys.val.map (·.val)) = some sop) :
    ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      f.blocks.val[new.val]? = some row → row.params.val = [] → LiftSsaExt.exceptionTarget f base new = none →
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.PutRecord ref create keys) argsV (some new))
        (CoreToFullSsa.programLink core funIndex) = some rowBody →
      rowBody = .reference (.prim ⟨sop, argsV.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), some (CoreToFullSsa.blockPc f base new.val)⟩) := by
  intro dsts new row rowBody found empty plain lowered
  have next := LiftSsaExt.continuation_some (base := base) found empty
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.prim, primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain, ext,
      put_record_rep ext, -CoreToFullSsa.resultRep] at lowered
    exact lowered.symm

theorem loop57_edges {self : FnLift} {e e' : BeamcCore.Lift.ssa.lift.Eff} {l : Slice beam.BeamArg}
    {k : Usize} (run : FnLift.effect_of_loop57 self e l k = ok e') : e'.edges = e.edges := by
  unfold FnLift.effect_of_loop57 at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.edges = e.edges) (fun y => y.edges = e.edges)
    ?_ ?_ _ _ rfl run
  · rintro ⟨cur, kc⟩ ⟨next, kn⟩ held step
    simp only [FnLift.effect_of_loop57.body] at step
    obtain ⟨i, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨e1, used, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      exact (LiftB0MapSite.use_arg_edges used).trans held
    · cases Result.ok_injective step
  · rintro ⟨cur, kc⟩ y held step
    simp only [FnLift.effect_of_loop57.body] at step
    obtain ⟨i, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact held

/-- The `effect_of` of a `put_record` lists its nonzero fail label. -/
theorem put_record_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (isPut : ins.opcode = 189#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {label : U32} (failArg : ins.args.val[0]? = some (.Label label)) (nonzero : label ≠ 0#u32) :
    label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [isPut] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, failed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e2, used, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e3, looped, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e4, defined, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  have same : a0 = .Label label := by
    obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
    have hh : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
    change ins.args.val[0]? = some a0 at hh
    rw [hh] at failArg
    exact Option.some.inj failArg
  subst same
  rw [LiftB0MapSite.def_arg_edges defined, loop57_edges looped, LiftB0MapSite.use_arg_edges used]
  exact LiftB0BifTrampoline.fail_arg_label nonzero failed

/-- The field loop's keys are the decoded ones (`keyOf`), with no target run. -/
theorem record_loop_keys {input : LiftInput} {index : Usize} {entries : Slice beam.BeamArg}
    {size : Option U32} {idxs : List Nat}
    (keyOf : ∀ (j : Nat) (key : beam.BeamArg), entries.val[2 * j]? = some key → ∀ st : FnLift,
      ∃ kv : U32, FnLift.record_field_key st input key size index = ok (.Ok kv) ∧ idxs[j]? = some kv.val)
    (evenLen : entries.val.length = 2 * idxs.length) :
    ∀ (m : Nat) (st : FnLift) (acc : alloc.vec.Vec ssa.ValId) (keys : alloc.vec.Vec U32) (k : Usize) (j : Nat)
      {keysOut : alloc.vec.Vec U32} {final : FnLift} {vs : alloc.vec.Vec ssa.ValId},
      entries.val.length - k.val = m → k.val = 2 * j → j ≤ idxs.length →
      keys.val.map (·.val) = idxs.take j →
      FnLift.read_record_fields_loop st input.atoms input.extra input.m input.mc input.lits entries size acc
        index keys k = ok (.Ok keysOut, final, vs) →
      keysOut.val.map (·.val) = idxs := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro st acc keys k j keysOut final vs remaining kEven jLe keysRead run
  unfold FnLift.read_record_fields_loop at run
  rw [loop] at run
  obtain ⟨step, bodyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [FnLift.read_record_fields_loop.body] at bodyRun
  obtain ⟨i1, i1Run, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
  have i1Val : i1.val = k.val + 1 := by
    have := UScalar.add_equiv k 1#usize
    rw [i1Run] at this
    simpa using this.2.1
  split at bodyRun
  · rename_i inside
    have inside' : k.val + 1 < entries.val.length := by
      have : i1.val < (Slice.len entries).val := inside
      simpa [i1Val] using this
    obtain ⟨key, keyAt, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    have keyAt' : entries.val[2 * j]? = some key := by
      obtain ⟨bound, equal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ keyAt
      rw [← kEven, List.getElem?_eq_getElem bound, ← equal]
    obtain ⟨kv, keyRun, idxAt⟩ := keyOf j key keyAt' st
    obtain ⟨r, rRun, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    have rEq : r = .Ok kv := by
      have : FnLift.record_field_key st input key size index = ok r := rRun
      rw [keyRun] at this
      exact (Result.ok_injective this).symm
    subst rEq
    obtain ⟨cf0, cf0Run, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at cf0Run
    obtain rfl := (Result.ok_injective cf0Run).symm
    dsimp only at bodyRun
    obtain ⟨keys1, keysPushed, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨arg, argAt, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨⟨r1, st1⟩, read, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨cf, branched, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    cases cf with
    | Break residual =>
      obtain ⟨r2, r2Run, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      rw [← Result.ok_injective bodyRun] at run
      simp only at run
      obtain ⟨failed, _⟩ := Prod.mk.inj (Result.ok_injective run)
      subst failed
      cases residual with
      | Ok never => cases never
      | Err e =>
        simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at r2Run
        obtain ⟨_, _, r2Run⟩ := (bind_eq_ok _ _ _).mp r2Run
        cases Result.ok_injective r2Run
    | Continue val =>
      obtain ⟨acc1, pushed, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      obtain ⟨k1, bumped, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
      rw [← Result.ok_injective bodyRun] at run
      have rest : FnLift.read_record_fields_loop st1 input.atoms input.extra input.m input.mc input.lits
          entries size acc1 index keys1 k1 = ok (.Ok keysOut, final, vs) := by
        unfold FnLift.read_record_fields_loop
        exact run
      have k1Val : k1.val = k.val + 2 := by
        have := UScalar.add_equiv k 2#usize
        rw [bumped] at this
        simpa using this.2.1
      have keys1Val : keys1.val = keys.val ++ [kv] := BeamcProofs.Ssa.push_ok _ _ _ keysPushed
      have jLt : j < idxs.length := by omega
      exact ih (m - 2) (by omega) st1 acc1 keys1 k1 (j + 1) (by omega) (by omega) (by omega)
        (by rw [keys1Val, List.map_append, keysRead, List.take_add_one, idxAt]; simp) rest
  · rename_i over
    have over' : entries.val.length ≤ k.val + 1 := by
      have : ¬ i1.val < (Slice.len entries).val := over
      simp [i1Val] at this; omega
    have jEq : j = idxs.length := by omega
    subst jEq
    have same := Result.ok_injective bodyRun
    rw [← same] at run
    simp only at run
    obtain ⟨vsEq, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain rfl := Aeneas.Std.core.result.Result.Ok.inj vsEq
    rw [keysRead, List.take_of_length_le (by omega)]

/-- The lifter's local `put_record` creation (`Src` is `[]`), its parts: the reference, the field
loop from no values, then `fail_edge` and the primitive write. -/
theorem put_record_create_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg}
    {index : Usize} (run : putRecord input operands index st = ok (.Ok (), after))
    (created : Slice.index_usize operands 2#usize = ok .Nil) :
    ∃ (recordArg : beam.BeamArg) (ref : ssa.RecordRef) (entriesArg : beam.BeamArg) (entries : Slice beam.BeamArg)
      (keys : alloc.vec.Vec U32) (values : alloc.vec.Vec ssa.ValId) (ready : FnLift) (failure : beam.BeamArg),
      Slice.index_usize operands 1#usize = ok recordArg ∧
      FnLift.record_ref st input recordArg index = ok (.Ok ref) ∧
      Slice.index_usize operands 5#usize = ok entriesArg ∧
      BeamcCore.Lift.ssa.lift.list_of entriesArg = ok entries ∧
      FnLift.read_record_fields st input entries none (alloc.vec.Vec.new ssa.ValId) index =
        ok (.Ok keys, ready, values) ∧
      Slice.index_usize operands 0#usize = ok failure ∧
      LiftLiteral.continueLift (FnLift.fail_edge ready input failure index)
        (fun edge ready' => LiftLiteral.primitiveWrite ready' input operands 3#usize (.PutRecord ref true keys)
          values edge index) = ok (.Ok (), after) := by
  unfold putRecord at run
  obtain ⟨recordArg, rAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ref, ready0, refRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.checkedStep at refRun
  obtain ⟨status, refRead, refRun⟩ := (bind_eq_ok _ _ _).mp refRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective refRun)
  rw [created, bind_ok, if_pos (show isRecordCreation beam.BeamArg.Nil = true from rfl)] at run
  obtain ⟨allowed, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases allowed with
  | false =>
    rw [if_neg (by simp)] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  | true =>
    rw [if_pos rfl] at run
    obtain ⟨entriesArg, eAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨entries, eList, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold putRecordFields at run
    obtain ⟨ready, keys, values, fieldsRun, run⟩ := bind_fields_success run
    obtain ⟨failure, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
    exact ⟨recordArg, ref, entriesArg, entries, keys, values, ready, failure, rAt, refRead, eAt, eList,
      fieldsRun, failAt, run⟩

/-- The lifter's `put_record` update (`Src` a register), its parts: the reference, the record read,
the field loop after it, then `fail_edge` and the primitive write. -/
theorem put_record_update_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg}
    {index : Usize} (run : putRecord input operands index st = ok (.Ok (), after)) {container : beam.BeamArg}
    (updated : Slice.index_usize operands 2#usize = ok container) (notNil : container ≠ .Nil) :
    ∃ (recordArg : beam.BeamArg) (ref : ssa.RecordRef) (entriesArg : beam.BeamArg) (entries : Slice beam.BeamArg)
      (v : ssa.ValId) (st1 : FnLift) (args : alloc.vec.Vec ssa.ValId)
      (keys : alloc.vec.Vec U32) (values : alloc.vec.Vec ssa.ValId) (ready : FnLift) (failure : beam.BeamArg),
      Slice.index_usize operands 1#usize = ok recordArg ∧
      FnLift.record_ref st input recordArg index = ok (.Ok ref) ∧
      Slice.index_usize operands 5#usize = ok entriesArg ∧
      BeamcCore.Lift.ssa.lift.list_of entriesArg = ok entries ∧
      FnLift.read st input container index = ok (.Ok v, st1) ∧
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) v = ok args ∧
      FnLift.read_record_fields st1 input entries none args index = ok (.Ok keys, ready, values) ∧
      Slice.index_usize operands 0#usize = ok failure ∧
      LiftLiteral.continueLift (FnLift.fail_edge ready input failure index)
        (fun edge ready' => LiftLiteral.primitiveWrite ready' input operands 3#usize (.PutRecord ref false keys)
          values edge index) = ok (.Ok (), after) := by
  unfold putRecord at run
  obtain ⟨recordArg, rAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ref, ready0, refRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.checkedStep at refRun
  obtain ⟨status, refRead, refRun⟩ := (bind_eq_ok _ _ _).mp refRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective refRun)
  rw [updated, bind_ok, if_neg (by cases container <;> simp_all [isRecordCreation])] at run
  obtain ⟨entriesArg, eAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨entries, eList, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, st1, readRun, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨args, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold putRecordFields at run
  obtain ⟨ready, keys, values, fieldsRun, run⟩ := bind_fields_success run
  obtain ⟨failure, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨recordArg, ref, entriesArg, entries, v, st1, args, keys, values, ready, failure, rAt, refRead, eAt,
    eList, readRun, pushed, fieldsRun, failAt, run⟩

/-- `put_record`'s dispatch is `putRecord`. -/
theorem put_record_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 189#u16)
    (dispatch : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    putRecord input ins.args.deref index state = ok (.Ok (), after) ∧ skip = 0#usize := by
  obtain ⟨mapped, skipZero⟩ := LiftLiteral.data_dispatch_parts (kind := .putRecord) found opcode dispatch
  change FnLift.lift_map_or_record _ _ _ 189#u16 _ = _ at mapped
  rw [dispatch_put_record] at mapped
  obtain ⟨⟨⟩, after', lifted, fin⟩ := LiftLiteral.lift_continue_success mapped
  obtain ⟨_, hfa⟩ := Prod.mk.inj (Result.ok_injective fin)
  subst after'
  rw [lift_put_record_eq] at lifted
  exact ⟨lifted, skipZero⟩

/-- **`put_record` (189), an update, at a frame placement.** The source reads the record and the
new values and runs `updateNativeRecord`; the target reads them and runs the linked `PutRecord`
row (`create` false) on `fail_edge`. `keyOf`: the decoded keys are the lifter's (`global_atom`). -/
theorem put_record_update_site (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 189#u16)
    {label : U32} (notTry : label ≠ 0#u32 → LabelNotTry site label)
      -- `LABEL-NOT-TRY`: `site_label_not_try`
    {containerArg : beam.BeamArg} {dst : LiftFrame.Register} {updates : alloc.vec.Vec beam.BeamArg}
    (argF : Slice.index_usize ins.args.deref 0#usize = ok (.Label label))
    (argC : Slice.index_usize ins.args.deref 2#usize = ok containerArg) (notNil : containerArg ≠ .Nil)
    {dstArg : beam.BeamArg} (argD : Slice.index_usize ins.args.deref 3#usize = ok dstArg) (names : LiftDstNames.Names dstArg dst)
    (argL : Slice.index_usize ins.args.deref 5#usize = ok (.List updates))
    {xs : List FullVal} {idxs : List Nat}
    (sources : ∀ (j : Nat) (arg : beam.BeamArg), updates.val[2 * j + 1]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ xs[j]? = some x)
    (keyOf : ∀ (j : Nat) (key : beam.BeamArg), updates.val[2 * j]? = some key → ∀ st : FnLift,
      ∃ kv : U32, FnLift.record_field_key st site.lifted.input key none site.bytecode = ok (.Ok kv) ∧
        idxs[j]? = some kv.val)
    (evenLen : updates.val.length = 2 * xs.length) (idxsLen : idxs.length = xs.length)
    (inRange : ∀ a ∈ updates.val, LiftReadPrefix.ArgInRange site.state a)
    (containerRange : LiftReadPrefix.ArgInRange site.state containerArg)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {rsrc : FullBeam.Src} {x0 : FullVal} (recordSrc : site.context.src containerArg = some rsrc)
    (recordValue : rsrc.read s.frame.regs = some x0)
    {srcs : List FullBeam.Src} (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some xs)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {fail : Option Nat}
    (failOf : (label = 0#u32 ∧ fail = none) ∨
      (label ≠ 0#u32 ∧ ∃ pc, fail = some pc ∧ site.context.pc label.val = some pc))
    (fetched : source.fetch s.frame.point = some (.reference (.exec (.updateNativeRecord idxs)
      (rsrc :: srcs) [dst.beamSlot] fail)))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ExecOutcome runtime source program core s t := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨lifted, skipZero⟩ := put_record_dispatch found opcode dispatch
  obtain ⟨recordArg, ref, entriesArg, entries, v, st1, args0, keys, values, readState, failure, rAt, refRun,
    eAt, eList, readRun, pushed, fieldsRun, failAt, body⟩ := put_record_update_parts lifted argC notNil
  obtain rfl := Result.ok_injective (argF.symm.trans failAt)
  obtain rfl := Result.ok_injective (argL.symm.trans eAt)
  simp only [BeamcCore.Lift.ssa.lift.list_of] at eList
  obtain rfl := (Result.ok_injective eList).symm
  have args0Val : args0.val = [v] := by
    rw [BeamcProofs.Ssa.push_ok _ _ _ pushed]; simp [alloc.vec.Vec.new]
  have loopRun : FnLift.read_record_fields_loop st1 site.lifted.input.atoms site.lifted.input.extra
      site.lifted.input.m site.lifted.input.mc site.lifted.input.lits updates.deref none args0 site.bytecode
      (alloc.vec.Vec.new U32) 0#usize = ok (.Ok keys, readState, values) := fieldsRun
  have monoR := LiftReadPrefix.read_mono readRun site.active
  have monoF := record_loop_mono st1 _ _ _ _ _ _ _ _ _ _ _ (monoR.fields.2.2.1.trans site.active) loopRun
  have growsRead : LiftEmissionGrowth.Grows site.state readState := LiftEmissionGrowth.grows_of_keeps fun _ held =>
    (LiftEmissionGrowth.Worker.read_record_fields _ _ _ _ _ _
      (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1 _ fieldsRun).1
  have labelsR : readState.label_block = site.state.label_block :=
    (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read_record_fields _ _ _ _ _ _ _ fieldsRun)).trans
      (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun))
  have tables : LiftEmissionEffects.effectTable readState = LiftEmissionEffects.effectTable site.state :=
    (LiftEmissionEffects.Worker.read_record_fields _ _ _ _ _ _ _ fieldsRun).trans
      (LiftEmissionEffects.Worker.read _ _ _ _ _ readRun)
  have keysF : keys.val.map (·.val) = idxs :=
    record_loop_keys (by simpa [BeamcProofs.Ssa.deref_val] using keyOf)
      (by simp [BeamcProofs.Ssa.deref_val, evenLen, idxsLen]) _ st1 args0 _ 0#usize 0 rfl rfl (Nat.zero_le _)
      (by simp [alloc.vec.Vec.new]) loopRun
  have failArg0 : ins.args.val[0]? = some (.Label label) := by
    obtain ⟨inside, h⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ argF
    simp only [BeamcProofs.Ssa.deref_val] at inside h
    change ins.args.val[(0#usize).val]? = _
    rw [List.getElem?_eq_getElem inside, h]
  have srcsRead' : (rsrc :: srcs).mapM (FullBeam.Src.read s.frame.regs) = some (x0 :: xs) := by
    rw [List.mapM_cons, recordValue, srcsRead]; rfl
  have ext : CoreToFullSsa.putRecordExt (.ofProgram core) ref false (keys.val.map (·.val)) =
      some (.updateNativeRecord idxs) := by
    rw [keysF]; rfl
  exact fail_prim_site argsRead setting codeFits site uncaught stopAt within found (by rw [opcode]; decide)
    (by rw [opcode]; decide) dispatch skipZero
    (fun nz st e0 run => put_record_edges found opcode run failArg0 nz) notTry
    (monoR.trans monoF) growsRead labelsR tables argD names body dstRange aliasFree
    (lower_put_record_of ext) (lower_put_record_label ext) failOf fetched srcsRead'
    (fun p q => update_native_reprocess runtime _ _ _ p q) (update_native_shape runtime _ _ _ _)
    (fun readRow rowAt later typesP litsP => by
      obtain ⟨row1, row1At, _⟩ := monoR.row _ site.prefixAt
      obtain ⟨rowF', rowFAt', row1Grows⟩ := monoF.row row1 row1At
      obtain rfl := Option.some.inj (rowFAt'.symm.trans rowAt)
      have typesKept1 : ∀ (id : ssa.ValId) (ty : ssa.ValType), st1.val_types.val[id.val]? = some ty →
          site.fn.val_types.val[id.val]? = some ty := by
        intro id ty found'
        obtain ⟨more, whole⟩ := monoF.types.trans typesP
        rw [← whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found').1]; exact found'
      let events1 : Trace := []
      obtain ⟨u1, run1, done1, read1, grows1⟩ := LiftReadPrefix.read_step (runtime := runtime) site
        projected unique fits (LiftReadPrefix.ReadDone.start site) readRun recordSrc recordValue containerRange
        linked (monoF.lits.trans litsP) row1At (row1Grows.trans later) typesKept1 site.lifted.fits.2
        (site.lifted.values_fit ((monoR.types.trans monoF.types).trans typesP) |> fun h => by
          have := monoR.types.length_le; omega)
      obtain ⟨ready, events, runRest, done, readF, _, keptF⟩ := record_loop_prefix (runtime := runtime) site
        projected unique fits updates.deref none (xs := xs) (idxs := idxs) [x0]
        (by simpa [BeamcProofs.Ssa.deref_val] using sources) (by simpa [BeamcProofs.Ssa.deref_val] using keyOf)
        (by simpa [BeamcProofs.Ssa.deref_val] using evenLen) idxsLen
        (by simpa [BeamcProofs.Ssa.deref_val] using inRange) linked rowAt later typesP litsP
        _ st1 row1 u1 _ _ 0#usize 0 rfl rfl (by omega) done1
        (by rw [args0Val]; simp [read1])
        (by rw [args0Val]; intro id member; simp at member; subst member; exact grows1.named)
        (by simp [alloc.vec.Vec.new]) loopRun
      refine ⟨ready, events1 ++ events, run1.append runRest, done, by simpa using readF, fun a small => ?_⟩
      exact (keptF a (Nat.lt_of_lt_of_le small grows1.types.length_le)).trans (grows1.kept a small))
    nextPc process moves

/-- **`put_record` (189), a creation, at a frame placement.** The source reads the new values and runs
`sop`; the target reads them and runs the linked `PutRecord` row (`create` true) on `fail_edge`.
`primOf`: `sop` is what the linked row runs for the lifter's reference (`putRecordExt`). `sop` neither
reads nor changes the process. -/
theorem put_record_create_prim_site (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 189#u16)
    {label : U32} (notTry : label ≠ 0#u32 → LabelNotTry site label)
      -- `LABEL-NOT-TRY`: `site_label_not_try`
    {recordArg : beam.BeamArg} {dst : LiftFrame.Register} {updates : alloc.vec.Vec beam.BeamArg}
    (argF : Slice.index_usize ins.args.deref 0#usize = ok (.Label label))
    (argR : Slice.index_usize ins.args.deref 1#usize = ok recordArg)
    (argC : Slice.index_usize ins.args.deref 2#usize = ok .Nil)
    {dstArg : beam.BeamArg} (argD : Slice.index_usize ins.args.deref 3#usize = ok dstArg) (names : LiftDstNames.Names dstArg dst)
    (argL : Slice.index_usize ins.args.deref 5#usize = ok (.List updates))
    {xs : List FullVal} {idxs : List Nat}
    (sources : ∀ (j : Nat) (arg : beam.BeamArg), updates.val[2 * j + 1]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ xs[j]? = some x)
    (keyOf : ∀ (j : Nat) (key : beam.BeamArg), updates.val[2 * j]? = some key → ∀ st : FnLift,
      ∃ kv : U32, FnLift.record_field_key st site.lifted.input key none site.bytecode = ok (.Ok kv) ∧
        idxs[j]? = some kv.val)
    (evenLen : updates.val.length = 2 * xs.length) (idxsLen : idxs.length = xs.length)
    (inRange : ∀ a ∈ updates.val, LiftReadPrefix.ArgInRange site.state a)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {srcs : List FullBeam.Src} (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some xs)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop : Prim}
    (primOf : ∀ r : ssa.RecordRef, FnLift.record_ref site.state site.lifted.input recordArg site.bytecode =
      ok (.Ok r) → CoreToFullSsa.putRecordExt (.ofProgram core) r true idxs = some sop)
    {fail : Option Nat}
    (failOf : (label = 0#u32 ∧ fail = none) ∨
      (label ≠ 0#u32 ∧ ∃ pc, fail = some pc ∧ site.context.pc label.val = some pc))
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] fail)))
    (reproc : ∀ p q : Process World, sop.eval runtime s.currentModule q xs =
      reprocess q (sop.eval runtime s.currentModule p xs))
    (outcomes : (∀ results proc trace, sop.eval runtime s.currentModule s.process xs =
        .values results proc trace → ∃ v, results = [v] ∧ trace = []) ∧
      (∀ exc proc trace, sop.eval runtime s.currentModule s.process xs = .failed exc proc trace → trace = []))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ExecOutcome runtime source program core s t := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨lifted, skipZero⟩ := put_record_dispatch found opcode dispatch
  obtain ⟨recordArg', ref, entriesArg, entries, keys, values, readState, failure, rAt, refRun, eAt, eList,
    fieldsRun, failAt, body⟩ := put_record_create_parts lifted argC
  obtain rfl := Result.ok_injective (argR.symm.trans rAt)
  obtain rfl := Result.ok_injective (argF.symm.trans failAt)
  obtain rfl := Result.ok_injective (argL.symm.trans eAt)
  simp only [BeamcCore.Lift.ssa.lift.list_of] at eList
  obtain rfl := (Result.ok_injective eList).symm
  have loopRun : FnLift.read_record_fields_loop site.state site.lifted.input.atoms site.lifted.input.extra
      site.lifted.input.m site.lifted.input.mc site.lifted.input.lits updates.deref none
      (alloc.vec.Vec.new ssa.ValId) site.bytecode (alloc.vec.Vec.new U32) 0#usize =
      ok (.Ok keys, readState, values) := fieldsRun
  have monoF := record_loop_mono site.state _ _ _ _ _ _ _ _ _ _ _ site.active loopRun
  have growsRead : LiftEmissionGrowth.Grows site.state readState := LiftEmissionGrowth.grows_of_keeps fun _ held =>
    (LiftEmissionGrowth.Worker.read_record_fields _ _ _ _ _ _ held _ fieldsRun).1
  have labelsR : readState.label_block = site.state.label_block :=
    congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read_record_fields _ _ _ _ _ _ _ fieldsRun)
  have tables : LiftEmissionEffects.effectTable readState = LiftEmissionEffects.effectTable site.state :=
    LiftEmissionEffects.Worker.read_record_fields _ _ _ _ _ _ _ fieldsRun
  have keysF : keys.val.map (·.val) = idxs :=
    record_loop_keys (by simpa [BeamcProofs.Ssa.deref_val] using keyOf)
      (by simp [BeamcProofs.Ssa.deref_val, evenLen, idxsLen]) _ site.state _ _ 0#usize 0 rfl rfl (Nat.zero_le _)
      (by simp [alloc.vec.Vec.new]) loopRun
  have failArg0 : ins.args.val[0]? = some (.Label label) := by
    obtain ⟨inside, h⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ argF
    simp only [BeamcProofs.Ssa.deref_val] at inside h
    change ins.args.val[(0#usize).val]? = _
    rw [List.getElem?_eq_getElem inside, h]
  have ext : CoreToFullSsa.putRecordExt (.ofProgram core) ref true (keys.val.map (·.val)) =
      some sop := by
    rw [keysF]; exact primOf ref refRun
  exact fail_prim_site argsRead setting codeFits site uncaught stopAt within found (by rw [opcode]; decide)
    (by rw [opcode]; decide) dispatch skipZero
    (fun nz st e0 run => put_record_edges found opcode run failArg0 nz) notTry
    monoF growsRead labelsR tables argD names body dstRange aliasFree
    (lower_put_record_of ext) (lower_put_record_label ext) failOf fetched srcsRead
    reproc outcomes
    (fun readRow rowAt later typesP litsP => by
      obtain ⟨ready, events, runRest, done, readF, _, keptF⟩ := record_loop_prefix (runtime := runtime) site
        projected unique fits updates.deref none (xs := xs) (idxs := idxs) []
        (by simpa [BeamcProofs.Ssa.deref_val] using sources) (by simpa [BeamcProofs.Ssa.deref_val] using keyOf)
        (by simpa [BeamcProofs.Ssa.deref_val] using evenLen) idxsLen
        (by simpa [BeamcProofs.Ssa.deref_val] using inRange) linked rowAt later typesP litsP
        _ site.state site.prefixRow t _ _ 0#usize 0 rfl rfl (by omega) (LiftReadPrefix.ReadDone.start site)
        (by simp [alloc.vec.Vec.new])
        (by intro id member; simp [alloc.vec.Vec.new] at member)
        (by simp [alloc.vec.Vec.new]) loopRun
      exact ⟨ready, events, runRest, done, by simpa using readF, keptF⟩)
    nextPc process moves

/-- **`put_record` (189), a local creation, at a frame placement.** The source reads the new values
and runs `putRecord layout true`; the target reads them and runs the linked `PutRecord` row
(`create` true) on `fail_edge`. `layoutOf`: the lifter's reference names `layout` (`putRecordExt`,
the module's own `Recs` declaration). -/
theorem put_record_create_site (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 189#u16)
    {label : U32} (notTry : label ≠ 0#u32 → LabelNotTry site label)
      -- `LABEL-NOT-TRY`: `site_label_not_try`
    {recordArg : beam.BeamArg} {dst : LiftFrame.Register} {updates : alloc.vec.Vec beam.BeamArg}
    (argF : Slice.index_usize ins.args.deref 0#usize = ok (.Label label))
    (argR : Slice.index_usize ins.args.deref 1#usize = ok recordArg)
    (argC : Slice.index_usize ins.args.deref 2#usize = ok .Nil)
    {dstArg : beam.BeamArg} (argD : Slice.index_usize ins.args.deref 3#usize = ok dstArg) (names : LiftDstNames.Names dstArg dst)
    (argL : Slice.index_usize ins.args.deref 5#usize = ok (.List updates))
    {xs : List FullVal} {idxs : List Nat}
    (sources : ∀ (j : Nat) (arg : beam.BeamArg), updates.val[2 * j + 1]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ xs[j]? = some x)
    (keyOf : ∀ (j : Nat) (key : beam.BeamArg), updates.val[2 * j]? = some key → ∀ st : FnLift,
      ∃ kv : U32, FnLift.record_field_key st site.lifted.input key none site.bytecode = ok (.Ok kv) ∧
        idxs[j]? = some kv.val)
    (evenLen : updates.val.length = 2 * xs.length) (idxsLen : idxs.length = xs.length)
    (inRange : ∀ a ∈ updates.val, LiftReadPrefix.ArgInRange site.state a)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {srcs : List FullBeam.Src} (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some xs)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {layout : RecordLayout}
    (layoutOf : ∀ r : ssa.RecordRef, FnLift.record_ref site.state site.lifted.input recordArg site.bytecode =
      ok (.Ok r) → CoreToFullSsa.putRecordExt (.ofProgram core) r true idxs = some (.putRecord layout true idxs))
    {fail : Option Nat}
    (failOf : (label = 0#u32 ∧ fail = none) ∨
      (label ≠ 0#u32 ∧ ∃ pc, fail = some pc ∧ site.context.pc label.val = some pc))
    (fetched : source.fetch s.frame.point = some (.reference (.exec (.putRecord layout true idxs)
      srcs [dst.beamSlot] fail)))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ExecOutcome runtime source program core s t :=
  put_record_create_prim_site argsRead setting codeFits site uncaught stopAt within found opcode notTry argF argR
    argC argD names argL sources keyOf evenLen idxsLen inRange linked srcsRead dstRange aliasFree layoutOf failOf fetched
    (fun p q => put_record_reprocess runtime _ _ _ _ _ p q) (put_record_shape runtime _ _ _ _ _ _) nextPc process
    moves

/-- `createRecord` neither reads nor changes the process. -/
theorem create_record_reprocess (runtime : Runtime World) (layout : Option RecordLayout) (m n : Nat)
    (keys : List Nat) (args : List FullVal) (caller : Nat) (p q : Process World) :
    (Prim.createRecord layout m n keys).eval runtime caller q args =
      reprocess q ((Prim.createRecord layout m n keys).eval runtime caller p args) := by
  simp only [Prim.eval, evalIndependent]
  split_ifs
  · cases layout with
    | none => rfl
    | some layout => dsimp only; split <;> rfl
  · rfl

/-- `createRecord` answers one value and no events, or raises with no events. -/
theorem create_record_shape (runtime : Runtime World) (layout : Option RecordLayout) (m n : Nat)
    (keys : List Nat) (args : List FullVal) (caller : Nat) (p : Process World) :
    (∀ results proc trace, (Prim.createRecord layout m n keys).eval runtime caller p args =
        .values results proc trace → ∃ v, results = [v] ∧ trace = []) ∧
    (∀ exc proc trace, (Prim.createRecord layout m n keys).eval runtime caller p args =
        .failed exc proc trace → trace = []) := by
  simp only [Prim.eval, evalIndependent]
  refine ⟨fun results proc trace h => ?_, fun exc proc trace h => ?_⟩
  all_goals
    split_ifs at h
    · cases layout with
      | none => first | (cases h; done) | (cases h; rfl)
      | some layout =>
        dsimp only at h
        split at h <;> first | (cases h; done) | (cases h; exact ⟨_, rfl, rfl⟩) | (cases h; rfl)

/-! ### `get_record_elements` (188) -/

open BeamcProofs.Top.LiftB0Map (new_val_mono FreshIds ReadDone.new_val) in
/-- **The record key loop** (`read_record_keys`). From position `k = 2 j`, it names each key
(`global_atom`, the decoded keys by `keyOf`) and allocates one fresh, increasing destination id per
key; nothing else changes, so every read point is kept. -/
theorem read_record_keys_shape {input : LiftInput} {index : Usize} {entries : Slice beam.BeamArg}
    {idxs : List Nat}
    (keyOf : ∀ (j : Nat) (key : beam.BeamArg), entries.val[2 * j]? = some key → ∀ st : FnLift,
      ∃ kv : U32, FnLift.global_atom st input key index = ok (.Ok kv) ∧ idxs[j]? = some kv.val)
    (evenLen : entries.val.length = 2 * idxs.length) {final : FnLift} {keysF : alloc.vec.Vec U32}
    {dstsF : alloc.vec.Vec ssa.ValId} (cap : final.val_types.val.length < 2 ^ 32) :
    ∀ (m : Nat) (st : FnLift) (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (k : Usize) (j : Nat),
      entries.val.length - k.val = m → k.val = 2 * j → j ≤ idxs.length →
      keys.val.map (·.val) = idxs.take j →
      FnLift.read_record_keys_loop st input.atoms input.extra input.m input.mc input.lits entries keys
        dsts index k = ok (.Ok (), final, keysF, dstsF) →
      final = { st with val_types := final.val_types } ∧ st.val_types.val <+: final.val_types.val ∧
      keysF.val.map (·.val) = idxs ∧
      ∃ fresh, dstsF.val = dsts.val ++ fresh ∧ FreshIds st.val_types.val.length fresh ∧
        fresh.length = idxs.length - j := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro st keys dsts k j remaining kj jLe keysRead run
  unfold FnLift.read_record_keys_loop at run
  rw [loop] at run
  obtain ⟨step, bodyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [FnLift.read_record_keys_loop.body] at bodyRun
  obtain ⟨i, iRun, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
  have iVal : i.val = k.val + 1 := by
    have := UScalar.add_equiv k 1#usize
    rw [iRun] at this
    simpa using this.2.1
  split at bodyRun
  · rename_i inside
    have inside' : k.val + 1 < entries.val.length := by
      have : i.val < (Slice.len entries).val := inside
      simpa [iVal] using this
    obtain ⟨key, keyAt, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    have keyAt' : entries.val[2 * j]? = some key := by
      obtain ⟨bound, equal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ keyAt
      rw [← kj, List.getElem?_eq_getElem bound, ← equal]
    obtain ⟨kv, keyRun, idxAt⟩ := keyOf j key keyAt' st
    obtain ⟨r, rRun, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    have rEq : r = .Ok kv := by
      have : FnLift.global_atom st input key index = ok r := rRun
      rw [keyRun] at this
      exact (Result.ok_injective this).symm
    subst rEq
    obtain ⟨cf0, cf0Run, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch] at cf0Run
    obtain rfl := (Result.ok_injective cf0Run).symm
    dsimp only at bodyRun
    obtain ⟨keys1, pushedKeys, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨⟨vi, st2⟩, fresh, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨dsts1, pushedDsts, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    obtain ⟨k1, bumped, bodyRun⟩ := (bind_eq_ok _ _ _).mp bodyRun
    rw [← Result.ok_injective bodyRun] at run
    have rest : FnLift.read_record_keys_loop st2 input.atoms input.extra input.m input.mc input.lits entries
        keys1 dsts1 index k1 = ok (.Ok (), final, keysF, dstsF) := by
      unfold FnLift.read_record_keys_loop
      exact run
    have k1Val : k1.val = k.val + 2 := by
      have := UScalar.add_equiv k 2#usize
      rw [bumped] at this
      simpa using this.2.1
    have keys1Val : keys1.val = keys.val ++ [kv] := BeamcProofs.Ssa.push_ok _ _ _ pushedKeys
    have dsts1Val : dsts1.val = dsts.val ++ [vi] := BeamcProofs.Ssa.push_ok _ _ _ pushedDsts
    have jLt : j < idxs.length := by omega
    obtain ⟨finalEq, typesF, keysF', freshRest, dstsF', freshIds, freshLen⟩ :=
      ih (m - 2) (by omega) st2 keys1 dsts1 k1 (j + 1) (by omega) (by omega) (by omega)
        (by rw [keys1Val, List.map_append, keysRead, List.take_add_one, idxAt]; simp) rest
    have allocated := new_val_mono (current := 0#u32) fresh
    have stBelow : st.val_types.val.length < 2 ^ 32 := by
      have h := typesF.length_le
      rw [allocated.2, List.length_append, List.length_singleton] at h
      omega
    obtain ⟨st2Eq, st2Types, viVal⟩ := LiftReadPrefix.new_val_shape fresh stBelow
    refine ⟨?_, allocated.1.types.trans typesF, keysF', vi :: freshRest, ?_, ?_, ?_⟩
    · exact finalEq.trans (by rw [st2Eq])
    · rw [dstsF', dsts1Val]; simp
    · refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun b member => ?_, freshIds.1⟩
        obtain ⟨id, idIn, rfl⟩ := List.mem_map.mp member
        have := freshIds.2 id idIn
        rw [st2Types] at this
        simp at this
        omega
      · intro id member
        rcases List.mem_cons.mp member with rfl | later
        · omega
        · have := freshIds.2 id later; rw [st2Types] at this; simp at this; omega
    · simp only [List.length_cons, freshLen]
      omega
  · rename_i over
    have over' : entries.val.length ≤ k.val + 1 := by
      have : ¬ i.val < (Slice.len entries).val := over
      simp [iVal] at this
      omega
    have jEq : j = idxs.length := by omega
    subst jEq
    have same := Result.ok_injective bodyRun
    rw [← same] at run
    simp only at run
    have done' := Result.ok_injective run
    simp only [Prod.mk.injEq] at done'
    obtain ⟨_, rfl, rfl, rfl⟩ := done'
    refine ⟨rfl, List.prefix_refl _, by rw [keysRead, List.take_of_length_le (le_refl _)], [], by simp,
      ⟨List.Pairwise.nil, fun _ h => by simp at h⟩, by simp⟩

open BeamcProofs.Top.LiftReadPrefix in
/-- A read point is kept by a state that only grows the value types. -/
theorem ReadDone.widen {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {site : FramePlacement core s.frame t.frame} {st after : FnLift} {row : ssa.SsaBlock} {u : State World}
    (done : ReadDone site st row u) (shape : after = { st with val_types := after.val_types })
    (grown : st.val_types.val <+: after.val_types.val) : ReadDone site after row u := by
  refine ⟨by rw [shape]; exact done.rowAt, done.grows, done.point, ?_, ?_, ?_, done.handlersTarget⟩
  · exact done.registers.transport (by rw [shape]) (by rw [shape])
  · intro i v found
    rw [shape] at found
    have := done.below i v found
    have := grown.length_le
    omega
  · rw [shape]; exact done.frame

/-- The lifter's `get_record_elements`, its stages: the record read, the key loop, the label's
trampoline, the primitive row and the destination writes. -/
theorem get_record_stages {state after : FnLift} {input : LiftInput} {args : Slice beam.BeamArg}
    {index : Usize}
    (run : FnLift.lift_get_record_elements state input args index = ok (.Ok (), after)) :
    ∃ (fieldsArg recArg failArg : beam.BeamArg) (fields : Slice beam.BeamArg) (recId : ssa.ValId)
      (recState keysState trampState emitted : FnLift) (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId)
      (label : U32) (failBlock : ssa.BlockId),
      Slice.index_usize args 2#usize = ok fieldsArg ∧
      BeamcCore.Lift.ssa.lift.list_of fieldsArg = ok fields ∧
      Slice.index_usize args 1#usize = ok recArg ∧
      FnLift.read state input recArg index = ok (.Ok recId, recState) ∧
      FnLift.read_record_keys recState input fields (alloc.vec.Vec.new U32) (alloc.vec.Vec.new ssa.ValId) index =
        ok (.Ok (), keysState, keys, dsts) ∧
      Slice.index_usize args 0#usize = ok failArg ∧
      BeamcCore.Lift.ssa.lift.label_of failArg = ok label ∧
      FnLift.trampoline keysState input label index = ok (.Ok failBlock, trampState) ∧
      FnLift.emit trampState (.Prim dsts (.GetRecordElements keys) (LiftGuard.singletonArgument recId)
        (some failBlock)) = ok emitted ∧
      FnLift.write_element_dsts emitted input fields (alloc.vec.Vec.deref dsts) index = ok (.Ok (), after) := by
  unfold FnLift.lift_get_record_elements at run
  obtain ⟨fieldsArg, fieldsAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fields, listed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨recArg, recAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, recState⟩, recRead, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok recId =>
    obtain ⟨cf, branched, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at branched
    obtain rfl := Result.ok_injective branched.symm
    simp only at run
    obtain ⟨⟨r1, keysState, keys, dsts⟩, keysRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok u =>
      cases u
      obtain ⟨cf1, branched1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective branched1.symm
      simp only at run
      obtain ⟨failArg, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨label, labelled, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨r2, trampState⟩, tramp, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r2 with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
      | Ok failBlock =>
        obtain ⟨cf2, branched2, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain rfl := Result.ok_injective branched2.symm
        simp only at run
        obtain ⟨cloned, cloneRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have clonedEq : cloned = dsts := by
          obtain ⟨slice, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
            (Slice.clone_spec (s := dsts.slice) (clone := ssa.ValId.Insts.CoreCloneClone.clone)
              (fun _ _ => rfl))
          unfold alloc.vec.CloneVec.clone at cloneRun
          change Std.bind (Slice.clone ssa.ValId.Insts.CoreCloneClone.clone dsts.slice) _ = _ at cloneRun
          rw [copied, bind_ok] at cloneRun
          rw [← Result.ok_injective cloneRun, ← same]
        subst clonedEq
        simp only [lift, bind_ok] at run
        obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
        exact ⟨fieldsArg, recArg, failArg, fields, recId, recState, keysState, trampState, emitted,
          keys, cloned, label, failBlock, fieldsAt, listed, recAt, recRead, keysRun, failAt,
          labelled, tramp, emitRun, run⟩

/-- `get_record_elements`' dispatch. -/
theorem get_record_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 188#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧
      FnLift.lift_get_record_elements state input (alloc.vec.Vec.deref ins.args) index = ok (.Ok (), after) := by
  obtain ⟨mapped, skipZero⟩ := LiftLiteral.data_dispatch_parts (kind := .getElements true) found opcode run
  change FnLift.lift_map_or_record _ _ _ (if true then 188#u16 else 158#u16) _ = _ at mapped
  rw [dispatch_get_elements] at mapped
  obtain ⟨⟨⟩, after', lifted, fin⟩ := LiftLiteral.lift_continue_success mapped
  obtain ⟨_, hfa⟩ := Prod.mk.inj (Result.ok_injective fin)
  subst after'
  exact ⟨skipZero, lifted⟩

theorem loop56_edges {self : FnLift} {e e' : BeamcCore.Lift.ssa.lift.Eff} {l : Slice beam.BeamArg}
    {k : Usize} (run : FnLift.effect_of_loop56 self e l k = ok e') : e'.edges = e.edges := by
  unfold FnLift.effect_of_loop56 at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.edges = e.edges) (fun y => y.edges = e.edges)
    ?_ ?_ _ _ rfl run
  · rintro ⟨cur, kc⟩ ⟨next, kn⟩ held step
    simp only [FnLift.effect_of_loop56.body] at step
    obtain ⟨i, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨e1, defined, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      exact (LiftB0MapSite.def_arg_edges defined).trans held
    · cases Result.ok_injective step
  · rintro ⟨cur, kc⟩ y held step
    simp only [FnLift.effect_of_loop56.body] at step
    obtain ⟨i, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact held

/-- The `effect_of` of a `get_record_elements` lists its fail label. -/
theorem get_record_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (isRec : ins.opcode = 188#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {a : beam.BeamArg} {label : U32} (failArg : ins.args.val[0]? = some a)
    (labelOf : BeamcCore.Lift.ssa.lift.label_of a = ok label) : label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [isRec] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, used, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e2, looped, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  have same : a = a0 := by
    obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
    have h : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
    change ins.args.val[0]? = some a0 at h
    rw [h] at failArg
    exact (Option.some.inj failArg).symm
  subst same
  obtain rfl := Result.ok_injective (labelOf.symm.trans targetRun)
  rw [loop56_edges looped, LiftB0MapSite.use_arg_edges used]
  change label ∈ v.val
  rw [BeamcProofs.Ssa.push_ok _ _ _ push]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- `getRecordElements` on one value: every key found, or `badarg`, the same everywhere. -/
theorem getRecord_eval (runtime : Runtime World) (keys : List Nat) (x : FullVal) :
    (∃ vals : List FullVal, vals.length = keys.length ∧ ∀ (caller : Nat) (proc : Process World),
      (Prim.getRecordElements keys).eval runtime caller proc [x] = .values vals proc []) ∨
    (∃ exc, ∀ (caller : Nat) (proc : Process World),
      (Prim.getRecordElements keys).eval runtime caller proc [x] = .failed exc proc []) := by
  cases x
  case record modAtom nameAtom visibility fields =>
    cases found : keys.mapM (fun key => fields.findSome? fun (k, v) => if k = key then some v else none) with
    | none => exact .inr ⟨_, fun caller proc => by simp [Prim.eval, found]; try rfl⟩
    | some vals =>
      refine .inl ⟨vals, ?_, fun caller proc => by simp [Prim.eval, found]⟩
      exact (List.mapM_eq_some_iff_forall₂.mp found).length_eq.symm
  all_goals exact .inr ⟨_, fun caller proc => by simp [Prim.eval]; try rfl⟩

/-- The `GetRecordElements` row on a plain label edge lowers to its reference primitive. -/
theorem lower_get_record_elements {target : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {dsts args : alloc.vec.Vec ssa.ValId} {keys : alloc.vec.Vec U32} {new : U32} {block : ssa.SsaBlock}
    (found : f.blocks.val[new.val]? = some block) (empty : block.params.val = [])
    (plain : LiftSsaExt.exceptionTarget f base new = none) :
    target.lowerInstr names f base entry (.Prim dsts (.GetRecordElements keys) args (some new)) link =
      some (.reference (.prim ⟨.getRecordElements (keys.val.map (·.val)), args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), some (CoreToFullSsa.blockPc f base new.val)⟩)) := by
  have next := LiftSsaExt.continuation_some (base := base) found empty
  cases target <;> simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr,
    CoreToFullSsa.prim, primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain]

open BeamcProofs.Top.LiftB0Map (FreshIds bindSlots bindSlots_of_lay write_dsts
  FramePlacement.prim_writes_successor) in
/-- **`get_record_elements` (188) at a frame placement.** A placed `get_record_elements Fail Src Pairs`
whose source is the decoded `exec getRecordElements [src] dsts (some pc)` is a `fallibleValues` step
when every key is found and a `fallibleJump` step to the fail label otherwise. The lifter reads `Src`
only; the keys are atoms (`keyOf`) and the destinations fresh ids. -/
theorem get_record_elements_site (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : State World} (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 188#u16)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    {failArg recArg fieldsArg : beam.BeamArg} (operands : ins.args.val = [failArg, recArg, fieldsArg])
    {fields : Slice beam.BeamArg} (listed : BeamcCore.Lift.ssa.lift.list_of fieldsArg = ok fields)
    {destLabel : U32} (labelled : BeamcCore.Lift.ssa.lift.label_of failArg = ok destLabel)
    {srcRec : FullBeam.Src} {pc : Nat} {idxs : List Nat} (destRegs : List LiftFrame.Register)
    (sourceAt : folded.fetch s.frame.point = some (.reference (.exec (.getRecordElements idxs) [srcRec]
      (destRegs.map (·.beamSlot)) (some pc))))
    (failPc : site.context.pc destLabel.val = some pc)
    (recDecoded : site.context.src recArg = some srcRec)
    {recX : FullVal} (recValue : srcRec.read s.frame.regs = some recX)
    (keyOf : ∀ (j : Nat) (key : beam.BeamArg), fields.val[2 * j]? = some key → ∀ st : FnLift,
      ∃ kv : U32, FnLift.global_atom st site.lifted.input key site.bytecode = ok (.Ok kv) ∧ idxs[j]? = some kv.val)
    (evenLen : fields.val.length = 2 * idxs.length)
    (destsAt : ∀ (j : Nat) (r : LiftFrame.Register), destRegs[j]? = some r →
      ∃ b, fields.val[2 * j + 1]? = some b ∧ LiftDstNames.Names b r)
    (destWidth : destRegs.length = idxs.length)
    (destRanges : ∀ r ∈ destRegs, r.inRange site.state ∧ r.unaliased site.state)
    (recRange : LiftReadPrefix.ArgInRange site.state recArg)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (notTry : LabelNotTry site destLabel) -- `LABEL-NOT-TRY`: `site_label_not_try`
    (process : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    LocalStepSite runtime folded lifted s t site := by
  have fits := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  -- the dispatch
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rfl, getRun⟩ := get_record_dispatch bytecode opcode dispatch
  obtain ⟨fieldsArg', recArg', failArg', fields', recId, recState, keysState, post, emittedSt, keys, dsts,
    label, failBlock, fieldsAt, listed', recAt, recRead, keysRun, failAt, labelled', trampRun, emitRun,
    writeRun⟩ := get_record_stages getRun
  have argAt : ∀ (i : Usize) (a b : beam.BeamArg), ins.args.val[i.val]? = some a →
      Slice.index_usize (alloc.vec.Vec.deref ins.args) i = ok b → b = a := by
    intro i a b found run
    obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ run
    simp only [BeamcProofs.Ssa.deref_val] at inside ⊢
    exact Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans found)
  obtain rfl := argAt _ fieldsArg _ (by rw [operands]; rfl) fieldsAt
  obtain rfl := argAt _ recArg _ (by rw [operands]; rfl) recAt
  obtain rfl := argAt _ failArg _ (by rw [operands]; rfl) failAt
  obtain rfl := Result.ok_injective (listed.symm.trans listed')
  obtain rfl := Result.ok_injective (labelled.symm.trans labelled')
  -- the lifter states along the dispatch
  have readMono := LiftReadPrefix.read_mono recRead site.active
  have recActive : recState.cur = some site.current := readMono.fields.2.2.1.trans site.active
  obtain ⟨recRow, recRowAt, recGrows⟩ := readMono.row _ site.prefixAt
  have afterFrame := LiftB0MapSite.write_element_dsts_frame writeRun
  obtain ⟨emitShape, emitBlocks⟩ := LiftLiteral.emit_fields emitRun
  obtain ⟨next, nextWidth, afterEmission⟩ :=
    site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have retainedRows := site.lifted.emitsIn_retained afterEmission
  have trampGrow := LiftMixed.trampoline_rows_grow trampRun
  have emitLen : emittedSt.blocks.val.length = post.blocks.val.length := by
    revert emitBlocks
    cases post.cur with
    | none => intro h; rw [h]
    | some c => rintro ⟨_, _, _, h, _⟩; rw [h, List.length_set]
  have afterLen : after.blocks.val.length = emittedSt.blocks.val.length := by rw [afterFrame]
  have finalLen := retainedRows.length_le
  -- the key loop: atoms and fresh ids only
  obtain ⟨afterTypes, afterLits⟩ := site.lifted.emitsIn_kept afterEmission
  obtain ⟨dest, id, args, namedPre, numberedPre, present, edgePre, failVal, postShape, trow, postRows, trowParams,
    trowInstrs, trowTerm⟩ := LiftMixed.trampoline_shape trampRun (by omega)
  have keysTypes : after.val_types = keysState.val_types := by rw [afterFrame, emitShape, postShape]
  have keysLits : after.new_lits = keysState.new_lits := by rw [afterFrame, emitShape, postShape]
  have typesPrefixF : keysState.val_types.val <+: site.fn.val_types.val := by
    rw [site.lifted.types, ← keysTypes]; exact afterTypes
  have litsKeptF : keysState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← keysLits]; exact afterLits
  have valuesFitF := site.lifted.values_fit typesPrefixF
  obtain ⟨keysShape, keysGrown, keysF, fresh, dstsVal, freshIds, freshLen⟩ :=
    read_record_keys_shape (input := site.lifted.input) keyOf evenLen valuesFitF _ recState _ _ 0#usize 0 rfl rfl
      (Nat.zero_le _) (by simp [alloc.vec.Vec.new]) keysRun
  have keysRowAt : keysState.blocks.val[site.current.val]? = some recRow := by rw [keysShape]; exact recRowAt
  have keysActive : keysState.cur = some site.current := by rw [keysShape]; exact recActive
  have postActive : post.cur = some site.current := by rw [postShape]; exact keysActive
  rw [postActive] at emitBlocks
  obtain ⟨keysRow', instrs, postRowAt, emittedBlocks, instrsVal⟩ := emitBlocks
  have keysInside := (List.getElem?_eq_some_iff.mp keysRowAt).1
  have postRowAt' : post.blocks.val[site.current.val]? = some recRow := by
    rw [postRows, List.getElem?_append_left keysInside]; exact keysRowAt
  have rowSame : keysRow' = recRow := Option.some.inj (postRowAt.symm.trans postRowAt')
  rw [rowSame] at emittedBlocks instrsVal
  have afterBlocks : after.blocks = emittedSt.blocks := by rw [afterFrame]
  have nextAt : after.blocks.val[site.current.val]? = some { recRow with instrs } := by
    rw [afterBlocks, emittedBlocks, List.getElem?_set_self (by rw [postRows]; simp; omega)]
  have afterCur : after.cur = emittedSt.cur := by rw [afterFrame]
  have emittedCur : emittedSt.cur = post.cur := by rw [emitShape]
  have afterActive : after.cur = some site.current := afterCur.trans (emittedCur.trans postActive)
  obtain ⟨finalRow, finalAt, _, finalGrows⟩ := retainedRows.1 _ _ nextAt
  obtain rfl := Option.some.inj (finalAt.symm.trans site.originalAt)
  have rowShape : instrs.val = recRow.instrs.val ++
      [.Prim dsts (.GetRecordElements keys) (LiftGuard.singletonArgument recId) (some failBlock)] := instrsVal
  have laterF : recRow.instrs.val <+: site.original.instrs.val := by
    have := finalGrows
    change instrs.val <+: _ at this
    rw [rowShape] at this
    exact (List.prefix_append _ _).trans this
  have primAt : site.original.instrs.val[recRow.instrs.val.length]? =
      some (.Prim dsts (.GetRecordElements keys) (LiftGuard.singletonArgument recId) (some failBlock)) := by
    obtain ⟨tail, whole⟩ := finalGrows
    change instrs.val ++ tail = _ at whole
    rw [← whole, rowShape, List.append_assoc]
    simp
  -- the frame fields the reads keep
  have tablesRec := LiftEmissionEffects.Worker.read _ _ _ _ _ recRead
  have tablesEq : LiftEmissionEffects.effectTable keysState = LiftEmissionEffects.effectTable site.state := by
    rw [keysShape]; exact tablesRec
  have labelsRec := LiftBoundsFields.Worker.read _ _ _ _ _ recRead
  have preLabels : keysState.label_block = site.state.label_block := by
    rw [keysShape]; exact congrArg (fun x => x.2.2.1) labelsRec
  have preParams : keysState.param_regs = site.state.param_regs := congrArg (fun x => x.2.2.2.2.1) tablesEq
  have preNumbers : keysState.ssa_of = site.state.ssa_of := congrArg (fun x => x.2.2.2.2.2.1) tablesEq
  have preRegs : keysState.regs = site.state.regs := by rw [keysShape]; exact readMono.fields.1
  have preLay : keysState.lay = site.state.lay := by rw [keysShape]; exact readMono.fields.2.1
  have preStack : keysState.hstack = site.state.hstack := by rw [keysShape]; exact readMono.fields.2.2.2.2.1
  -- the record read
  have recTypes : recState.val_types.val <+: site.fn.val_types.val := keysGrown.trans typesPrefixF
  let events : Trace := []
  obtain ⟨ready, runAll, done0, recRead0, grows0⟩ := LiftReadPrefix.read_step (runtime := runtime) site
    setting.links unique fits (LiftReadPrefix.ReadDone.start site) recRead recDecoded recValue recRange linked
    (by rw [show recState.new_lits = keysState.new_lits by rw [keysShape]]; exact litsKeptF) recRowAt
    laterF (LiftMixed.types_kept_of_prefix recTypes) site.lifted.fits.2
    (by have := (readMono.types.trans keysGrown).length_le; omega)
  have doneF : LiftReadPrefix.ReadDone site keysState recRow ready := ReadDone.widen done0 keysShape keysGrown
  -- the reads add no rows
  have preRows : site.state.blocks.val.length ≤ keysState.blocks.val.length := by
    rw [keysShape]; exact (LiftEmissionGrowth.grows_of_keeps fun _ held =>
      (LiftEmissionGrowth.Worker.read _ _ _ _ held _ recRead).2.1 : LiftEmissionGrowth.Grows site.state recState).rows.length_le
  -- the trampoline and the label it lands on
  have siteOther : LiftEffectFields.handlerOpcode ins.opcode = false := by rw [opcode]; decide
  have siteBif : LiftBifFields.bifOpcode ins.opcode = false := by rw [opcode]; decide
  have member := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ member)
  obtain ⟨st0, entered⟩ := placementEntered core site
  have listedFinal := listed_final_of_listed site width entered stopAt within bytecode siteBif
    (fun _ _ run => get_record_edges bytecode opcode run (by rw [operands]; rfl) labelled)
  have readKept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := fun a small => grows0.kept a small
  have failNe : site.current.val ≠ failBlock.val := by omega
  have postAfter : post.blocks.val.length ≤ after.blocks.val.length := by omega
  have closedRow : after.blocks.val[failBlock.val]? = post.blocks.val[failBlock.val]? := by
    rw [afterBlocks, emittedBlocks, List.getElem?_set_ne failNe]
  have away : after.cur ≠ some failBlock := by
    rw [afterActive]
    intro same
    exact failNe (congrArg UScalar.val (Option.some.inj same))
  have edgeOf : ssa.verify.instr_edge (.Prim dsts (.GetRecordElements keys) (LiftGuard.singletonArgument recId)
      (some failBlock)) = ok (some failBlock) := rfl
  have failEdge := site.instr_edge_successor primAt edgeOf
  obtain ⟨pc', dense, landing, count, pcAt, rankDense, ⟨trowE, trowAt, _⟩, reachedT, ⟨rowD, rowDAt, rowDParams⟩,
    plainOf, landingPath, pending⟩ := trampoline_landing argsRead setting codeFits site stopAt within
      bytecode siteOther listedFinal preRegs preParams preNumbers preLabels preRows trampRun dispatch postAfter
      closedRow away failEdge ready.frame.regs readKept
  obtain rfl := Option.some.inj (pcAt.symm.trans failPc)
  -- the primitive at the read point
  have grown := doneF.grows.length_le
  obtain ⟨ids, updated, new, body, step, newAt, newRank, lowered, fetched⟩ :=
    site.fetch_edge_instruction setting.links (LiftSsaExt.module_function_at_of_callee unique site.linked) fits
      (i := recRow.instrs.val.length - site.prefixRow.instrs.val.length)
      (by rw [Nat.add_sub_cancel' grown]; exact primAt) trowAt reachedT
  have updatedEq := LiftMixed.set_instr_edge_prim step (new := new) (by simpa using newAt)
  subst updatedEq
  have newDense : new = dense := UScalar.eq_of_val_eq (by rw [newRank, rankDense])
  subst newDense
  rw [lower_get_record_elements rowDAt rowDParams (plainOf notTry), keysF] at lowered
  obtain rfl := Option.some.inj lowered
  have argsVal : (LiftGuard.singletonArgument recId).val = [recId] := by
    simp [LiftGuard.singletonArgument, alloc.slice.Slice.into_vec, alloc.vec.Vec.val]
  have readyAt : lifted.fetch ready.frame.point = some (.reference (.prim ⟨.getRecordElements idxs,
      (LiftGuard.singletonArgument recId).val.map (CoreToFullSsa.operand site.entry.params.val),
      dsts.val.map (CoreToFullSsa.slot site.entry.params.val),
      some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩)) := by
    rw [doneF.point]; exact fetched
  have operandsRead : ((LiftGuard.singletonArgument recId).val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
      (FullSsa.Operand.read ready.frame.regs) = some [recX] := by
    rw [argsVal]; simp [recRead0]
  have sourceRead : [srcRec].mapM (FullBeam.Src.read s.frame.regs) = some [recX] := by
    simp [List.mapM_cons, recValue]
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, runAll.process]
  have dstsEq : dsts.val = fresh := by simpa using dstsVal
  have freshWidth : fresh.length = destRegs.length := by rw [freshLen, destWidth]; simp
  rcases getRecord_eval runtime idxs recX with ⟨vals, valsLen, evaluated⟩ | ⟨exc, evaluated⟩
  · -- every key found: the values are written in order
    let pairs := destRegs.zip dsts.val
    have pairsFst : pairs.map Prod.fst = destRegs := by
      simp only [pairs]; rw [List.map_fst_zip (by rw [dstsEq, freshWidth])]
    have pairsSnd : pairs.map Prod.snd = dsts.val := by
      simp only [pairs]; rw [List.map_snd_zip (by rw [dstsEq, freshWidth])]
    have pairsLen : pairs.length = vals.length := by
      simp only [pairs, List.length_zip, dstsEq, freshWidth, valsLen, destWidth]; simp
    have older : ∀ (i : Nat) (b : ssa.ValId), keysState.regs.val[i]? = some (some b) →
        b.val < recState.val_types.val.length := by
      intro i b found
      rw [preRegs] at found
      have := site.lifted.emitsIn_bindings site.emission i b found
      have := readMono.types.length_le
      omega
    have ranges : ∀ p ∈ pairs, p.1.inRange site.state ∧ p.1.unaliased site.state := fun p member =>
      destRanges p.1 (pairsFst ▸ List.mem_map_of_mem member)
    have emitRegs : emittedSt.regs = site.state.regs :=
      (show emittedSt.regs = keysState.regs by rw [emitShape, postShape]).trans preRegs
    have emitLay : emittedSt.lay = site.state.lay :=
      (show emittedSt.lay = keysState.lay by rw [emitShape, postShape]).trans preLay
    have sizedE : LiftFrame.RegistersSized emittedSt := by
      obtain ⟨exact, small⟩ := site.registerWidth
      exact ⟨by rw [emitRegs, emitLay]; exact exact, by rw [emitRegs]; exact small⟩
    obtain ⟨_, afterRegs⟩ := write_dsts pairs (by simpa using pairsSnd)
      (fun k r v found => by
        have := destsAt k r (List.getElem?_zip_eq_some.mp found).1
        simpa [BeamcProofs.Ssa.deref_val] using this)
      (fun p member => LiftB0Map.Register.inRange_of_lay emitLay (ranges p member).1) sizedE writeRun
    have written : after.regs.val = bindSlots site.state keysState.regs.val pairs := by
      rw [afterRegs, emitRegs, ← preRegs, bindSlots_of_lay emitLay]
    have afterLay : after.lay = site.state.lay := by rw [afterFrame]; exact emitLay
    have afterStack : after.hstack = site.state.hstack := by rw [afterFrame, emitShape, postShape]; exact preStack
    have handlersReady : FrameHandlersAgree site.context site.state s.frame ready.frame :=
      LiftB0MapSite.handlers_of_same site.handlers doneF.handlersTarget.1 doneF.handlersTarget.2
    have targetPc : ready.advance.frame.point = { t.frame.point with pc := t.frame.point.pc +
        (({ recRow with instrs } : ssa.SsaBlock).instrs.val.length - site.prefixRow.instrs.val.length) } := by
      have rowLen : ({ recRow with instrs } : ssa.SsaBlock).instrs.val.length = recRow.instrs.val.length + 1 := by
        show instrs.val.length = _
        rw [rowShape]; simp
      have pcEq : t.frame.point.pc + (recRow.instrs.val.length - site.prefixRow.instrs.val.length) + 1 =
          t.frame.point.pc + (recRow.instrs.val.length + 1 - site.prefixRow.instrs.val.length) := by omega
      rw [rowLen]
      show { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
      rw [doneF.point]
      simp only [pcEq]
    obtain ⟨sourceRegs, sourceWritten, successor⟩ := FramePlacement.prim_writes_successor site doneF stopAt within
      dispatch nextWidth afterActive nextAt (by rw [nextWidth]; simpa using offset) targetPc pairs vals pairsLen ranges
      afterLay written afterStack older (by rw [pairsSnd, dstsEq]; exact freshIds) handlersReady
    have sourceWritten' : s.frame.regs.writeMany (destRegs.map (·.beamSlot)) vals = some sourceRegs := by
      rw [← pairsFst, List.map_map]; exact sourceWritten
    have bound : FullSsa.bindResults ready.frame.regs (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) vals =
        some (((pairs.map (CoreToFullSsa.slot site.entry.params.val ·.2)).zip vals).foldl
          (fun rs (slot, value) => rs.write slot value) ready.frame.regs) := by
      have slots : pairs.map (CoreToFullSsa.slot site.entry.params.val ·.2) =
          dsts.val.map (CoreToFullSsa.slot site.entry.params.val) := by
        rw [← pairsSnd, List.map_map]; rfl
      rw [slots]
      unfold FullSsa.bindResults
      rw [if_pos (by simp [dstsEq, freshWidth, valsLen, destWidth])]
    exact .fallibleValues sourceAt sourceRead (evaluated _ _) sourceWritten' runAll readyAt
      (.inl ⟨_, .reference _ _ _ _⟩) operandsRead (evaluated _ _) rfl processReady bound successor
  · -- a key missing: the fail label
    let failPoint : Point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base new.val⟩
    have frameEq : (ready.atPc (CoreToFullSsa.blockPc site.fn site.base new.val)).frame =
        { t.frame with point := failPoint, regs := ready.frame.regs } := by
      have modEq : ready.frame.point.modAtom = site.fn.mod_atom.val := by rw [doneF.point, site.targetPc]
      obtain ⟨hh, hc⟩ := doneF.handlersTarget
      simp only [State.atPc]
      revert hh hc modEq
      generalize ready.frame = rf
      intro hh hc modEq
      obtain ⟨⟨m, q⟩, r, h, c⟩ := rf
      simp only at hh hc modEq
      subst hh hc modEq
      rfl
    exact .fallibleJump sourceAt sourceRead (evaluated _ _) runAll readyAt
      (.reference _ _ _ _) operandsRead (evaluated _ _) rfl processReady (frameEq ▸ landingPath) (.inr pending)

/-! ### The record type tests (187, 190) -/

open BeamcProofs.Sim.BeamToSsa.LiftFrame (Register) in
/-- **A guard on one read subject at a frame placement, both arms closed**: the shape of
`LiftB0TypeTests.unary_guard_site` once the dispatch reached `test` with the primitive `op` on the
subject. `listed`: the instruction's effect lists the fail label. -/
theorem subject_guard_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (plainH : LiftEffectFields.handlerOpcode ins.opcode = false)
    (plainB : LiftBifFields.bifOpcode ins.opcode = false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {subjectArg : beam.BeamArg} {subject : ssa.ValId} {readState : FnLift}
    (readRun : FnLift.read site.state site.lifted.input subjectArg site.bytecode = ok (.Ok subject, readState))
    {op : ssa.PrimOp} {label : U32}
    (tested : FnLift.test readState site.lifted.input op (LiftGuard.singletonArgument subject) label site.bytecode =
      ok (.Ok (), after))
    (listed : ∀ (st : FnLift) (e0 : Eff), FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) →
      label ∈ e0.edges.val)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (range : LiftReadPrefix.ArgInRange site.state subjectArg)
    {src : FullBeam.Src} {value : FullVal}
    (decoded : site.context.src subjectArg = some src) (read : src.read s.frame.regs = some value)
    {P : LiftSsaExt.Primitive} {passes : Bool} {failure : Nat}
    (lowers : ∀ (cond : ssa.ValId) (instruction : ssa.SsaInstr),
      ssa.lift.result_primitive cond op (LiftGuard.singletonArgument subject) none = ok instruction →
      site.fn.val_types.val[cond.val]? = some .Bool →
      ∀ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val instruction
        (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      body = .primitive P [CoreToFullSsa.operand site.entry.params.val subject]
        [CoreToFullSsa.slot site.entry.params.val cond] none)
    (agree : ∀ (caller : Nat) (proc : Process World), P.eval runtime caller proc [value] = .values [.bool passes] proc [])
    (sourceStep : LiftGuard.sourceStep runtime source s =
      if passes then .next [] s.advance else jump runtime s failure)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : EdgeArgsRead)
    {real : RealLift core} (setting : Setting runtime core real program source)
    (codeFits : F0CodeFits real)
    (failPc : site.context.pc label.val = some failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  -- the read keeps the frame and only grows the active row
  have first := LiftReadPrefix.read_mono readRun site.active
  have readActive : readState.cur = some site.current := first.fields.2.2.1.trans site.active
  obtain ⟨readRow, readRowAt, readGrown⟩ := first.row _ site.prefixAt
  -- the test and the branch
  obtain ⟨cond, instruction, instrs, cont, failureB, failureArgs, testedS, made, appended, condNum, targeted,
    contVal, moved, afterTypes, afterLits, closedAt, testedRegs, testedHstack, branchRun, contRow, contAt,
    contEmpty⟩ := LiftB0Test.test_shape tested valuesFit rowsFit readActive readRowAt
  have noEdge : ssa.verify.instr_edge instruction = ok none := by
    obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec made
    rfl
  have readTypes : readState.val_types.val <+: after.val_types.val := by
    rw [afterTypes]; exact List.prefix_append _ _
  have readLits : readState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← afterLits]; exact litsKept
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by
      rw [moved]; intro same
      have := (List.getElem?_eq_some_iff.mp readRowAt).1
      rw [Option.some.inj same] at contVal
      omega)
    (List.getElem?_eq_some_iff.mp closedAt).1 (by
      have := fits
      rw [BeamcProofs.Ssa.none_val] at this
      simp [U32.max, U32.numBits] at this
      omega)
  have rawAt := closedAt
  rw [← final, site.originalAt] at rawAt
  have readLater : readRow.instrs.val <+: site.original.instrs.val := by
    rw [Option.some.inj rawAt]; show readRow.instrs.val <+: instrs.val
    rw [appended]; exact List.prefix_append _ _
  have afterBelow : after.val_types.val.length < 2 ^ 32 := valuesFit
  -- the subject read
  let events : Trace := []
  obtain ⟨ready, readPrefix, done, subjectRead, grows⟩ :=
    LiftReadPrefix.read_step site projected unique fits (LiftReadPrefix.ReadDone.start site) readRun decoded
      read range linked readLits readRowAt readLater
      (LiftMixed.types_kept_of_prefix (readTypes.trans typesKept)) site.lifted.fits.2
      (by have := (first.types.trans readTypes).length_le; omega)
  -- the fail label
  obtain ⟨dest, named, numbered, present, edge⟩ := LiftB0Arms.target_label_edge targeted
  obtain ⟨_, _, regsAfter, paramsAfter, labelsAfter, numbersAfter, hstackAfter, _⟩ :=
    LiftB0Test.branch_on_fields branchRun
  have grown := LiftEmissionGrowth.lift_instr_grows dispatch
  have bounds := congrArg (fun table : LiftBoundsFields.EffectTable => table.2.2.1)
    (LiftBoundsFields.lift_instr_bounds dispatch)
  simp only [LiftBoundsFields.effectTable] at bounds
  have labels : testedS.label_block = site.state.label_block := labelsAfter.symm.trans bounds
  have params : testedS.param_regs = site.state.param_regs := paramsAfter.symm.trans grown.params
  have numbers : testedS.ssa_of = site.state.ssa_of := numbersAfter.symm.trans grown.numbers
  have regs : testedS.regs = site.state.regs := testedRegs.trans first.fields.1
  have named' : LiftHandlerAnalysis.LabelBlock site.state label dest := by
    obtain ⟨number, at_, ne, eq⟩ := named
    exact ⟨number, by rw [← labels]; exact at_, ne, eq⟩
  have numbered' : site.state.ssa_of.val[dest.val]? = some failureB := by rw [← numbers]; exact numbered
  -- the register facts of the final state
  have afterRegs : after.regs = site.state.regs := regsAfter.trans regs
  have afterHstack : after.hstack = site.state.hstack :=
    hstackAfter.trans (testedHstack.trans first.fields.2.2.2.2.1)
  have condType : site.fn.val_types.val[cond.val]? = some .Bool :=
    LiftMixed.types_kept_of_prefix typesKept cond .Bool (by rw [afterTypes, condNum]; simp)
  exact LiftB0Arms.guard_arms site projected unique fits stopAt within found plainH
    plainB dispatch skipZero nextPc argsRead setting codeFits named' numbered' present
    (LiftB0Arms.edge_args_congr regs params edge) listed failPc readPrefix done
    (fun a small => grows.kept a small) first.types.length_le condNum appended noEdge closedAt contVal moved
    contAt contEmpty afterRegs afterHstack (LiftB0Arms.extended_row (lowers cond instruction made condType))
    (by simp [subjectRead]) (agree _ _) sourceStep

/-- The linked row of a record type test (`IsNativeRecord`, `IsRecordAccessible`): a raw-Boolean
`test` of its `testPrim` type test, in an extended program. -/
theorem record_test_body {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {cond subject : ssa.ValId}
    {op : ssa.PrimOp} {T : BeamcProofs.Spec.TypeTest} {instruction : ssa.SsaInstr}
    (isRec : (∃ r, op = .IsNativeRecord r) ∨ (∃ sc, op = .IsRecordAccessible sc))
    (tested : LiftSsaExt.testPrim op = some (.typeTest T))
    (made : ssa.lift.result_primitive cond op (LiftGuard.singletonArgument subject) none = ok instruction)
    (condType : f.val_types.val[cond.val]? = some .Bool) :
    LiftSsaExt.instr names f base entry instruction link =
      some (.primitive (.test (.typeTest T) false) [CoreToFullSsa.operand entry subject]
        [CoreToFullSsa.slot entry cond] none) := by
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec made
  rcases isRec with ⟨r, rfl⟩ | ⟨sc, rfl⟩
  · simp [LiftSsaExt.testPrim] at tested
    subst tested
    simp [LiftSsaExt.instr, LiftSsaExt.callEdge, primitiveBlock, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.testPrim, LiftSsaExt.boolRep, outputs, condType, continuation_none, singletonArgument_values]
  · cases sc <;> simp [LiftSsaExt.testPrim] at tested <;> subst tested <;>
      simp [LiftSsaExt.instr, LiftSsaExt.callEdge, primitiveBlock, CoreToFullSsa.instr, CoreToFullSsa.prim,
        LiftSsaExt.testPrim, LiftSsaExt.boolRep, outputs, condType, continuation_none, singletonArgument_values]

/-- The record tests' effect lists the fail label (loops 41, 42). -/
theorem record_test_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 187#u16 ∨ ins.opcode = 190#u16)
    {e0 : Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {a : beam.BeamArg} {label : U32} (failArg : ins.args.val[0]? = some a)
    (labelOf : BeamcCore.Lift.ssa.lift.label_of a = ok label) : label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases opcode with opcode | opcode <;> rw [opcode] at run <;> reduce_at run <;>
  · obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    refine LiftB0Arms.pushed_label a0At targetRun push ?_ failArg labelOf
    first
      | (unfold FnLift.effect_of_loop41 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop41.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop42 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop42.body at h; exact h)) loopRun)

/-- The source step of a decoded type test on the answer `checked` (`LiftB0TypeTests`). -/
theorem record_test_eval (runtime : Runtime World) (caller : Nat) (process : Process World)
    {T : BeamcProofs.Spec.TypeTest} {value : FullVal} {passes : Bool} (checked : T.check [value] = some passes) :
    (LiftSsaExt.Primitive.test (.typeTest T) false).eval runtime caller process [value] =
      .values [.bool passes] process [] :=
  LiftB0TypeTests.type_test_eval runtime caller process checked

/-- **`is_native_record` (187) at a frame placement, both arms closed.** `named`: the decoded module
and name atoms are the lifter's (`global_atom`). -/
theorem native_record_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 187#u16)
    {failArg subjectArg modArg nameArg : beam.BeamArg}
    (args : ins.args.val = [failArg, subjectArg, modArg, nameArg])
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (range : LiftReadPrefix.ArgInRange site.state subjectArg)
    {src : FullBeam.Src} {value : FullVal} {passes : Bool} {failure : Nat}
    (decoded : site.context.src subjectArg = some src) (read : src.read s.frame.regs = some value)
    {modAtom nameAtom : Nat}
    (named : ∀ (st : FnLift) (m n : U32), FnLift.global_atom st site.lifted.input modArg site.bytecode = ok (.Ok m) →
      FnLift.global_atom st site.lifted.input nameArg site.bytecode = ok (.Ok n) → m.val = modAtom ∧ n.val = nameAtom)
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec (.typeTest (.nativeRecord modAtom nameAtom)) [src] [] (some failure))))
    (checked : (BeamcProofs.Spec.TypeTest.nativeRecord modAtom nameAtom).check [value] = some passes)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : EdgeArgsRead)
    {real : RealLift core} (setting : Setting runtime core real program source)
    (codeFits : F0CodeFits real)
    {label : U32} (labelOf : BeamcCore.Lift.ssa.lift.label_of failArg = ok label)
    (failPc : site.context.pc label.val = some failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, guard⟩ := extended_guard_dispatch_fields (kind := .nativeRecord) found opcode dispatch
  obtain ⟨subject, readState, readArgRun, extended⟩ := LiftLiteral.lift_continue_success guard
  unfold readGuardArg at readArgRun
  obtain ⟨arg, argAt, readRun⟩ := (bind_eq_ok _ _ _).mp readArgRun
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok subjectArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  simp only [extendGuard] at extended
  obtain ⟨m, st1, mRun, extended⟩ := LiftLiteral.lift_continue_success extended
  obtain ⟨n, st2, nRun, extended⟩ := LiftLiteral.lift_continue_success extended
  unfold readGuardAtom at mRun nRun
  obtain ⟨ma, maAt, mRun⟩ := (bind_eq_ok _ _ _).mp mRun
  obtain ⟨mv, mAtom, mRun⟩ := (bind_eq_ok _ _ _).mp mRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective mRun)
  obtain ⟨na, naAt, nRun⟩ := (bind_eq_ok _ _ _).mp nRun
  obtain ⟨nv, nAtom, nRun⟩ := (bind_eq_ok _ _ _).mp nRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective nRun)
  have maIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok modArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have naIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 3#usize = ok nameArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (maAt.symm.trans maIs)
  obtain rfl := Result.ok_injective (naAt.symm.trans naIs)
  unfold LiftLiteral.finishGuard at extended
  obtain ⟨fa, faAt, extended⟩ := (bind_eq_ok _ _ _).mp extended
  obtain ⟨label', labelled, extended⟩ := (bind_eq_ok _ _ _).mp extended
  obtain ⟨⟨⟩, after', testRun, fin⟩ := LiftLiteral.lift_continue_success extended
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  have faIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok failArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (faAt.symm.trans faIs)
  obtain rfl := Result.ok_injective (labelled.symm.trans labelOf)
  obtain ⟨hm, hn⟩ := named readState m n mAtom nAtom
  exact subject_guard_site site projected unique fits stopAt within found (by rw [opcode]; decide)
    (by rw [opcode]; decide) dispatch skipZero readRun testRun
    (fun st e0 run => record_test_edges found (.inl opcode) run (by simp [args]) labelOf)
    linked range decoded read (P := .test (.typeTest (.nativeRecord modAtom nameAtom)) false) (passes := passes)
    (by
      intro cond instruction made condType body lowered
      cases program with
      | reference old =>
        exfalso
        obtain ⟨dsts, rfl, _⟩ := LiftControl.result_primitive_spec made
        simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
      | extended tables code =>
        simp only [LiftSsaExt.Program.lowerInstr] at lowered
        rw [record_test_body (T := .nativeRecord modAtom nameAtom) (.inl ⟨_, rfl⟩) (by simp [LiftSsaExt.testPrim, hm, hn]) made condType] at lowered
        exact (Option.some.inj lowered).symm)
    (fun caller proc => record_test_eval runtime caller proc checked)
    (LiftB0TypeTests.type_test_source_step runtime source s fetched read checked) nextPc argsRead setting codeFits
    failPc

/-- **`is_record_accessible` (190) at a frame placement, both arms closed.** `scopeOf`: the decoded
scope is the lifter's (`external` for the exported-only test, otherwise the current module). -/
theorem record_accessible_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 190#u16)
    {failArg subjectArg : beam.BeamArg} {scopeAtom : U32}
    (args : ins.args.val = [failArg, subjectArg, .Atom scopeAtom])
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (range : LiftReadPrefix.ArgInRange site.state subjectArg)
    {src : FullBeam.Src} {value : FullVal} {passes : Bool} {failure : Nat}
    (decoded : site.context.src subjectArg = some src) (read : src.read s.frame.regs = some value)
    {scope : Option Nat}
    (scopeOf : ∀ (st : FnLift) (nm : Str) (isExternal : Bool),
      FnLift.atom_name st site.lifted.input (.Atom scopeAtom) = ok nm →
      Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "external") = ok isExternal →
      scope = if isExternal then none else some site.lifted.input.mc.mod_atom.val)
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec (.typeTest (.recordAccessible scope)) [src] [] (some failure))))
    (checked : (BeamcProofs.Spec.TypeTest.recordAccessible scope).check [value] = some passes)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : EdgeArgsRead)
    {real : RealLift core} (setting : Setting runtime core real program source)
    (codeFits : F0CodeFits real)
    {label : U32} (labelOf : BeamcCore.Lift.ssa.lift.label_of failArg = ok label)
    (failPc : site.context.pc label.val = some failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, guard⟩ := extended_guard_dispatch_fields (kind := .recordAccessible) found opcode dispatch
  obtain ⟨subject, readState, readArgRun, extended⟩ := LiftLiteral.lift_continue_success guard
  unfold readGuardArg at readArgRun
  obtain ⟨arg, argAt, readRun⟩ := (bind_eq_ok _ _ _).mp readArgRun
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok subjectArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have scIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok (.Atom scopeAtom) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  simp only [extendGuard, scIs, bind_ok, recordAccessibleGuard] at extended
  obtain ⟨nm, nmRun, extended⟩ := (bind_eq_ok _ _ _).mp extended
  obtain ⟨isExternal, compared, extended⟩ := (bind_eq_ok _ _ _).mp extended
  have scopeEq := scopeOf readState nm isExternal nmRun compared
  have faIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok failArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain ⟨sc, scOf, extended⟩ : ∃ sc : ssa.RecordScope,
      LiftSsaExt.testPrim (.IsRecordAccessible sc) = some (.typeTest (.recordAccessible scope)) ∧
      LiftLiteral.finishGuard readState site.lifted.input ins.args.deref site.bytecode (.IsRecordAccessible sc)
        (LiftGuard.singletonArgument subject) = ok (.Ok (), after) := by
    cases isExternal
    · refine ⟨.Module site.lifted.input.mc.mod_atom, by simp [LiftSsaExt.testPrim, scopeEq], ?_⟩
      simpa using extended
    · refine ⟨.External, by simp [LiftSsaExt.testPrim, scopeEq], ?_⟩
      simpa using extended
  unfold LiftLiteral.finishGuard at extended
  obtain ⟨fa, faAt, extended⟩ := (bind_eq_ok _ _ _).mp extended
  obtain ⟨label', labelled, extended⟩ := (bind_eq_ok _ _ _).mp extended
  obtain ⟨⟨⟩, after', testRun, fin⟩ := LiftLiteral.lift_continue_success extended
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain rfl := Result.ok_injective (faAt.symm.trans faIs)
  obtain rfl := Result.ok_injective (labelled.symm.trans labelOf)
  exact subject_guard_site site projected unique fits stopAt within found (by rw [opcode]; decide)
    (by rw [opcode]; decide) dispatch skipZero readRun testRun
    (fun st e0 run => record_test_edges found (.inr opcode) run (by simp [args]) labelOf)
    linked range decoded read (P := .test (.typeTest (.recordAccessible scope)) false) (passes := passes)
    (by
      intro cond instruction made condType body lowered
      cases program with
      | reference old =>
        exfalso
        obtain ⟨dsts, rfl, _⟩ := LiftControl.result_primitive_spec made
        cases sc <;> simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
      | extended tables code =>
        simp only [LiftSsaExt.Program.lowerInstr] at lowered
        rw [record_test_body (.inr ⟨_, rfl⟩) scOf made condType] at lowered
        exact (Option.some.inj lowered).symm)
    (fun caller proc => record_test_eval runtime caller proc checked)
    (LiftB0TypeTests.type_test_source_step runtime source s fetched read checked) nextPc argsRead setting codeFits
    failPc

end BeamcProofs.Top.LiftRecordFamily
