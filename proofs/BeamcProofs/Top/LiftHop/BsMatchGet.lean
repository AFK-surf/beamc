import BeamcProofs.Top.LiftHop.BsMatchTail

/-!
G4-bsmatch: the target rows of the `integer` / `binary` / `skip` commands of a `bs_match` piece.
The reference projection has no row for `BsGet` / `BsSkip`; the extended projection lowers them to
the source's primitives (`LiftSsaExt.prim`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

/-- A binary read row lowers to the reference `bsGetBinary` primitive. -/
theorem get_binary_lowered {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Binary unit flags) args none)
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body) :
    body = .reference (.prim ⟨.bsGetBinary unit.val, args.val.map (CoreToFullSsa.operand entry),
      dsts.val.map (CoreToFullSsa.slot entry), none⟩) := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

/-- An integer read row lowers to the reference `bsGetInteger` primitive with the flags' byte
order and signedness. -/
theorem get_integer_lowered {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Integer unit flags) args none)
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body) :
    body = .reference (.prim ⟨.bsGetInteger unit.val (CoreToFullSsa.flagEndian flags) (flags.val.testBit 2),
      args.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry), none⟩) := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

/-- An integer skip row lowers to the extended `bsSkipInteger` primitive. -/
theorem skip_integer_lowered {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry
      (.Prim (alloc.vec.Vec.new ssa.ValId) (.BsSkip .Integer unit flags) args none)
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body) :
    body = .primitive (.bsSkipInteger unit.val) (args.val.map (CoreToFullSsa.operand entry)) [] none := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

open BeamcProofs.Top.LiftReadPrefix in
/-- **A read, then a result primitive on the context and the read value, then a write.** The
target runs the read's silent prefix to `ready`, where it fetches the primitive's reference row;
the lifter's row after the write is the read's row and that primitive. -/
theorem MatchPiecePlacement.read_prim_row {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg dstArg : beam.BeamArg} {v dst : ssa.ValId} {readState afterPrim next : FnLift}
    {op : ssa.PrimOp} {refOp : Prim}
    (shape : ∀ (dsts args : alloc.vec.Vec ssa.ValId) (body : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val
        (.Prim dsts op args none) (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      body = .reference (.prim ⟨refOp, args.val.map (CoreToFullSsa.operand piece.site.entry.params.val),
        dsts.val.map (CoreToFullSsa.slot piece.site.entry.params.val), none⟩))
    (readRun : FnLift.read piece.state piece.site.lifted.input arg piece.site.bytecode = ok (.Ok v, readState))
    (primRun : FnLift.prim1 readState op (LiftLiteral.twoValues piece.context v) .Term none = ok (dst, afterPrim))
    (writeRun : FnLift.write afterPrim piece.site.lifted.input dstArg dst piece.site.bytecode = ok (.Ok (), next))
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val)
    {src : FullBeam.Src} {x : FullVal}
    (decoded : piece.site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange piece.state arg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: piece.site.lifted.emitted.new_lits.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      piece.site.fn.val_types.val[id.val]? = some ty)
    (valuesFit : readState.val_types.val.length < 2 ^ 32) :
    ∃ (ready : State World) (events : Trace) (readRow nextRow : ssa.SsaBlock),
      LiftBranchTrace.Prefix runtime program t ready events ∧ RowReadDone piece.toRowSite readState readRow ready ∧
      (CoreToFullSsa.operand piece.site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows piece.site.entry.params.val piece.state readState v t ready ∧
      next.cur = some piece.current ∧ next.blocks.val[piece.current.val]? = some nextRow ∧
      nextRow.instrs.val.length = readRow.instrs.val.length + 1 ∧
      piece.prefixRow.instrs.val <+: nextRow.instrs.val ∧
      program.fetch ready.frame.point = some (.reference (.prim ⟨refOp,
        [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
          CoreToFullSsa.operand piece.site.entry.params.val v],
        [CoreToFullSsa.slot piece.site.entry.params.val dst], none⟩)) ∧
      afterPrim = { readState with val_types := afterPrim.val_types, blocks := afterPrim.blocks } ∧
      dst.val = readState.val_types.val.length ∧
      piece.state.val_types.val.length ≤ readState.val_types.val.length := by
  have mono := read_mono readRun piece.active
  obtain ⟨readRow, rowAt, readGrows⟩ := mono.row _ piece.prefixAt
  have activeRead : readState.cur = some piece.current := mono.fields.2.2.1.trans piece.active
  obtain ⟨nextRow, dsts, afterEq, _, dstFresh, primRowAt, dstsVal, body⟩ :=
    prim1_shape primRun valuesFit activeRead rowAt
  obtain ⟨sameBlocks, sameCur⟩ := write_fields writeRun
  have activeAfter : afterPrim.cur = some piece.current := by rw [afterEq]; exact activeRead
  have nextAt : next.blocks.val[piece.current.val]? = some nextRow := by rw [sameBlocks]; exact primRowAt
  have readLater : readRow.instrs.val <+: piece.original.instrs.val := by
    have whole := later nextRow nextAt
    rw [body] at whole
    exact (List.prefix_append _ _).trans whole
  obtain ⟨ready, prefixRun, done, operandRead, kept⟩ := read_step_row (World := World) (runtime := runtime)
    piece.toRowSite projected unique fits (RowReadDone.start piece.toRowSite) readRun decoded value inRange linked
    litsKept rowAt readLater typesKept piece.site.lifted.fits.2
    (show piece.state.val_types.val.length < 2 ^ 32 by
      have := (read_mono readRun piece.active).types.length_le
      have := valuesFit
      omega)
  have inOriginal : piece.original.instrs.val[piece.prefixRow.instrs.val.length +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length)]? =
      some (.Prim dsts op (LiftLiteral.twoValues piece.context v) none) := by
    have longer := readGrows.length_le
    obtain ⟨suffix, whole⟩ := later nextRow nextAt
    rw [show piece.prefixRow.instrs.val.length + (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) =
      readRow.instrs.val.length by omega, ← whole, body, List.append_assoc,
      List.getElem?_append_right (by omega)]
    simp
  obtain ⟨actual, lowered, fetched⟩ := piece.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique piece.site.linked) fits inOriginal rfl
  obtain rfl := shape _ _ _ lowered
  refine ⟨ready, [], readRow, nextRow, prefixRun, done, operandRead, kept, by rw [sameCur]; exact activeAfter,
    nextAt, by rw [body]; simp, readGrows.trans (by rw [body]; exact List.prefix_append _ _), ?_, afterEq,
    dstFresh, mono.types.length_le⟩
  have twoVal : (LiftLiteral.twoValues piece.context v).val = [piece.context, v] := by
    simp [LiftLiteral.twoValues, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  rw [point]
  simpa [dstsVal, twoVal] using fetched

/-- With no handler on the lifter's stack, the source frame has none (`FrameHandlersAgree`). -/
theorem MatchPiecePlacement.source_clear {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) (empty : piece.state.hstack.val = []) : s.handlers = [] := by
  have rows := piece.handlers.1
  rw [empty, List.reverse_nil] at rows
  exact (List.append_eq_nil_iff.mp (List.forall₂_nil_right_iff.mp rows)).2

open BeamcProofs.Top.LiftReadPrefix in
/-- **A read and a result primitive that fails, with no handler.** The source's `exec` on the
snapshot and the read value fails; the target runs the read's silent prefix and the same reference
row (`read_prim_row`), which fails alike, and both unwind through the saved frames
(`failed_saved_raise`). -/
theorem MatchPiecePlacement.read_prim_fail {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (empty : piece.state.hstack.val = [])
    {arg dstArg : beam.BeamArg} {v dst : ssa.ValId} {readState afterPrim next : FnLift}
    {op : ssa.PrimOp} {refOp : Prim}
    (shape : ∀ (dsts args : alloc.vec.Vec ssa.ValId) (body : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val
        (.Prim dsts op args none) (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      body = .reference (.prim ⟨refOp, args.val.map (CoreToFullSsa.operand piece.site.entry.params.val),
        dsts.val.map (CoreToFullSsa.slot piece.site.entry.params.val), none⟩))
    (readRun : FnLift.read piece.state piece.site.lifted.input arg piece.site.bytecode = ok (.Ok v, readState))
    (primRun : FnLift.prim1 readState op (LiftLiteral.twoValues piece.context v) .Term none = ok (dst, afterPrim))
    (writeRun : FnLift.write afterPrim piece.site.lifted.input dstArg dst piece.site.bytecode = ok (.Ok (), next))
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val)
    {src : FullBeam.Src} {x context : FullVal} {dsts : List Nat} {exc : Exception} {beamProcess : Process World}
    {left : Trace}
    (decoded : piece.site.context.src arg = some src) (sizeValue : src.read s.frame.regs = some x)
    (contextAt : s.frame.regs 2048 = some context)
    (inRange : ArgInRange piece.state arg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: piece.site.lifted.emitted.new_lits.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      piece.site.fn.val_types.val[id.val]? = some ty)
    (valuesFit : readState.val_types.val.length < 2 ^ 32)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec refOp [.reg 2048, src] dsts none)))
    (sourceEval : refOp.eval runtime s.currentModule s.process [context, x] = .failed exc beamProcess left)
    (budgets : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨ready, events, readRow, nextRow, setup, done, sizeRead, readKept, active, nextAt, rowWidth, grows, fetched,
      afterEq, dstFresh, readLonger⟩ :=
    piece.read_prim_row (runtime := runtime) projected unique fits shape readRun primRun writeRun later decoded
      sizeValue inRange linked litsKept typesKept valuesFit
  have contextKept := readKept.kept _ piece.context_old
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  have modules : s.currentModule = t.currentModule := piece.same_module
  obtain ⟨ssaProcess, eval, processes⟩ :=
    prim_eval_reds_failed runtime _ budgets sourceEval ready.process setup.process
  rw [modules, ← sameModule] at eval
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
      CoreToFullSsa.operand piece.site.entry.params.val v].mapM (FullSsa.Operand.read ready.frame.regs) =
      some [context, x] := by
    have ctxRead : (CoreToFullSsa.operand piece.site.entry.params.val piece.context).read ready.frame.regs =
        some context := by
      have snap := piece.snapshot
      rw [contextAt] at snap
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at sizeRead ⊢
      rw [contextKept, ← snap]
    simp only [List.mapM_cons, List.mapM_nil, ctxRead, sizeRead]
    rfl
  have sourceRead : [FullBeam.Src.reg 2048, src].mapM (FullBeam.Src.read s.frame.regs) = some [context, x] := by
    have ctxSrc : FullBeam.Src.read s.frame.regs (.reg 2048) = some context := contextAt
    simp only [List.mapM_cons, List.mapM_nil, ctxSrc, sizeValue]
    rfl
  exact failed_saved_raise sourceAt sourceRead sourceEval setup fetched (.reference _ _ _ _) targetRead eval rfl
    processes (piece.source_clear empty) piece.handlers.2.1 saved

open BeamcProofs.Top.LiftReadPrefix in
/-- **A `binary` piece step.** The lifter reads the size operand, emits `BsGet Binary` on the
context and the size and binds the destination; the target runs the read's silent prefix and the
reference `bsGetBinary` row; the source runs `bs_get_binary`. With no handler on the lifter's stack
the row has no exception edge (`exc_edge_none`). The caller gives the read's kept tables
(`kept_of_next`) and the destination register (`destination_register`); the target's evaluation
follows from the source's (`prim_eval_reds`). -/
theorem MatchPiecePlacement.binary_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    (empty : piece.state.hstack.val = [])
    {i : U32} {u : U64} {flagsArg sizeArg dstArg : beam.BeamArg}
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "binary")
    (flagsAt : piece.commands.val[piece.cursor.val + 2]? = some flagsArg)
    (sizeAt : piece.commands.val[piece.cursor.val + 3]? = some sizeArg)
    (unitAt : piece.commands.val[piece.cursor.val + 4]? = some (.Unsigned u))
    (dstAt : piece.commands.val[piece.cursor.val + 5]? = some dstArg)
    {src : FullBeam.Src} {x context value : FullVal} {d : Nat} {left : Trace} {beamProcess : Process World}
    (decoded : piece.site.context.src sizeArg = some src) (sizeValue : src.read s.frame.regs = some x)
    (contextAt : s.frame.regs 2048 = some context)
    (inRange : ArgInRange piece.state sizeArg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (kept : ∀ {v : ssa.ValId} {st : FnLift},
      FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v, st) →
      st.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st.val_types.val.length < 2 ^ 32 ∧
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st.val_types.val[id.val]? = some ty →
        piece.site.fn.val_types.val[id.val]? = some ty)
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (.bsGetBinary (UScalar.cast .U32 u).val) [.reg 2048, src] [d] none)))
    (sourceEval : Prim.eval runtime s.currentModule s.process (.bsGetBinary (UScalar.cast .U32 u).val)
      [context, x] = .values [value] beamProcess left)
    (budgets : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    {dstReg : LiftFrame.Register} (dstIs : dstArg = dstReg.operand) (slotIs : d = dstReg.beamSlot)
    (dstRange : dstReg.inRange piece.state) (aliasFree : dstReg.unaliased piece.state)
    (notSnapshot : d ≠ 2048)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      piece.cursor.val + 6 < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  obtain ⟨flags, sizeFlag, size, dst, afterRead, afterExc, afterPrim, exc, _, _, readRun, excRun, primRun, writeRun,
    width, _⟩ := LiftLiteral.binary_parts tagAt named flagsAt sizeAt unitAt dstAt commandRun
  obtain ⟨rfl, rfl⟩ := LiftLiteral.exc_edge_none
    (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
  obtain ⟨litsKept, valuesFit, typesKept⟩ := kept readRun
  have later : ∀ row, next.blocks.val[piece.current.val]? = some row →
      row.instrs.val <+: piece.original.instrs.val := by
    intro row rowAt
    obtain ⟨k'', next', after, r, k, commandRun', rest, _, dispatch⟩ := piece.next_command stopAt within
    rw [commandRun] at commandRun'
    obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
    obtain ⟨index, _, emission⟩ :=
      piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
    obtain ⟨mid, midAt, _, rowMid⟩ := rest.grows.rows.1 _ _ rowAt
    obtain ⟨final, finalAt, _, midFinal⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ midAt
    obtain rfl := Option.some.inj (piece.originalAt.symm.trans finalAt)
    exact rowMid.trans midFinal
  obtain ⟨ready, events, readRow, nextRow, setup, done, sizeRead, readKept, active, nextAt, rowWidth, grows, fetched,
      afterEq, dstFresh, readLonger⟩ :=
    piece.read_prim_row (runtime := runtime) projected unique fits
      (fun _ _ _ lowered => get_binary_lowered lowered) readRun primRun writeRun later decoded sizeValue
      inRange linked litsKept typesKept valuesFit
  have contextKept := readKept.kept _ piece.context_old
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have readGrows : piece.prefixRow.instrs.val <+: readRow.instrs.val := done.grows
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  have modules : s.currentModule = t.currentModule := piece.same_module
  obtain ⟨ssaProcess, right, eval, observe, processes⟩ :=
    prim_eval_reds runtime _ budgets sourceEval ready.process setup.process
  rw [modules] at eval
  subst dstIs
  obtain ⟨registers, sized, handlers⟩ :=
    piece.write_relations (value := value) done afterEq (by omega) dstRange aliasFree writeRun
  rw [← slotIs] at registers handlers
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
      CoreToFullSsa.operand piece.site.entry.params.val size].mapM (FullSsa.Operand.read ready.frame.regs) =
      some [context, x] := by
    have ctxRead : (CoreToFullSsa.operand piece.site.entry.params.val piece.context).read ready.frame.regs =
        some context := by
      have snap := piece.snapshot
      rw [contextAt] at snap
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at sizeRead ⊢
      rw [contextKept, ← snap]
    simp only [List.mapM_cons, List.mapM_nil, ctxRead, sizeRead]
    rfl
  exact piece.prim_step stopAt within commandRun active nextAt grows setup fetched
    (by have := readGrows.length_le; rw [point, rowWidth]; simp only; omega)
    (by rw [point])
    sourceAt (by
      have ctxSrc : FullBeam.Src.read s.frame.regs (.reg 2048) = some context := contextAt
      simp only [List.mapM_cons, List.mapM_nil, ctxSrc, sizeValue]
      rfl) sourceEval targetRead
    (by rw [sameModule]; exact eval) observe processes saved registers sized handlers
    (snapshot_write (piece.snapshot.trans contextKept.symm) notSnapshot
      (by have := piece.context_old; omega)) (by rw [width] at *; exact lastPc)

open BeamcProofs.Top.LiftReadPrefix in
/-- **An `integer` piece step.** As `binary_step`, with the reference `bsGetInteger` row whose byte
order and signedness come from the lifter's flag word; the source's integer read is stated on that
word (its decoder `bitsFlags` gives the same order, C3's `flagEndian_eq`; `integer_flags_agree`). -/
theorem MatchPiecePlacement.integer_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    (empty : piece.state.hstack.val = [])
    {i : U32} {u : U64} {flagsArg sizeArg dstArg : beam.BeamArg}
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "integer")
    (flagsAt : piece.commands.val[piece.cursor.val + 2]? = some flagsArg)
    (sizeAt : piece.commands.val[piece.cursor.val + 3]? = some sizeArg)
    (unitAt : piece.commands.val[piece.cursor.val + 4]? = some (.Unsigned u))
    (dstAt : piece.commands.val[piece.cursor.val + 5]? = some dstArg)
    {src : FullBeam.Src} {x context value : FullVal} {d : Nat} {left : Trace} {beamProcess : Process World}
    (decoded : piece.site.context.src sizeArg = some src) (sizeValue : src.read s.frame.regs = some x)
    (contextAt : s.frame.regs 2048 = some context)
    (inRange : ArgInRange piece.state sizeArg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (kept : ∀ {v : ssa.ValId} {st : FnLift},
      FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v, st) →
      st.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st.val_types.val.length < 2 ^ 32 ∧
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st.val_types.val[id.val]? = some ty →
        piece.site.fn.val_types.val[id.val]? = some ty)
    (sourceAt : ∀ flags sizeFlag : U32, FnLift.bs_flags piece.state piece.site.lifted.input flagsArg piece.site.bytecode = ok (.Ok flags) →
      FnLift.bs_default_size_flag piece.state piece.site.lifted.input sizeArg none piece.site.bytecode = ok (.Ok sizeFlag) →
      source.fetch s.frame.point = some (.reference (.exec (.bsGetInteger (UScalar.cast .U32 u).val (CoreToFullSsa.flagEndian (flags ||| sizeFlag))
        ((flags ||| sizeFlag).val.testBit 2)) [.reg 2048, src] [d] none)) ∧
      Prim.eval runtime s.currentModule s.process (.bsGetInteger (UScalar.cast .U32 u).val (CoreToFullSsa.flagEndian (flags ||| sizeFlag))
        ((flags ||| sizeFlag).val.testBit 2)) [context, x] = .values [value] beamProcess left)
    (budgets : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    {dstReg : LiftFrame.Register} (dstIs : dstArg = dstReg.operand) (slotIs : d = dstReg.beamSlot)
    (dstRange : dstReg.inRange piece.state) (aliasFree : dstReg.unaliased piece.state)
    (notSnapshot : d ≠ 2048)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      piece.cursor.val + 6 < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  obtain ⟨flags, sizeFlag, size, dst, afterRead, afterExc, afterPrim, exc, flagsRun, sizeFlagRun, readRun, excRun,
    primRun, writeRun, width, _⟩ := LiftLiteral.integer_parts tagAt named flagsAt sizeAt unitAt dstAt commandRun
  obtain ⟨rfl, rfl⟩ := LiftLiteral.exc_edge_none
    (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
  obtain ⟨litsKept, valuesFit, typesKept⟩ := kept readRun
  have later : ∀ row, next.blocks.val[piece.current.val]? = some row →
      row.instrs.val <+: piece.original.instrs.val := by
    intro row rowAt
    obtain ⟨k'', next', after, r, k, commandRun', rest, _, dispatch⟩ := piece.next_command stopAt within
    rw [commandRun] at commandRun'
    obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
    obtain ⟨index, _, emission⟩ :=
      piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
    obtain ⟨mid, midAt, _, rowMid⟩ := rest.grows.rows.1 _ _ rowAt
    obtain ⟨final, finalAt, _, midFinal⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ midAt
    obtain rfl := Option.some.inj (piece.originalAt.symm.trans finalAt)
    exact rowMid.trans midFinal
  obtain ⟨ready, events, readRow, nextRow, setup, done, sizeRead, readKept, active, nextAt, rowWidth, grows, fetched,
      afterEq, dstFresh, readLonger⟩ :=
    piece.read_prim_row (runtime := runtime) projected unique fits
      (fun _ _ _ lowered => get_integer_lowered lowered) readRun primRun writeRun later decoded sizeValue
      inRange linked litsKept typesKept valuesFit
  have contextKept := readKept.kept _ piece.context_old
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have readGrows : piece.prefixRow.instrs.val <+: readRow.instrs.val := done.grows
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  have modules : s.currentModule = t.currentModule := piece.same_module
  obtain ⟨sourceAt, sourceEval⟩ := sourceAt flags sizeFlag flagsRun sizeFlagRun
  obtain ⟨ssaProcess, right, eval, observe, processes⟩ :=
    prim_eval_reds runtime _ budgets sourceEval ready.process setup.process
  rw [modules] at eval
  subst dstIs
  obtain ⟨registers, sized, handlers⟩ :=
    piece.write_relations (value := value) done afterEq (by omega) dstRange aliasFree writeRun
  rw [← slotIs] at registers handlers
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
      CoreToFullSsa.operand piece.site.entry.params.val size].mapM (FullSsa.Operand.read ready.frame.regs) =
      some [context, x] := by
    have ctxRead : (CoreToFullSsa.operand piece.site.entry.params.val piece.context).read ready.frame.regs =
        some context := by
      have snap := piece.snapshot
      rw [contextAt] at snap
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at sizeRead ⊢
      rw [contextKept, ← snap]
    simp only [List.mapM_cons, List.mapM_nil, ctxRead, sizeRead]
    rfl
  exact piece.prim_step stopAt within commandRun active nextAt grows setup fetched
    (by have := readGrows.length_le; rw [point, rowWidth]; simp only; omega)
    (by rw [point])
    sourceAt (by
      have ctxSrc : FullBeam.Src.read s.frame.regs (.reg 2048) = some context := contextAt
      simp only [List.mapM_cons, List.mapM_nil, ctxSrc, sizeValue]
      rfl) sourceEval targetRead
    (by rw [sameModule]; exact eval) observe processes saved registers sized handlers
    (snapshot_write (piece.snapshot.trans contextKept.symm) notSnapshot
      (by have := piece.context_old; omega)) (by rw [width] at *; exact lastPc)

/-- `prim0` appends its effect row to the active row and changes nothing else. -/
theorem prim0_shape {state after : FnLift} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {current : U32} {row : ssa.SsaBlock} {fail : Option ssa.BlockId}
    (run : FnLift.prim0 state op args fail = ok after)
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ nextRow : ssa.SsaBlock, after.cur = some current ∧ after.blocks.val[current.val]? = some nextRow ∧
      nextRow.instrs.val = row.instrs.val ++ [.Prim (alloc.vec.Vec.new ssa.ValId) op args fail] ∧
      after = { state with blocks := after.blocks } := by
  unfold FnLift.prim0 at run
  simp only [ssa.lift.effect_primitive, bind_ok] at run
  obtain ⟨afterEq, blocks⟩ := LiftLiteral.emit_fields run
  rw [active] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  rw [rowAt] at found
  obtain rfl := Option.some.inj found
  have inside := (List.getElem?_eq_some_iff.mp rowAt).1
  exact ⟨{ row with instrs }, by rw [afterEq]; exact active, by rw [updated]; simp [inside], appended, afterEq⟩

open BeamcProofs.Top.LiftReadPrefix in
/-- **A read, then an effect primitive on the context and the read value** (`skip`). As
`read_prim_row`, with no result and the extended `bsSkipInteger` row. -/
theorem MatchPiecePlacement.read_skip_row {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg : beam.BeamArg} {v : ssa.ValId} {readState next : FnLift} {sizeFlag : U32}
    (readRun : FnLift.read piece.state piece.site.lifted.input arg piece.site.bytecode = ok (.Ok v, readState))
    (primRun : FnLift.prim0 readState (.BsSkip .Integer 1#u32 sizeFlag) (LiftLiteral.twoValues piece.context v)
      none = ok next)
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val)
    {src : FullBeam.Src} {x : FullVal}
    (decoded : piece.site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange piece.state arg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: piece.site.lifted.emitted.new_lits.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      piece.site.fn.val_types.val[id.val]? = some ty)
    (valuesFit : readState.val_types.val.length < 2 ^ 32) :
    ∃ (ready : State World) (events : Trace) (readRow nextRow : ssa.SsaBlock),
      LiftBranchTrace.Prefix runtime program t ready events ∧ RowReadDone piece.toRowSite readState readRow ready ∧
      (CoreToFullSsa.operand piece.site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows piece.site.entry.params.val piece.state readState v t ready ∧
      next.cur = some piece.current ∧ next.blocks.val[piece.current.val]? = some nextRow ∧
      nextRow.instrs.val.length = readRow.instrs.val.length + 1 ∧
      piece.prefixRow.instrs.val <+: nextRow.instrs.val ∧
      program.fetch ready.frame.point = some (.primitive (.bsSkipInteger 1)
        [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
          CoreToFullSsa.operand piece.site.entry.params.val v] [] none) ∧
      next = { readState with blocks := next.blocks } := by
  have mono := read_mono readRun piece.active
  obtain ⟨readRow, rowAt, readGrows⟩ := mono.row _ piece.prefixAt
  have activeRead : readState.cur = some piece.current := mono.fields.2.2.1.trans piece.active
  obtain ⟨nextRow, active, nextAt, body, nextEq⟩ := prim0_shape primRun activeRead rowAt
  have readLater : readRow.instrs.val <+: piece.original.instrs.val := by
    have whole := later nextRow nextAt
    rw [body] at whole
    exact (List.prefix_append _ _).trans whole
  obtain ⟨ready, prefixRun, done, operandRead, kept⟩ := read_step_row (World := World) (runtime := runtime)
    piece.toRowSite projected unique fits (RowReadDone.start piece.toRowSite) readRun decoded value inRange linked
    litsKept rowAt readLater typesKept piece.site.lifted.fits.2
    (show piece.state.val_types.val.length < 2 ^ 32 by
      have := (read_mono readRun piece.active).types.length_le
      have := valuesFit
      omega)
  have inOriginal : piece.original.instrs.val[piece.prefixRow.instrs.val.length +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length)]? =
      some (.Prim (alloc.vec.Vec.new ssa.ValId) (.BsSkip .Integer 1#u32 sizeFlag)
        (LiftLiteral.twoValues piece.context v) none) := by
    have longer := readGrows.length_le
    obtain ⟨suffix, whole⟩ := later nextRow nextAt
    rw [show piece.prefixRow.instrs.val.length + (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) =
      readRow.instrs.val.length by omega, ← whole, body, List.append_assoc,
      List.getElem?_append_right (by omega)]
    simp
  obtain ⟨actual, lowered, fetched⟩ := piece.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique piece.site.linked) fits inOriginal rfl
  obtain rfl := skip_integer_lowered lowered
  refine ⟨ready, [], readRow, nextRow, prefixRun, done, operandRead, kept, active,
    nextAt, by rw [body]; simp, readGrows.trans (by rw [body]; exact List.prefix_append _ _), ?_, nextEq⟩
  have twoVal : (LiftLiteral.twoValues piece.context v).val = [piece.context, v] := by
    simp [LiftLiteral.twoValues, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  rw [point]
  simpa [twoVal] using fetched

open BeamcProofs.Top.LiftReadPrefix in
/-- **A `skip` piece step.** The lifter reads the size operand and emits `BsSkip Integer 1` on the
context and the size; the target runs the read's silent prefix and the extended `bsSkipInteger 1`
row; the source runs `bs_skip 1`. Nothing is written. As `binary_step`; the evaluation agreement is
C3's `bsSkipInteger_eval`. -/
theorem MatchPiecePlacement.skip_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    (empty : piece.state.hstack.val = [])
    {i : U32} {sizeArg : beam.BeamArg}
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "skip")
    (sizeAt : piece.commands.val[piece.cursor.val + 1]? = some sizeArg)
    {src : FullBeam.Src} {x context : FullVal} {left : Trace} {beamProcess : Process World}
    (decoded : piece.site.context.src sizeArg = some src) (sizeValue : src.read s.frame.regs = some x)
    (contextAt : s.frame.regs 2048 = some context)
    (inRange : ArgInRange piece.state sizeArg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (kept : ∀ {v : ssa.ValId} {st : FnLift},
      FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v, st) →
      st.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st.val_types.val.length < 2 ^ 32 ∧
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st.val_types.val[id.val]? = some ty →
        piece.site.fn.val_types.val[id.val]? = some ty)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec (.bsSkip 1) [.reg 2048, src] [] none)))
    (sourceEval : Prim.eval runtime s.currentModule s.process (.bsSkip 1) [context, x] = .values [] beamProcess left)
    (budgets : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      piece.cursor.val + 2 < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  obtain ⟨size, afterRead, afterExc, exc, sizeFlag, readRun, excRun, _, primRun, width⟩ :=
    LiftLiteral.skip_parts tagAt named sizeAt commandRun
  obtain ⟨rfl, rfl⟩ := LiftLiteral.exc_edge_none
    (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
  obtain ⟨litsKept, valuesFit, typesKept⟩ := kept readRun
  have later : ∀ row, next.blocks.val[piece.current.val]? = some row →
      row.instrs.val <+: piece.original.instrs.val := by
    intro row rowAt
    obtain ⟨k'', next', after, r, k, commandRun', rest, _, dispatch⟩ := piece.next_command stopAt within
    rw [commandRun] at commandRun'
    obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
    obtain ⟨index, _, emission⟩ :=
      piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
    obtain ⟨mid, midAt, _, rowMid⟩ := rest.grows.rows.1 _ _ rowAt
    obtain ⟨final, finalAt, _, midFinal⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ midAt
    obtain rfl := Option.some.inj (piece.originalAt.symm.trans finalAt)
    exact rowMid.trans midFinal
  obtain ⟨ready, events, readRow, nextRow, setup, done, sizeRead, readKept, active, nextAt, rowWidth, grows, fetched,
      nextEq⟩ :=
    piece.read_skip_row (runtime := runtime) projected unique fits readRun primRun later decoded sizeValue
      inRange linked litsKept typesKept valuesFit
  have contextKept := readKept.kept _ piece.context_old
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have readGrows : piece.prefixRow.instrs.val <+: readRow.instrs.val := done.grows
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  have modules : s.currentModule = t.currentModule := piece.same_module
  obtain ⟨ssaProcess, right, eval, observe, processes⟩ :=
    prim_eval_reds runtime _ budgets sourceEval ready.process setup.process
  rw [modules, ← LiftBinaryEvalAgree.bsSkipInteger_eval] at eval
  obtain ⟨registers, sized, handlers⟩ := piece.effect_relations done nextEq
  have snap := piece.snapshot
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
      CoreToFullSsa.operand piece.site.entry.params.val size].mapM (FullSsa.Operand.read ready.frame.regs) =
      some [context, x] := by
    have ctxRead : (CoreToFullSsa.operand piece.site.entry.params.val piece.context).read ready.frame.regs =
        some context := by
      have snap' := snap
      rw [contextAt] at snap'
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at sizeRead ⊢
      rw [contextKept, ← snap']
    simp only [List.mapM_cons, List.mapM_nil, ctxRead, sizeRead]
    rfl
  exact piece.effect_step stopAt within commandRun active nextAt grows setup fetched (.extended _ _ _ _)
    (by have := readGrows.length_le; rw [point, rowWidth]; simp only; omega)
    (by rw [point])
    sourceAt (by
      have ctxSrc : FullBeam.Src.read s.frame.regs (.reg 2048) = some context := contextAt
      simp only [List.mapM_cons, List.mapM_nil, ctxSrc, sizeValue]
      rfl) sourceEval targetRead
    (by rw [sameModule]; exact eval) observe processes saved registers sized handlers
    (by rw [snap, contextKept]) (by rw [width] at *; exact lastPc)

open BeamcProofs.Top.LiftReadPrefix in
/-- **A failing `skip`, with no handler.** As `read_prim_fail`, on the extended `bsSkipInteger 1`
row, which fails as the source's `bs_skip 1` (`bsSkipInteger_eval`). -/
theorem MatchPiecePlacement.read_skip_fail {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (empty : piece.state.hstack.val = [])
    {arg : beam.BeamArg} {v : ssa.ValId} {readState next : FnLift} {sizeFlag : U32}
    (readRun : FnLift.read piece.state piece.site.lifted.input arg piece.site.bytecode = ok (.Ok v, readState))
    (primRun : FnLift.prim0 readState (.BsSkip .Integer 1#u32 sizeFlag) (LiftLiteral.twoValues piece.context v)
      none = ok next)
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val)
    {src : FullBeam.Src} {x context : FullVal} {exc : Exception} {beamProcess : Process World} {left : Trace}
    (decoded : piece.site.context.src arg = some src) (sizeValue : src.read s.frame.regs = some x)
    (contextAt : s.frame.regs 2048 = some context)
    (inRange : ArgInRange piece.state arg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: piece.site.lifted.emitted.new_lits.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      piece.site.fn.val_types.val[id.val]? = some ty)
    (valuesFit : readState.val_types.val.length < 2 ^ 32)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec (.bsSkip 1) [.reg 2048, src] [] none)))
    (sourceEval : Prim.eval runtime s.currentModule s.process (.bsSkip 1) [context, x] = .failed exc beamProcess left)
    (budgets : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨ready, events, readRow, nextRow, setup, done, sizeRead, readKept, active, nextAt, rowWidth, grows, fetched,
      nextEq⟩ :=
    piece.read_skip_row (runtime := runtime) projected unique fits readRun primRun later decoded sizeValue
      inRange linked litsKept typesKept valuesFit
  have contextKept := readKept.kept _ piece.context_old
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  have modules : s.currentModule = t.currentModule := piece.same_module
  obtain ⟨ssaProcess, eval, processes⟩ :=
    prim_eval_reds_failed runtime _ budgets sourceEval ready.process setup.process
  rw [modules, ← sameModule, ← LiftBinaryEvalAgree.bsSkipInteger_eval] at eval
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
      CoreToFullSsa.operand piece.site.entry.params.val v].mapM (FullSsa.Operand.read ready.frame.regs) =
      some [context, x] := by
    have ctxRead : (CoreToFullSsa.operand piece.site.entry.params.val piece.context).read ready.frame.regs =
        some context := by
      have snap := piece.snapshot
      rw [contextAt] at snap
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at sizeRead ⊢
      rw [contextKept, ← snap]
    simp only [List.mapM_cons, List.mapM_nil, ctxRead, sizeRead]
    rfl
  have sourceRead : [FullBeam.Src.reg 2048, src].mapM (FullBeam.Src.read s.frame.regs) = some [context, x] := by
    have ctxSrc : FullBeam.Src.read s.frame.regs (.reg 2048) = some context := contextAt
    simp only [List.mapM_cons, List.mapM_nil, ctxSrc, sizeValue]
    rfl
  exact failed_saved_raise sourceAt sourceRead sourceEval setup fetched (.extended _ _ _ _) targetRead eval rfl
    processes (piece.source_clear empty) piece.handlers.2.1 saved

end BeamcProofs.Sim.BeamToSsa.LiftMixed
