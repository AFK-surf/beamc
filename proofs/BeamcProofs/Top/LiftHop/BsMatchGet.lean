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
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

/-- A binary read row lowers to the reference `bsGetBinary` primitive. -/
theorem get_binary_lowered {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Binary unit flags) args none)
      (CoreToFullSsa.programLink core) = some body) :
    body = .reference (.prim ⟨.bsGetBinary unit.val, args.val.map (CoreToFullSsa.operand entry),
      dsts.val.map (CoreToFullSsa.slot entry), none⟩) := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

/-- An integer read row lowers to the reference `bsGetInteger` primitive with the flags' byte
order and signedness. -/
theorem get_integer_lowered {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Integer unit flags) args none)
      (CoreToFullSsa.programLink core) = some body) :
    body = .reference (.prim ⟨.bsGetInteger unit.val (CoreToFullSsa.flagEndian flags) (flags.val.testBit 2),
      args.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry), none⟩) := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

/-- An integer skip row lowers to the extended `bsSkipInteger` primitive. -/
theorem skip_integer_lowered {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry
      (.Prim (alloc.vec.Vec.new ssa.ValId) (.BsSkip .Integer unit flags) args none)
      (CoreToFullSsa.programLink core) = some body) :
    body = .primitive (.bsSkipInteger unit.val) (args.val.map (CoreToFullSsa.operand entry)) [] none := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

open BeamcProofs.Top.LiftReadPrefix in
/-- **A read, then a result primitive on the context and the read value, then a write.** The
target runs the read's silent prefix to `ready`, where it fetches the primitive's reference row;
the lifter's row after the write is the read's row and that primitive. -/
theorem MatchPiecePlacement.read_prim_row {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg dstArg : beam.BeamArg} {v dst : ssa.ValId} {readState afterPrim next : FnLift}
    {op : ssa.PrimOp} {refOp : Prim}
    (shape : ∀ (dsts args : alloc.vec.Vec ssa.ValId) (body : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val
        (.Prim dsts op args none) (CoreToFullSsa.programLink core) = some body →
      body = .reference (.prim ⟨refOp, args.val.map (CoreToFullSsa.operand piece.site.entry.params.val),
        dsts.val.map (CoreToFullSsa.slot piece.site.entry.params.val), none⟩))
    (readRun : FnLift.read piece.state piece.site.lifted.input arg piece.site.bytecode = ok (.Ok v, readState))
    (primRun : FnLift.prim1 readState op (LiftLiteral.twoValues piece.context v) .Term none = ok (dst, afterPrim))
    (writeRun : FnLift.write afterPrim piece.site.lifted.input dstArg dst piece.site.bytecode = ok (.Ok (), next))
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val)
    {src : FullBeam.Src} {x : FullVal}
    (decoded : piece.site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange piece.state arg) (below : RegistersBelow piece.state)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: piece.site.lifted.emitted.new_lits.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      piece.site.fn.val_types.val[id.val]? = some ty)
    (leaves : PushedLeavesLinked core piece.state.lit_base piece.site.lifted.emitted) (encodings : LeafEncodings)
    (litsFit : piece.site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (valuesFit : readState.val_types.val.length < 2 ^ 32) :
    ∃ (ready : State World) (events : Trace) (readRow nextRow : ssa.SsaBlock),
      LiftBranchTrace.Prefix runtime program t ready events ∧ ReadDone piece.toRowSite readState readRow ready ∧
      (CoreToFullSsa.operand piece.site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows piece.site.entry.params.val piece.state readState v t ready ∧
      next.cur = some piece.current ∧ next.blocks.val[piece.current.val]? = some nextRow ∧
      nextRow.instrs.val.length = readRow.instrs.val.length + 1 ∧
      piece.prefixRow.instrs.val <+: nextRow.instrs.val ∧
      program.fetch ready.frame.point = some (.reference (.prim ⟨refOp,
        [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
          CoreToFullSsa.operand piece.site.entry.params.val v],
        [CoreToFullSsa.slot piece.site.entry.params.val dst], none⟩)) := by
  have mono := read_mono readRun piece.active
  obtain ⟨readRow, rowAt, readGrows⟩ := mono.row _ piece.prefixAt
  have activeRead : readState.cur = some piece.current := mono.fields.2.2.1.trans piece.active
  obtain ⟨nextRow, dsts, afterEq, _, _, primRowAt, dstsVal, body⟩ :=
    prim1_shape primRun valuesFit activeRead rowAt
  obtain ⟨sameBlocks, sameCur⟩ := write_fields writeRun
  have activeAfter : afterPrim.cur = some piece.current := by rw [afterEq]; exact activeRead
  have nextAt : next.blocks.val[piece.current.val]? = some nextRow := by rw [sameBlocks]; exact primRowAt
  have readLater : readRow.instrs.val <+: piece.original.instrs.val := by
    have whole := later nextRow nextAt
    rw [body] at whole
    exact (List.prefix_append _ _).trans whole
  obtain ⟨ready, events, prefixRun, done, operandRead, kept⟩ := read_prefix (World := World) (runtime := runtime)
    piece.toRowSite projected unique fits readRun decoded value inRange below linked litsKept rowAt readLater
    typesKept leaves encodings litsFit valuesFit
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
  refine ⟨ready, events, readRow, nextRow, prefixRun, done, operandRead, kept, by rw [sameCur]; exact activeAfter,
    nextAt, by rw [body]; simp, readGrows.trans (by rw [body]; exact List.prefix_append _ _), ?_⟩
  have twoVal : (LiftLiteral.twoValues piece.context v).val = [piece.context, v] := by
    simp [LiftLiteral.twoValues, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  rw [point]
  simpa [dstsVal, twoVal] using fetched

open BeamcProofs.Top.LiftReadPrefix in
/-- **A `binary` piece step.** The lifter reads the size operand, emits `BsGet Binary` on the
context and the size and binds the destination; the target runs the read's silent prefix and the
reference `bsGetBinary` row; the source runs `bs_get_binary`. Open premises: the read's widths and
kept tables (F-A, as `matchPiece_start`), the evaluation agreement (C3), and the register and handler
relations after the write. -/
theorem MatchPiecePlacement.binary_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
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
    (inRange : ArgInRange piece.state sizeArg) (below : RegistersBelow piece.state)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (leaves : PushedLeavesLinked core piece.state.lit_base piece.site.lifted.emitted) (encodings : LeafEncodings)
    (litsFit : piece.site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (kept : ∀ {v : ssa.ValId} {st : FnLift},
      FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v, st) →
      st.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st.val_types.val.length < 2 ^ 32 ∧
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st.val_types.val[id.val]? = some ty →
        piece.site.fn.val_types.val[id.val]? = some ty)
    (contextOld : piece.context.val < piece.state.val_types.val.length)
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (.bsGetBinary (UScalar.cast .U32 u).val) [.reg 2048, src] [d] none)))
    (sourceEval : Prim.eval runtime s.currentModule s.process (.bsGetBinary (UScalar.cast .U32 u).val)
      [context, x] = .values [value] beamProcess left)
    (targetEval : ∀ p : Process World, p = { t.process with reds := p.reds } →
      ∃ ssaProcess right, Prim.eval runtime t.currentModule p (.bsGetBinary (UScalar.cast .U32 u).val)
        [context, x] = .values [value] ssaProcess right ∧
        eraseRuntimeEvents left = eraseRuntimeEvents right ∧
        { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (agreeAfter : ∀ (next : FnLift) (dst : ssa.ValId) (ready : State World),
      LiftFrame.RegistersAgree next piece.site.entry.params.val (s.frame.regs.write d value)
        (ready.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val dst) value) ∧
      LiftFrame.RegistersSized next ∧
      FrameHandlersAgree piece.site.context next (s.advance.withRegs (s.frame.regs.write d value)).frame
        (ready.advance.withRegs (ready.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val dst)
          value)).frame)
    (snapshotAfter : ∀ (dst : ssa.ValId) (ready : State World),
      ready.frame.regs (CoreToFullSsa.slot piece.site.entry.params.val piece.context) =
        t.frame.regs (CoreToFullSsa.slot piece.site.entry.params.val piece.context) →
      (s.frame.regs.write d value) 2048 =
        (ready.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val dst) value)
          (CoreToFullSsa.slot piece.site.entry.params.val piece.context))
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      piece.cursor.val + 6 < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  obtain ⟨flags, sizeFlag, size, dst, afterRead, afterPrim, _, _, readRun, primRun, writeRun, width⟩ :=
    LiftLiteral.binary_parts tagAt named flagsAt sizeAt unitAt dstAt commandRun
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
  obtain ⟨ready, events, readRow, nextRow, setup, done, sizeRead, readKept, active, nextAt, rowWidth, grows, fetched⟩ :=
    piece.read_prim_row (runtime := runtime) projected unique fits
      (fun _ _ _ lowered => get_binary_lowered lowered) readRun primRun writeRun later decoded sizeValue
      inRange below linked litsKept typesKept leaves encodings litsFit valuesFit
  have contextKept := readKept.kept _ contextOld
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have readGrows : piece.prefixRow.instrs.val <+: readRow.instrs.val := done.grows
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  obtain ⟨ssaProcess, right, eval, observe, processes⟩ := targetEval ready.process setup.process
  obtain ⟨registers, sized, handlers⟩ := agreeAfter next dst ready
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
    (snapshotAfter dst ready contextKept) (by rw [width] at *; exact lastPc)

open BeamcProofs.Top.LiftReadPrefix in
/-- **An `integer` piece step.** As `binary_step`, with the reference `bsGetInteger` row whose byte
order and signedness come from the lifter's flag word; the source's integer read is stated on that
word (its decoder `bitsFlags` gives the same order, C3's `flagEndian_eq`). Open premises: the read's widths and
kept tables (F-A, as `matchPiece_start`), the evaluation agreement (C3), and the register and handler
relations after the write. -/
theorem MatchPiecePlacement.integer_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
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
    (inRange : ArgInRange piece.state sizeArg) (below : RegistersBelow piece.state)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (leaves : PushedLeavesLinked core piece.state.lit_base piece.site.lifted.emitted) (encodings : LeafEncodings)
    (litsFit : piece.site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (kept : ∀ {v : ssa.ValId} {st : FnLift},
      FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v, st) →
      st.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st.val_types.val.length < 2 ^ 32 ∧
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st.val_types.val[id.val]? = some ty →
        piece.site.fn.val_types.val[id.val]? = some ty)
    (contextOld : piece.context.val < piece.state.val_types.val.length)
    (sourceAt : ∀ flags sizeFlag : U32, FnLift.bs_flags piece.state piece.site.lifted.input flagsArg = ok flags →
      FnLift.bs_default_size_flag piece.state piece.site.lifted.input sizeArg = ok sizeFlag →
      source.fetch s.frame.point = some (.reference (.exec (.bsGetInteger (UScalar.cast .U32 u).val (CoreToFullSsa.flagEndian (flags ||| sizeFlag))
        ((flags ||| sizeFlag).val.testBit 2)) [.reg 2048, src] [d] none)) ∧
      Prim.eval runtime s.currentModule s.process (.bsGetInteger (UScalar.cast .U32 u).val (CoreToFullSsa.flagEndian (flags ||| sizeFlag))
        ((flags ||| sizeFlag).val.testBit 2)) [context, x] = .values [value] beamProcess left)
    (targetEval : ∀ flags sizeFlag : U32, ∀ p : Process World, p = { t.process with reds := p.reds } →
      ∃ ssaProcess right, Prim.eval runtime t.currentModule p (.bsGetInteger (UScalar.cast .U32 u).val (CoreToFullSsa.flagEndian (flags ||| sizeFlag))
        ((flags ||| sizeFlag).val.testBit 2))
        [context, x] = .values [value] ssaProcess right ∧
        eraseRuntimeEvents left = eraseRuntimeEvents right ∧
        { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (agreeAfter : ∀ (next : FnLift) (dst : ssa.ValId) (ready : State World),
      LiftFrame.RegistersAgree next piece.site.entry.params.val (s.frame.regs.write d value)
        (ready.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val dst) value) ∧
      LiftFrame.RegistersSized next ∧
      FrameHandlersAgree piece.site.context next (s.advance.withRegs (s.frame.regs.write d value)).frame
        (ready.advance.withRegs (ready.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val dst)
          value)).frame)
    (snapshotAfter : ∀ (dst : ssa.ValId) (ready : State World),
      ready.frame.regs (CoreToFullSsa.slot piece.site.entry.params.val piece.context) =
        t.frame.regs (CoreToFullSsa.slot piece.site.entry.params.val piece.context) →
      (s.frame.regs.write d value) 2048 =
        (ready.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val dst) value)
          (CoreToFullSsa.slot piece.site.entry.params.val piece.context))
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      piece.cursor.val + 6 < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  obtain ⟨flags, sizeFlag, size, dst, afterRead, afterPrim, flagsRun, sizeFlagRun, readRun, primRun, writeRun, width⟩ :=
    LiftLiteral.integer_parts tagAt named flagsAt sizeAt unitAt dstAt commandRun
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
  obtain ⟨ready, events, readRow, nextRow, setup, done, sizeRead, readKept, active, nextAt, rowWidth, grows, fetched⟩ :=
    piece.read_prim_row (runtime := runtime) projected unique fits
      (fun _ _ _ lowered => get_integer_lowered lowered) readRun primRun writeRun later decoded sizeValue
      inRange below linked litsKept typesKept leaves encodings litsFit valuesFit
  have contextKept := readKept.kept _ contextOld
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have readGrows : piece.prefixRow.instrs.val <+: readRow.instrs.val := done.grows
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  obtain ⟨sourceAt, sourceEval⟩ := sourceAt flags sizeFlag flagsRun sizeFlagRun
  obtain ⟨ssaProcess, right, eval, observe, processes⟩ := targetEval flags sizeFlag ready.process setup.process
  obtain ⟨registers, sized, handlers⟩ := agreeAfter next dst ready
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
    (snapshotAfter dst ready contextKept) (by rw [width] at *; exact lastPc)

/-- `prim0` appends its effect row to the active row and changes nothing else. -/
theorem prim0_shape {state after : FnLift} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {current : U32} {row : ssa.SsaBlock}
    (run : FnLift.prim0 state op args none = ok after)
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ nextRow : ssa.SsaBlock, after.cur = some current ∧ after.blocks.val[current.val]? = some nextRow ∧
      nextRow.instrs.val = row.instrs.val ++ [.Prim (alloc.vec.Vec.new ssa.ValId) op args none] := by
  unfold FnLift.prim0 at run
  simp only [ssa.lift.effect_primitive, bind_ok] at run
  obtain ⟨afterEq, blocks⟩ := LiftLiteral.emit_fields run
  rw [active] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  rw [rowAt] at found
  obtain rfl := Option.some.inj found
  have inside := (List.getElem?_eq_some_iff.mp rowAt).1
  refine ⟨{ row with instrs }, by rw [afterEq]; exact active, by rw [updated]; simp [inside], appended⟩

open BeamcProofs.Top.LiftReadPrefix in
/-- **A read, then an effect primitive on the context and the read value** (`skip`). As
`read_prim_row`, with no result and the extended `bsSkipInteger` row. -/
theorem MatchPiecePlacement.read_skip_row {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg : beam.BeamArg} {v : ssa.ValId} {readState next : FnLift} {sizeFlag : U32}
    (readRun : FnLift.read piece.state piece.site.lifted.input arg piece.site.bytecode = ok (.Ok v, readState))
    (primRun : FnLift.prim0 readState (.BsSkip .Integer 1#u32 sizeFlag) (LiftLiteral.twoValues piece.context v)
      none = ok next)
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val)
    {src : FullBeam.Src} {x : FullVal}
    (decoded : piece.site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange piece.state arg) (below : RegistersBelow piece.state)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: piece.site.lifted.emitted.new_lits.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      piece.site.fn.val_types.val[id.val]? = some ty)
    (leaves : PushedLeavesLinked core piece.state.lit_base piece.site.lifted.emitted) (encodings : LeafEncodings)
    (litsFit : piece.site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (valuesFit : readState.val_types.val.length < 2 ^ 32) :
    ∃ (ready : State World) (events : Trace) (readRow nextRow : ssa.SsaBlock),
      LiftBranchTrace.Prefix runtime program t ready events ∧ ReadDone piece.toRowSite readState readRow ready ∧
      (CoreToFullSsa.operand piece.site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows piece.site.entry.params.val piece.state readState v t ready ∧
      next.cur = some piece.current ∧ next.blocks.val[piece.current.val]? = some nextRow ∧
      nextRow.instrs.val.length = readRow.instrs.val.length + 1 ∧
      piece.prefixRow.instrs.val <+: nextRow.instrs.val ∧
      program.fetch ready.frame.point = some (.primitive (.bsSkipInteger 1)
        [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
          CoreToFullSsa.operand piece.site.entry.params.val v] [] none) := by
  have mono := read_mono readRun piece.active
  obtain ⟨readRow, rowAt, readGrows⟩ := mono.row _ piece.prefixAt
  have activeRead : readState.cur = some piece.current := mono.fields.2.2.1.trans piece.active
  obtain ⟨nextRow, active, nextAt, body⟩ := prim0_shape primRun activeRead rowAt
  have readLater : readRow.instrs.val <+: piece.original.instrs.val := by
    have whole := later nextRow nextAt
    rw [body] at whole
    exact (List.prefix_append _ _).trans whole
  obtain ⟨ready, events, prefixRun, done, operandRead, kept⟩ := read_prefix (World := World) (runtime := runtime)
    piece.toRowSite projected unique fits readRun decoded value inRange below linked litsKept rowAt readLater
    typesKept leaves encodings litsFit valuesFit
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
  refine ⟨ready, events, readRow, nextRow, prefixRun, done, operandRead, kept, active,
    nextAt, by rw [body]; simp, readGrows.trans (by rw [body]; exact List.prefix_append _ _), ?_⟩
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
row; the source runs `bs_skip 1`. Nothing is written. Open premises as `binary_step`; the evaluation
agreement is C3's `bsSkipInteger_eval`. -/
theorem MatchPiecePlacement.skip_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    {i : U32} {sizeArg : beam.BeamArg}
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "skip")
    (sizeAt : piece.commands.val[piece.cursor.val + 1]? = some sizeArg)
    {src : FullBeam.Src} {x context : FullVal} {left : Trace} {beamProcess : Process World}
    (decoded : piece.site.context.src sizeArg = some src) (sizeValue : src.read s.frame.regs = some x)
    (contextAt : s.frame.regs 2048 = some context)
    (inRange : ArgInRange piece.state sizeArg) (below : RegistersBelow piece.state)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (leaves : PushedLeavesLinked core piece.state.lit_base piece.site.lifted.emitted) (encodings : LeafEncodings)
    (litsFit : piece.site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (kept : ∀ {v : ssa.ValId} {st : FnLift},
      FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v, st) →
      st.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st.val_types.val.length < 2 ^ 32 ∧
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st.val_types.val[id.val]? = some ty →
        piece.site.fn.val_types.val[id.val]? = some ty)
    (contextOld : piece.context.val < piece.state.val_types.val.length)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec (.bsSkip 1) [.reg 2048, src] [] none)))
    (sourceEval : Prim.eval runtime s.currentModule s.process (.bsSkip 1) [context, x] = .values [] beamProcess left)
    (targetEval : ∀ p : Process World, p = { t.process with reds := p.reds } →
      ∃ ssaProcess right, LiftSsaExt.Primitive.eval runtime t.currentModule p (.bsSkipInteger 1)
        [context, x] = .values [] ssaProcess right ∧
        eraseRuntimeEvents left = eraseRuntimeEvents right ∧
        { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (agreeAfter : ∀ (next : FnLift) (ready : State World),
      LiftFrame.RegistersAgree next piece.site.entry.params.val s.frame.regs ready.frame.regs ∧
      LiftFrame.RegistersSized next ∧
      FrameHandlersAgree piece.site.context next (s.advance.withRegs s.frame.regs).frame
        (ready.advance.withRegs ready.frame.regs).frame)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      piece.cursor.val + 2 < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  obtain ⟨size, afterRead, sizeFlag, readRun, _, primRun, width⟩ :=
    LiftLiteral.skip_parts tagAt named sizeAt commandRun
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
  obtain ⟨ready, events, readRow, nextRow, setup, done, sizeRead, readKept, active, nextAt, rowWidth, grows, fetched⟩ :=
    piece.read_skip_row (runtime := runtime) projected unique fits readRun primRun later decoded sizeValue
      inRange below linked litsKept typesKept leaves encodings litsFit valuesFit
  have contextKept := readKept.kept _ contextOld
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have readGrows : piece.prefixRow.instrs.val <+: readRow.instrs.val := done.grows
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  obtain ⟨ssaProcess, right, eval, observe, processes⟩ := targetEval ready.process setup.process
  obtain ⟨registers, sized, handlers⟩ := agreeAfter next ready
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

end BeamcProofs.Sim.BeamToSsa.LiftMixed
