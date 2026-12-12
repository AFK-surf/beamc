import BeamcProofs.Top.LiftHop.BsMatchCommand

/-!
G4-bsmatch: the target side of a `get_tail` piece. The lifter appends one `BsGetTail` row on the
context to the piece's row and binds the destination register to its result; that row is fetched
at the piece's target point as the reference primitive `bsGetTail`.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open LiftLiteral (oneValue)
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

/-- A register write only rebinds a register. -/
theorem write_fields {state next : FnLift} {input : LiftInput} {a : beam.BeamArg} {v : ssa.ValId}
    {idx : Usize} (run : FnLift.write state input a v idx = ok (.Ok (), next)) :
    next.blocks = state.blocks ∧ next.cur = state.cur := by
  unfold FnLift.write at run
  obtain ⟨o, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain ⟨_, _, bad⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  | some r =>
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl⟩

/-- A result primitive with no fail edge lowers to the reference primitive row. -/
theorem tail_row_lowered {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId} :
    program.lowerInstr (.ofProgram core) f base entry (.Prim dsts .BsGetTail args none)
        (CoreToFullSsa.programLink core) =
      some (.reference (.prim ⟨.bsGetTail, args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), none⟩)) :=
  LiftSsaExt.Program.lower_reference rfl rfl

/-- **The `get_tail` row of a piece.** The command under the cursor is `get_tail`: the lifter's
state after it keeps the piece's row active, that row is the piece's prefix and one `BsGetTail`
row on the context, and the target fetches that row at the piece's point. -/
theorem MatchPiecePlacement.tail_row {core : ssa.SsaProgram} {s t : Frame}
    (piece : MatchPiecePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {k' : Usize} {next : FnLift} {i : U32} {dstArg : beam.BeamArg}
    (step : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "get_tail")
    (dstAt : piece.commands.val[piece.cursor.val + 3]? = some dstArg)
    (typesFit : piece.state.val_types.val.length < 2 ^ 32)
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val) :
    ∃ (dst : ssa.ValId) (afterPrim : FnLift) (nextRow : ssa.SsaBlock),
      FnLift.write afterPrim piece.site.lifted.input dstArg dst piece.site.bytecode = ok (.Ok (), next) ∧
      afterPrim = { piece.state with val_types := afterPrim.val_types, blocks := afterPrim.blocks } ∧
      dst.val = piece.state.val_types.val.length ∧
      next.cur = some piece.current ∧ next.blocks.val[piece.current.val]? = some nextRow ∧
      nextRow.instrs.val.length = piece.prefixRow.instrs.val.length + 1 ∧
      piece.prefixRow.instrs.val <+: nextRow.instrs.val ∧
      program.fetch t.point = some (.reference (.prim ⟨.bsGetTail,
        [CoreToFullSsa.operand piece.site.entry.params.val piece.context],
        [CoreToFullSsa.slot piece.site.entry.params.val dst], none⟩)) ∧
      k'.val = piece.cursor.val + 4 := by
  obtain ⟨dst, afterPrim, primRun, writeRun, width⟩ := LiftLiteral.tail_parts tagAt named dstAt step
  obtain ⟨nextRow, dsts, afterEq, _, number, rowAt, dstsVal, body⟩ :=
    prim1_shape primRun typesFit piece.active piece.prefixAt
  obtain ⟨sameBlocks, sameCur⟩ := write_fields writeRun
  have activeAfter : afterPrim.cur = some piece.current := by rw [afterEq]; exact piece.active
  have nextAt : next.blocks.val[piece.current.val]? = some nextRow := by rw [sameBlocks]; exact rowAt
  have inOriginal : piece.original.instrs.val[piece.prefixRow.instrs.val.length + 0]? =
      some (.Prim dsts .BsGetTail (oneValue piece.context) none) := by
    obtain ⟨suffix, whole⟩ := later nextRow nextAt
    rw [← whole, body, Nat.add_zero, List.append_assoc, List.getElem?_append_right (by omega)]
    simp
  obtain ⟨actual, lowered, fetched⟩ := piece.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique piece.site.linked) fits inOriginal rfl
  rw [tail_row_lowered] at lowered
  obtain rfl := Option.some.inj lowered
  refine ⟨dst, afterPrim, nextRow, writeRun, afterEq, number, by rw [sameCur]; exact activeAfter, nextAt,
    by rw [body]; simp, by rw [body]; exact List.prefix_append _ _, ?_, width⟩
  have oneVal : (oneValue piece.context).val = [piece.context] := by
    simp [oneValue, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  simpa [dstsVal, oneVal] using fetched

/-- An empty silent prefix. -/
theorem prefix_refl {World : Type} (runtime : Runtime World) (program : LiftSsaExt.Program) (t : State World) :
    LiftBranchTrace.Prefix runtime program t t [] :=
  ⟨.refl _, rfl, rfl, by cases t.process; rfl, rfl, rfl⟩

/-- **A `get_tail` piece step.** The source runs `bs_get_tail` on the snapshot slot into `d`; the
target runs the piece's `BsGetTail` row. Both read the same context and return the same tail, and
the pair lands on the next piece (more commands) or on the next bytecode (`MatchPiecePlacement.finish`,
the last command). The evaluation agreement, the register and handler relations after the write
and the source fetch are the caller's (the family's decode bridge and C3's evaluation lemmas). -/
theorem MatchPiecePlacement.tail_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    {i : U32} {dstArg : beam.BeamArg} {d : Nat}
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "get_tail")
    (dstAt : piece.commands.val[piece.cursor.val + 3]? = some dstArg)
    (typesFit : piece.state.val_types.val.length < 2 ^ 32)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .bsGetTail [.reg 2048] [d])))
    {context value : FullVal} {left right : Trace} {beamProcess ssaProcess : Process World}
    (contextAt : s.frame.regs 2048 = some context)
    (sourceEval : Prim.eval runtime s.currentModule s.process .bsGetTail [context] =
      .values [value] beamProcess left)
    (targetEval : LiftSsaExt.Primitive.eval runtime t.currentModule t.process (.reference .bsGetTail) [context] =
      .values [value] ssaProcess right)
    (observe : eraseRuntimeEvents left = eraseRuntimeEvents right)
    (processes : { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    -- the relations after the write, for every lifter state the command can leave
    (agreeAfter : ∀ (next : FnLift) (dst : ssa.ValId),
      LiftFrame.RegistersAgree next piece.site.entry.params.val (s.frame.regs.write d value)
        (t.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val dst) value) ∧
      LiftFrame.RegistersSized next ∧
      FrameHandlersAgree piece.site.context next (s.advance.withRegs (s.frame.regs.write d value)).frame
        (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val dst) value)).frame)
    (snapshotAfter : ∀ dst : ssa.ValId, (s.frame.regs.write d value) 2048 =
      (t.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val dst) value)
        (CoreToFullSsa.slot piece.site.entry.params.val piece.context))
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      piece.cursor.val + 4 < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  intro tr s' step
  obtain ⟨k', next, after, r, k, commandRun, rest, past, dispatch⟩ := piece.next_command stopAt within
  have later : ∀ row, next.blocks.val[piece.current.val]? = some row →
      row.instrs.val <+: piece.original.instrs.val := by
    intro row rowAt
    obtain ⟨index, _, emission⟩ :=
      piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
    obtain ⟨mid, midAt, _, rowMid⟩ := rest.grows.rows.1 _ _ rowAt
    obtain ⟨final, finalAt, _, midFinal⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ midAt
    obtain rfl := Option.some.inj (piece.originalAt.symm.trans finalAt)
    exact rowMid.trans midFinal
  obtain ⟨dst, afterPrim, nextRow, _, _, _, active, nextAt, rowWidth, grows, fetched, cursorNext⟩ :=
    piece.tail_row projected unique fits commandRun tagAt named dstAt typesFit later
  obtain ⟨registers, sized, handlers⟩ := agreeAfter next dst
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context].mapM
      (FullSsa.Operand.read t.frame.regs) = some [context] := by
    have snap := piece.snapshot
    rw [contextAt] at snap
    simp [CoreToFullSsa.operand, FullSsa.Operand.read, ← snap]
  have destination :
      FrameSite core (s.advance.withRegs (s.frame.regs.write d value)).frame
        (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val dst) value)).frame ∨
      PendingPieces core (s.advance.withRegs (s.frame.regs.write d value)).frame
        (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val dst) value)).frame := by
    have targetPc : (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val dst)
        value)).frame.point =
        { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := by
      rw [rowWidth]
      simp [State.advance, State.atPc, State.withRegs]
    by_cases more : k'.val < piece.commands.val.length
    · right
      refine .matchPiece (piece.nextPiece commandRun more ?_ active nextAt grows (later _ nextAt) targetPc
        registers sized handlers (snapshotAfter dst))
      simp [State.advance, State.atPc, State.withRegs, piece.sourcePoint, Nat.add_assoc]
    · left
      cases rest with
      | cons inside _ _ => exact absurd inside more
      | nil =>
        have offsets : piece.site.context.offsets[piece.site.bytecode.val + 1]? =
            some (s.advance.withRegs (s.frame.regs.write d value)).frame.point.pc := by
          rcases lastPc with known | early
          · simpa [State.advance, State.atPc, State.withRegs] using known
          · omega
        obtain ⟨index, indexWidth, _⟩ :=
          piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
        have indexEq : index.val = piece.site.bytecode.val + 1 := by simpa using indexWidth
        exact ⟨piece.finish stopAt within dispatch (next := index) indexEq
          active nextAt grows (by rw [indexEq]; exact offsets)
          (by simp only [State.advance, State.atPc, State.withRegs, piece.sourcePoint]; exact piece.site.sourceMod)
          targetPc registers sized handlers⟩
  exact piece_values_step sourceAt (by simp [FullBeam.Src.read, contextAt]) sourceEval (by simp [RegFile.writeMany])
    (prefix_refl runtime program t) fetched (.reference _ _ _ _) targetRead targetEval observe processes
    (by simp [FullSsa.bindResults]) destination saved step

end BeamcProofs.Sim.BeamToSsa.LiftMixed
