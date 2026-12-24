import BeamcProofs.Top.LiftHop.BsMatchCommand
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftB0MapSite
import BeamcProofs.Opt.FullPassSound.Licm.Budget
import BeamcProofs.Sim.BeamToSsa.LiftBinaryEvalAgree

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
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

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
theorem tail_row_lowered {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId} :
    program.lowerInstr (.ofProgram core) f base entry (.Prim dsts .BsGetTail args none)
        (CoreToFullSsa.programLink (funIndex := funIndex) core) =
      some (.reference (.prim ⟨.bsGetTail, args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), none⟩)) :=
  LiftSsaExt.Program.lower_reference rfl rfl

/-- **The `get_tail` row of a piece.** The command under the cursor is `get_tail`: the lifter's
state after it keeps the piece's row active, that row is the piece's prefix and one `BsGetTail`
row on the context, and the target fetches that row at the piece's point. -/
theorem MatchPiecePlacement.tail_row {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {k' : Usize} {next : FnLift} {i : U32} {dstArg : beam.BeamArg}
    (step : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "get_tail")
    (dstAt : piece.commands.val[piece.cursor.val + 3]? = some dstArg)
    (typesFit : piece.state.val_types.val.length < 2 ^ 32)
    (empty : piece.state.hstack.val = [])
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
  obtain ⟨dst, afterExc, afterPrim, exc, excRun, primRun, writeRun, width⟩ := LiftLiteral.tail_parts tagAt named dstAt step
  obtain ⟨rfl, rfl⟩ := LiftLiteral.exc_edge_none empty excRun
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

/-- The piece's source and target stand in the same module. -/
theorem MatchPiecePlacement.same_module {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {s t : Frame} (piece : MatchPiecePlacement core s t) : s.point.modAtom = t.point.modAtom := by
  rw [piece.sourcePoint, piece.targetPc]
  exact piece.site.sourceMod.trans piece.site.functionMod

/-- **A primitive does not read the budget**: on a process equal up to `reds` to the one the source
evaluated on, the same primitive gives the same values and events, and a process equal up to
`reds` to the source's (`Licm.primitive_budget`). -/
theorem prim_eval_reds {World : Type} (runtime : Runtime World) (caller : Nat) {sp tp bp : Process World}
    {op : Prim} {args vs : List FullVal} {left : Trace}
    (processes : { sp with reds := 0 } = { tp with reds := 0 })
    (eval : op.eval runtime caller sp args = .values vs bp left) (p : Process World)
    (budget : p = { tp with reds := p.reds }) :
    ∃ ssaProcess right, op.eval runtime caller p args = .values vs ssaProcess right ∧
      eraseInternalEvents left = eraseInternalEvents right ∧
      { bp with reds := 0 } = { ssaProcess with reds := 0 } := by
  have same : p = { sp with reds := p.reds } :=
    budget.trans (congrArg (fun q : Process World => { q with reds := p.reds }) processes).symm
  have moved : op.eval runtime caller p args = op.eval runtime caller { sp with reds := p.reds } args :=
    congrArg (fun q => op.eval runtime caller q args) same
  refine ⟨{ bp with reds := p.reds }, left, ?_, rfl, rfl⟩
  rw [moved, BeamcProofs.Opt.FullPassSound.Licm.primitive_budget, eval]
  rfl

/-- **The context is an older value**: the context read at the instruction start names a value
below the piece's state's count (a read names a bound or a fresh value, and the commands only add
values). -/
theorem MatchPiecePlacement.context_old {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) : piece.context.val < piece.state.val_types.val.length := by
  have names : LiftEmissionGrowth.Names 0 (LiftEmissionGrowth.count piece.site.state)
      piece.site.state.regs.val := fun i id found => by
    rw [Nat.zero_max]; exact piece.site.lifted.emitsIn_bindings piece.site.emission i id found
  have held : LiftEmissionGrowth.Keeps 0 piece.site.state piece.site.state :=
    ⟨rfl, le_refl _, .refl _, ⟨names, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have below := (LiftEmissionGrowth.Worker.read _ _ _ _ held _ piece.contextRead).1 piece.context rfl
  have grown := piece.emitted.grows.values
  simp only [Nat.zero_max, LiftEmissionGrowth.count] at below grown
  omega

/-- `prim_eval_reds` for a failing primitive. -/
theorem prim_eval_reds_failed {World : Type} (runtime : Runtime World) (caller : Nat) {sp tp bp : Process World}
    {op : Prim} {args : List FullVal} {exc : Exception} {left : Trace}
    (processes : { sp with reds := 0 } = { tp with reds := 0 })
    (eval : op.eval runtime caller sp args = .failed exc bp left) (p : Process World)
    (budget : p = { tp with reds := p.reds }) :
    ∃ ssaProcess, op.eval runtime caller p args = .failed exc ssaProcess left ∧
      { bp with reds := 0 } = { ssaProcess with reds := 0 } := by
  have same : p = { sp with reds := p.reds } :=
    budget.trans (congrArg (fun q : Process World => { q with reds := p.reds }) processes).symm
  have moved : op.eval runtime caller p args = op.eval runtime caller { sp with reds := p.reds } args :=
    congrArg (fun q => op.eval runtime caller q args) same
  refine ⟨{ bp with reds := p.reds }, ?_, rfl⟩
  rw [moved, BeamcProofs.Opt.FullPassSound.Licm.primitive_budget, eval]
  rfl

/-- **Both sides raise the same exception with no handler in either frame**: the source at once, the target after
a silent prefix. Both unwind through the agreeing saved frames, so the pair continues in a saved handler
(`continues`) or ends the run with the same exit (`exits`, `BsMatchStop`). -/
structure PairedRaise {World : Type} (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program) (s t : State World) : Prop where
  raises : ∃ (ready : State World) (setupEvents left right : Trace) (exc : Exception)
    (beamProcess ssaProcess : Process World),
    LiftBranchTrace.Prefix runtime program t ready setupEvents ∧
    LiftGuard.sourceStep runtime source s = (unwind beamProcess exc s.frame s.stack).prepend left ∧
    LiftSsaExt.step runtime program ready = (unwind ssaProcess exc ready.frame ready.stack).prepend right ∧
    eraseInternalEvents left = eraseInternalEvents right ∧
    ({ beamProcess with reds := 0 } : Process World) = { ssaProcess with reds := 0 }
  sourceClear : s.frame.handlers = []
  targetClear : t.frame.handlers = []

/-- A paired raise that a saved handler catches lands there on both sides (`paired_saved_unwind`). -/
theorem PairedRaise.continues {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (raise : PairedRaise runtime source program s t)
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  intro tr s' step
  have original := step
  obtain ⟨ready, setupEvents, left, right, exc, beamProcess, ssaProcess, setup, sourceStep, targetRaise, observe,
    processes⟩ := raise.raises
  rw [sourceStep] at step
  cases ran : unwind beamProcess exc s.frame s.stack with
  | next trace arrived =>
    rw [ran] at step
    simp only [TracedStep.prepend, TracedStep.next.injEq] at step
    obtain ⟨rfl, rfl⟩ := step
    have readyClear : ready.frame.handlers = [] := setup.handlers.trans raise.targetClear
    have savedReady : List.Forall₂ (SavedFramesAgree core program) s.stack ready.stack := by
      rw [setup.stack]; exact saved
    obtain ⟨arrival, targetRun, landing, suffix, sourceProcess, targetProcess⟩ :=
      paired_saved_unwind savedReady beamProcess ssaProcess exc s.frame ready.frame raise.sourceClear readyClear ran
    have targetStep : LiftSsaExt.step runtime program ready = .next (right ++ trace) arrival := by
      rw [targetRaise, targetRun]
      rfl
    refine ⟨setupEvents ++ (right ++ trace), arrival, .ordinary ?_ (setup.steps.append ?_) ?_,
      .emitted (.before setup.steps setup.silent (.single targetStep)), ⟨.inr (.inl landing), suffix, ?_⟩, trivial⟩
    · simpa only [List.append_nil] using ProgramSimulation.Steps.next original (.refl _)
    · simpa only [List.append_nil] using ProgramSimulation.Steps.next targetStep (.refl _)
    · simp only [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, setup.silent, List.nil_append, observe]
    · rw [sourceProcess, targetProcess]; exact processes
  | done => rw [ran] at step; cases step
  | blocked => rw [ran] at step; cases step
  | stuck => rw [ran] at step; cases step

/-- **A failed read with no handler.** The source's `exec` fails and raises with no handler in
its frame; the target runs the read's silent prefix and the same primitive row with no exception
edge, which fails alike. -/
theorem failed_saved_raise {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t ready : State World}
    {P : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {values : List FullVal} {exc : Exception}
    {beamProcess ssaProcess : Process World} {left right setupEvents : Trace}
    {top : LiftSsaExt.Primitive} {ops : List FullSsa.Operand} {writes : List Nat} {block : LiftSsaExt.Block}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec P srcs dsts none)))
    (read : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (eval : P.eval runtime s.currentModule s.process values = .failed exc beamProcess left)
    (setup : LiftBranchTrace.Prefix runtime program t ready setupEvents)
    (fetched : program.fetch ready.frame.point = some block)
    (shape : LiftSsaExt.PrimitiveBlock top ops writes none block)
    (targetRead : ops.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (targetEval : top.eval runtime ready.currentModule ready.process values = .failed exc ssaProcess right)
    (observe : eraseInternalEvents left = eraseInternalEvents right)
    (processes : { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = []) :
    PairedRaise runtime source program s t := by
  refine ⟨⟨ready, setupEvents, left, right, exc, beamProcess, ssaProcess, setup, ?_, ?_, observe, processes⟩,
    sourceClear, targetClear⟩
  · rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    simp [FullBeam.exec, read, eval, State.raise]
  · exact LiftSsaExt.unhandled_primitive_step runtime program ready fetched shape targetRead targetEval

/-- A write into the context snapshot's register file leaves slot 2048, and the target's write
of a fresh id leaves the context's slot: the snapshot relation survives a destination write. -/
theorem snapshot_write {entry : List ssa.ValId} {regsS regsT : RegFile} {d : Nat} {id context : ssa.ValId}
    {value : FullVal} (snap : regsS 2048 = regsT (CoreToFullSsa.slot entry context))
    (notSnapshot : d ≠ 2048) (older : context.val < id.val) :
    (regsS.write d value) 2048 =
      (regsT.write (CoreToFullSsa.slot entry id) value) (CoreToFullSsa.slot entry context) := by
  have slotNe : CoreToFullSsa.slot entry id ≠ CoreToFullSsa.slot entry context := fun equal =>
    Nat.ne_of_gt older (congrArg (·.val) (CoreToFullSsa.slot_injective entry equal))
  simp only [RegFile.write, if_neg notSnapshot, if_neg slotNe]
  exact snap

open BeamcProofs.Top.LiftReadPrefix in
/-- The handler relation at the end of a piece's operand read: the read keeps the handler stack and
the target's handlers. -/
theorem MatchPiecePlacement.handlers_ready {World : Type} {core : ssa.SsaProgram} [ProgOf core]
    {s t ready : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    {readState : FnLift} {readRow : ssa.SsaBlock} (done : RowReadDone piece.toRowSite readState readRow ready) :
    FrameHandlersAgree piece.site.context readState s.frame ready.frame := by
  have stackRead : readState.hstack = piece.state.hstack := done.frame.2.2.2.2.1
  have moved : FrameHandlersAgree piece.site.context readState s.frame t.frame := by
    unfold FrameHandlersAgree
    rw [stackRead]
    exact piece.handlers
  exact BeamcProofs.Top.LiftB0MapSite.handlers_of_same moved done.handlersTarget.1 done.handlersTarget.2

open BeamcProofs.Top.LiftReadPrefix BeamcProofs.Top.LiftPrimDispatchSites in
/-- **The relations after a piece's effect row** (`skip`): `prim0` changes only the rows, so the
read's register relation and the piece's width and handler relations carry over. -/
theorem MatchPiecePlacement.effect_relations {World : Type} {core : ssa.SsaProgram} [ProgOf core]
    {s t ready : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    {readState next : FnLift} {readRow : ssa.SsaBlock}
    (done : RowReadDone piece.toRowSite readState readRow ready)
    (nextEq : next = { readState with blocks := next.blocks }) :
    LiftFrame.RegistersAgree next piece.site.entry.params.val s.frame.regs ready.frame.regs ∧
      LiftFrame.RegistersSized next ∧
      FrameHandlersAgree piece.site.context next (s.advance.withRegs s.frame.regs).frame
        (ready.advance.withRegs ready.frame.regs).frame := by
  obtain ⟨_, sameRegs, sameLay, _, _, _⟩ := done.frame
  have regsRead : readState.regs = piece.state.regs := sameRegs
  have layRead : readState.lay = piece.state.lay := sameLay
  have regsN : next.regs = readState.regs := by
    have h := congrArg FnLift.regs nextEq
    exact h
  have layN : next.lay = readState.lay := by
    have h := congrArg FnLift.lay nextEq
    exact h
  have stackN : next.hstack = readState.hstack := by
    have h := congrArg FnLift.hstack nextEq
    exact h
  refine ⟨done.registers.transport (by rw [regsN]) layN, ?_, handlers_advance (piece.handlers_ready done) stackN⟩
  obtain ⟨exact, small⟩ := piece.registerWidth
  exact ⟨by rw [regsN, layN, regsRead, layRead]; exact exact, by rw [regsN, regsRead]; exact small⟩

open BeamcProofs.Top.LiftReadPrefix BeamcProofs.Top.LiftPrimDispatchSites in
/-- **The relations after a piece's destination write.** After the operand read (`done`) and one
`prim1` (`afterEq`, a fresh id), writing an in-range unaliased destination keeps the register,
width and handler relations on the advanced frames (`registers_write_fresh`). -/
theorem MatchPiecePlacement.write_relations {World : Type} {core : ssa.SsaProgram} [ProgOf core]
    {s t ready : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    {readState afterPrim next : FnLift} {readRow : ssa.SsaBlock}
    (done : RowReadDone piece.toRowSite readState readRow ready)
    (afterEq : afterPrim = { readState with val_types := afterPrim.val_types, blocks := afterPrim.blocks })
    {dst : LiftFrame.Register} {id : ssa.ValId} {value : FullVal}
    (fresh : readState.val_types.val.length ≤ id.val)
    (dstRange : dst.inRange piece.state) (aliasFree : dst.unaliased piece.state)
    (writeRun : FnLift.write afterPrim piece.site.lifted.input dst.operand id piece.site.bytecode =
      ok (.Ok (), next)) :
    LiftFrame.RegistersAgree next piece.site.entry.params.val (s.frame.regs.write dst.beamSlot value)
        (ready.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val id) value) ∧
      LiftFrame.RegistersSized next ∧
      FrameHandlersAgree piece.site.context next (s.advance.withRegs (s.frame.regs.write dst.beamSlot value)).frame
        (ready.advance.withRegs (ready.frame.regs.write (CoreToFullSsa.slot piece.site.entry.params.val id)
          value)).frame := by
  obtain ⟨_, sameRegs, sameLay, _, _, _⟩ := done.frame
  have regsRead : readState.regs = piece.state.regs := sameRegs
  have layRead : readState.lay = piece.state.lay := sameLay
  have regsA : afterPrim.regs = readState.regs := by
    have h := congrArg FnLift.regs afterEq
    exact h
  have layA : afterPrim.lay = readState.lay := by
    have h := congrArg FnLift.lay afterEq
    exact h
  have stackA : afterPrim.hstack = readState.hstack := by
    have h := congrArg FnLift.hstack afterEq
    exact h
  have sizedRead : LiftFrame.RegistersSized readState := by
    obtain ⟨exact, small⟩ := piece.registerWidth
    exact ⟨by rw [regsRead, layRead]; exact exact, by rw [regsRead]; exact small⟩
  have rangeRead : dst.inRange readState := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, layRead] using dstRange
  have aliasRead : dst.unaliased readState := by
    cases dst <;> simpa only [LiftFrame.Register.unaliased, layRead] using aliasFree
  have rangeA : dst.inRange afterPrim := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, layA] using rangeRead
  have sizedA : LiftFrame.RegistersSized afterPrim := by
    obtain ⟨exact, small⟩ := sizedRead
    exact ⟨by rw [regsA, layA]; exact exact, by rw [regsA]; exact small⟩
  obtain ⟨nextEq, written⟩ := BeamcProofs.Top.LiftF0Sites.write_register rangeA sizedA writeRun
  have layN : next.lay = readState.lay := (congrArg FnLift.lay nextEq).trans layA
  have stackN : next.hstack = readState.hstack := (congrArg FnLift.hstack nextEq).trans stackA
  have liftSame : dst.liftSlot afterPrim = dst.liftSlot readState := by
    cases dst <;> simp only [LiftFrame.Register.liftSlot, layA]
  have handlersRead := piece.handlers_ready done
  exact ⟨registers_write_fresh rangeRead aliasRead layN (by rw [written, regsA, liftSame]) sizedRead
      done.below fresh done.registers,
    registers_sized_write sizedRead layN (by rw [written, List.length_set, regsA]),
    handlers_advance handlersRead stackN⟩

/-- **A `get_tail` piece step.** The source runs `bs_get_tail` on the snapshot slot into `d`; the
target runs the piece's `BsGetTail` row. Both read the same context and return the same tail, and
the pair lands on the next piece (more commands) or on the next bytecode (`MatchPiecePlacement.finish`,
the last command). The evaluation agreement, the register and handler relations after the write
and the source fetch are the caller's (the family's decode bridge and C3's evaluation lemmas). -/
theorem MatchPiecePlacement.tail_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    {i : U32} {dstArg : beam.BeamArg} {d : Nat}
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "get_tail")
    (dstAt : piece.commands.val[piece.cursor.val + 3]? = some dstArg)
    (typesFit : piece.state.val_types.val.length < 2 ^ 32)
    (empty : piece.state.hstack.val = [])
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .bsGetTail [.reg 2048] [d])))
    {context value : FullVal} {left : Trace} {beamProcess : Process World}
    (contextAt : s.frame.regs 2048 = some context)
    (sourceEval : Prim.eval runtime s.currentModule s.process .bsGetTail [context] =
      .values [value] beamProcess left)
    (processes : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    -- the relations after the write, for every lifter state the command can leave
    {dstReg : LiftFrame.Register} (dstIs : dstArg = dstReg.operand) (slotIs : d = dstReg.beamSlot)
    (dstRange : dstReg.inRange piece.state) (aliasFree : dstReg.unaliased piece.state)
    (notSnapshot : d ≠ 2048)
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
  obtain ⟨dst, afterPrim, nextRow, writeRun, afterEq, dstFresh, active, nextAt, rowWidth, grows, fetched, cursorNext⟩ :=
    piece.tail_row projected unique fits commandRun tagAt named dstAt typesFit empty later
  subst dstIs
  obtain ⟨registers, sized, handlers⟩ :=
    piece.write_relations (value := value) (BeamcProofs.Top.LiftReadPrefix.RowReadDone.start piece.toRowSite)
      afterEq (show piece.state.val_types.val.length ≤ dst.val by omega) dstRange aliasFree writeRun
  rw [← slotIs] at registers handlers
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
        registers sized handlers (snapshot_write piece.snapshot notSnapshot (by have := piece.context_old; omega)))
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
  obtain ⟨ssaProcess, right, targetEval, observe, after⟩ :=
    prim_eval_reds runtime _ processes sourceEval t.process rfl
  have modules : s.currentModule = t.currentModule := piece.same_module
  rw [modules] at targetEval
  exact piece_values_step sourceAt (by simp [FullBeam.Src.read, contextAt]) sourceEval (by simp [RegFile.writeMany])
    (prefix_refl runtime program t) fetched (.reference _ _ _ _) targetRead targetEval observe after
    (by simp [FullSsa.bindResults]) destination saved step

/-- **A failing `get_tail`, with no handler** (`failed_saved_raise` on the piece's own row). -/
theorem MatchPiecePlacement.tail_fail {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    {i : U32} {dstArg : beam.BeamArg} {d : Nat}
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "get_tail")
    (dstAt : piece.commands.val[piece.cursor.val + 3]? = some dstArg)
    (typesFit : piece.state.val_types.val.length < 2 ^ 32)
    (empty : piece.state.hstack.val = [])
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .bsGetTail [.reg 2048] [d])))
    {context : FullVal} {exc : Exception} {left : Trace} {beamProcess : Process World}
    (contextAt : s.frame.regs 2048 = some context)
    (sourceEval : Prim.eval runtime s.currentModule s.process .bsGetTail [context] =
      .failed exc beamProcess left)
    (processes : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    PairedRaise runtime source program s t := by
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
  obtain ⟨dst, afterPrim, nextRow, writeRun, afterEq, dstFresh, active, nextAt, rowWidth, grows, fetched, cursorNext⟩ :=
    piece.tail_row projected unique fits commandRun tagAt named dstAt typesFit empty later
  obtain ⟨ssaProcess, eval, after⟩ := prim_eval_reds_failed runtime _ processes sourceEval t.process rfl
  have modules : s.currentModule = t.currentModule := piece.same_module
  rw [modules] at eval
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context].mapM
      (FullSsa.Operand.read t.frame.regs) = some [context] := by
    have snap := piece.snapshot
    rw [contextAt] at snap
    simp [CoreToFullSsa.operand, FullSsa.Operand.read, ← snap]
  have sourceRead : [FullBeam.Src.reg 2048].mapM (FullBeam.Src.read s.frame.regs) = some [context] := by
    simp [FullBeam.Src.read, contextAt]
  have clear : s.frame.handlers = [] := by
    have rows := piece.handlers.1
    rw [empty, List.reverse_nil] at rows
    exact (List.append_eq_nil_iff.mp (List.forall₂_nil_right_iff.mp rows)).2
  exact failed_saved_raise sourceAt sourceRead sourceEval (prefix_refl runtime program t) fetched
    (.reference _ _ _ _) targetRead eval rfl after clear piece.handlers.2.1

end BeamcProofs.Sim.BeamToSsa.LiftMixed
