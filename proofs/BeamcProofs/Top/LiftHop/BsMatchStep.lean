import BeamcProofs.Top.LiftHop.BsMatchPiece

/-!
G4-bsmatch: the lifter's next command at a `bs_match` piece. The piece's chain of lifted commands
(`MatchPiecePlacement.emitted`) is a prefix of the whole production run of `lift_bs_match`, so the
command under the cursor was lifted and the rest of the list follows it (`next_command`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open ProgramSimulation (Steps)
open private primitive_values_step from BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BsMatchCommands

variable {input : LiftInput} {commands : Slice beam.BeamArg} {context : ssa.ValId} {fail : U32}
  {index : Usize}

/-- **Resuming a chain.** A chain stopped at a pending cursor is a prefix of every chain from the
same start that runs past the end of the list: the command under the cursor was lifted, and the
rest of the longer chain follows it. -/
theorem resume {first mid last : FnLift × Usize} {n m : Nat}
    (pre : BsMatchCommands input commands context fail index first n mid)
    (full : BsMatchCommands input commands context fail index first m last)
    (stops : commands.val.length ≤ last.2.val) (pending : mid.2.val < commands.val.length) :
    ∃ (k' : Usize) (next : FnLift) (r : Nat),
      FnLift.lift_bs_match_command mid.1 input commands mid.2 context fail index = ok (.Ok k', next) ∧
      BsMatchCommands input commands context fail index (next, k') r last := by
  induction pre generalizing m with
  | nil cursor =>
    cases full with
    | nil => omega
    | cons _ step rest => exact ⟨_, _, _, step, rest⟩
  | cons inside step rest ih =>
    cases full with
    | nil => simp only at stops; omega
    | cons _ step' rest' =>
      rw [step] at step'
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective step')
      cases same
      exact ih rest' pending

end BsMatchCommands

/-- **The command under a piece's cursor.** At a `bs_match` piece whose instruction is still
inside its block, the production dispatch lifted the command under the cursor (to `next`, cursor
`k'`), and the remaining commands run from there past the end of the list to the dispatch's final
state `after`, from which the lifter continues with the next bytecode. -/
theorem MatchPiecePlacement.next_command {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {stop : Usize}
    (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) :
    ∃ (k' : Usize) (next after : FnLift) (r : Nat) (k : Usize),
      FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
        piece.context piece.fail piece.site.bytecode = ok (.Ok k', next) ∧
      BsMatchCommands piece.site.lifted.input piece.commands piece.context piece.fail piece.site.bytecode
        (next, k') r (after, k) ∧ piece.commands.val.length ≤ k.val ∧
      FnLift.lift_instr piece.site.state piece.site.lifted.input piece.site.bytecode piece.site.block =
        ok (.Ok 0#usize, after) := by
  obtain ⟨skip, after, dispatch⟩ :=
    piece.site.lifted.emitsIn_dispatch piece.site.emission piece.site.active stopAt within
  obtain ⟨rfl, run⟩ := bs_match_dispatch piece.fetched piece.opcode dispatch
  obtain ⟨failArg, contextArg, commandsArg, fail, commands, context, afterRead, count, k, at0, at1, at2,
    failRun, listRun, readRun, chain, past⟩ := bs_match_parts piece.fetched run
  rw [piece.arguments] at at0 at1 at2
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at at0 at1 at2
  subst at0 at1 at2
  rw [piece.failLabel] at failRun
  cases Result.ok_injective failRun
  rw [piece.commandList] at listRun
  cases Result.ok_injective listRun
  rw [piece.contextRead] at readRun
  obtain ⟨sameContext, rfl⟩ := Prod.mk.inj (Result.ok_injective readRun)
  cases sameContext
  obtain ⟨k', next, r, step, rest⟩ := BsMatchCommands.resume piece.emitted chain past piece.pending
  exact ⟨k', next, after, r, k, step, rest, past, dispatch⟩

/-- **The last command lands on the next bytecode (③, same block).** When the `bs_match`
dispatch ends in the piece's own row (the last command emitted no branch), the next bytecode is
placed in that row, after what the remaining commands appended: the piece's block-level fields with
the instruction start's function-level fields and the successor's emission. -/
noncomputable def MatchPiecePlacement.finish {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' t' : Frame}
    (piece : MatchPiecePlacement core s t) {stop next : Usize} {after : FnLift} {nextRow : ssa.SsaBlock}
    (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    (dispatch : FnLift.lift_instr piece.site.state piece.site.lifted.input piece.site.bytecode
      piece.site.block = ok (.Ok 0#usize, after))
    (step : next.val = piece.site.bytecode.val + 1)
    (active : after.cur = some piece.current)
    (nextAt : after.blocks.val[piece.current.val]? = some nextRow)
    (grows : piece.prefixRow.instrs.val <+: nextRow.instrs.val)
    (sourcePc : piece.site.context.offsets[next.val]? = some s'.point.pc)
    (sourceMod : s'.point.modAtom = piece.site.context.modAtom)
    (targetPc : t'.point =
      { t.point with pc := t.point.pc + (nextRow.instrs.val.length - piece.prefixRow.instrs.val.length) })
    (registers : LiftFrame.RegistersAgree after piece.site.entry.params.val s'.regs t'.regs)
    (registerWidth : LiftFrame.RegistersSized after)
    (handlers : FrameHandlersAgree piece.site.context after s' t') :
    FramePlacement core s' t' :=
  have emission : piece.site.lifted.emitsIn piece.site.block next after := by
    obtain ⟨index, width, emission⟩ :=
      piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
    obtain rfl : next = index := UScalar.eq_of_val_eq (by rw [step, width]; rfl)
    exact emission
  { piece.site with
    bytecode := next
    state := after
    current := piece.current
    dense := piece.dense
    original := piece.original
    prefixRow := nextRow
    row := piece.row
    offset := piece.offset + (nextRow.instrs.val.length - piece.prefixRow.instrs.val.length)
    sourcePc := sourcePc
    emission := emission
    active := active
    prefixAt := nextAt
    originalAt := piece.originalAt
    reachable := piece.reachable
    rank := piece.rank
    sourceMod := sourceMod
    rowAt := piece.rowAt
    instructionPrefix := by
      obtain ⟨final, atFinal, _, body⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ nextAt
      obtain rfl := Option.some.inj (piece.originalAt.symm.trans atFinal)
      exact body
    widthLower := piece.widthLower
    widthUpper := piece.widthUpper
    offsetEq := by
      have longer := grows.length_le
      rw [piece.offsetEq]
      omega
    targetPc := by
      rw [targetPc, piece.targetPc]
      simp only [Nat.add_assoc]
    registers := registers
    registerWidth := registerWidth
    handlers := handlers }

/-- **The next piece in the same row.** A command that emitted no branch leaves the pair on the
next command of the list, in the same row, after the rows it appended. -/
def MatchPiecePlacement.nextPiece {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' t' : Frame}
    (piece : MatchPiecePlacement core s t) {k' : Usize} {next : FnLift} {nextRow : ssa.SsaBlock}
    (step : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (pending : k'.val < piece.commands.val.length)
    (sourcePoint : s'.point = { piece.sourceStart.point with pc := piece.sourceStart.point.pc + (piece.done + 2) })
    (active : next.cur = some piece.current)
    (nextAt : next.blocks.val[piece.current.val]? = some nextRow)
    (grows : piece.prefixRow.instrs.val <+: nextRow.instrs.val)
    (later : nextRow.instrs.val <+: piece.original.instrs.val)
    (targetPc : t'.point =
      { t.point with pc := t.point.pc + (nextRow.instrs.val.length - piece.prefixRow.instrs.val.length) })
    (registers : LiftFrame.RegistersAgree next piece.site.entry.params.val s'.regs t'.regs)
    (registerWidth : LiftFrame.RegistersSized next)
    (handlers : FrameHandlersAgree piece.site.context next s' t')
    (snapshot : s'.regs 2048 = t'.regs (CoreToFullSsa.slot piece.site.entry.params.val piece.context)) :
    MatchPiecePlacement core s' t' :=
  { piece with
    state := next
    cursor := k'
    done := piece.done + 1
    prefixRow := nextRow
    offset := piece.offset + (nextRow.instrs.val.length - piece.prefixRow.instrs.val.length)
    emitted := piece.emitted.snoc piece.pending step
    pending := pending
    sourcePoint := sourcePoint
    active := active
    prefixAt := nextAt
    instructionPrefix := later
    offsetEq := by
      have longer := grows.length_le
      rw [piece.offsetEq]
      omega
    targetPc := by
      rw [targetPc, piece.targetPc]
      simp only [Nat.add_assoc]
    registers := registers
    registerWidth := registerWidth
    handlers := handlers
    snapshot := snapshot
    bindingsBelow := fun i id bound => by
      have names := (bs_match_command_grows step).names 0 (fun i id found => by
        rw [Nat.zero_max]; exact piece.bindingsBelow i id found) i id bound
      simpa only [LiftEmissionGrowth.count, Nat.zero_max] using names
    litBase := by
      have same := LiftEmissionEffects.Worker.lift_bs_match_command _ _ _ _ _ _ _ _ step
      simp only [LiftEmissionEffects.effectTable, Prod.mk.injEq] at same
      exact same.2.2.2.2.2.2.2.trans piece.litBase }

/-- **A returning primitive piece.** As `LocalStepSite.valuesPiece`, without a frame placement: the
source runs one reference primitive that returns, the target a silent prefix and one primitive row
evaluating to the same results, and the pair lands where `destination` says (the next piece or the
next bytecode). This is the step of a data command of a `bs_match` (`integer`, `binary`, `skip`,
`get_tail`). -/
theorem piece_values_step {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program} {s t s' : State World} {tr : Trace}
    {op : Prim} {src : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    {ready : State World} {events : Trace} {top : LiftSsaExt.Primitive} {body : LiftSsaExt.Block}
    {operands : List FullSsa.Operand} {writes : List Nat}
    {targetFail : Option Nat} {args results : List FullVal} {left right : Trace}
    {beamProcess ssaProcess : Process World} {sourceRegs targetRegs : RegFile}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec op src dsts fail)))
    (sourceRead : src.mapM (FullBeam.Src.read s.frame.regs) = some args)
    (sourceEval : op.eval runtime s.currentModule s.process args = .values results beamProcess left)
    (sourceWrite : s.frame.regs.writeMany dsts results = some sourceRegs)
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (targetAt : program.fetch ready.frame.point = some body)
    (shape : LiftSsaExt.PrimitiveBlock top operands writes targetFail body)
    (targetRead : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some args)
    (targetEval : top.eval runtime ready.currentModule ready.process args = .values results ssaProcess right)
    (observe : eraseInternalEvents left = eraseInternalEvents right)
    (processes : { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (bound : FullSsa.bindResults ready.frame.regs writes results = some targetRegs)
    (destination : FrameSite core (s.advance.withRegs sourceRegs).frame (ready.advance.withRegs targetRegs).frame ∨
      PendingPieces core (s.advance.withRegs sourceRegs).frame (ready.advance.withRegs targetRegs).frame)
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (step : LiftGuard.sourceStep runtime source s = .next tr s') :
    ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
      LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
      SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  have beamRun : LiftGuard.sourceStep runtime source s =
      .next left { s.advance.withRegs sourceRegs with process := beamProcess } := by
    rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    simp only [FullBeam.exec, sourceRead, sourceEval, sourceWrite]
  have ssaRun : LiftSsaExt.step runtime program ready =
      .next right ({ ready with process := ssaProcess }.advance.withRegs targetRegs) :=
    primitive_values_step targetAt shape targetRead targetEval bound
  obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beamRun
  refine ⟨events ++ right, _, .ordinary
    (by simpa only [List.append_nil] using Steps.next beamRun (.refl _))
    (by simpa only [List.append_nil] using setup.steps.append (Steps.next ssaRun (.refl _)))
    (by rw [eraseInternalEvents_append, setup.silent, List.nil_append]; exact observe),
    .emitted (.before setup.steps setup.silent (.single ssaRun)),
    ⟨destination.elim .inl (fun pieces => .inr (.inr (.inr pieces))), ?_, processes⟩, trivial⟩
  change List.Forall₂ _ s.stack ready.stack
  rw [setup.stack]
  exact saved

/-- `prim1` allocates one value and appends its primitive row (with its failure edge, if any) to the
active row. -/
theorem prim1_shape {state after : FnLift} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {ty : ssa.ValType} {id : ssa.ValId} {current : U32} {row : ssa.SsaBlock} {fail : Option ssa.BlockId}
    (run : FnLift.prim1 state op args ty fail = ok (id, after))
    (fits : state.val_types.val.length < 2 ^ 32)
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ (nextRow : ssa.SsaBlock) (dsts : alloc.vec.Vec ssa.ValId),
      after = { state with val_types := after.val_types, blocks := after.blocks } ∧
      after.val_types.val = state.val_types.val ++ [ty] ∧ id.val = state.val_types.val.length ∧
      after.blocks.val[current.val]? = some nextRow ∧ dsts.val = [id] ∧
      nextRow.instrs.val = row.instrs.val ++ [.Prim dsts op args fail] := by
  unfold FnLift.prim1 at run
  obtain ⟨⟨dst, allocated⟩, fresh, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨instruction, made, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨allocatedEq, types, number⟩ := BeamcProofs.Top.LiftReadPrefix.new_val_shape fresh fits
  obtain ⟨emittedEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  have activeAllocated : allocated.cur = some current := by rw [allocatedEq]; exact active
  rw [activeAllocated] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  have sameBlocks : allocated.blocks = state.blocks := by rw [allocatedEq]
  rw [sameBlocks, rowAt] at found
  obtain rfl := Option.some.inj found
  have inside := (List.getElem?_eq_some_iff.mp rowAt).1
  simp only [ssa.lift.result_primitive, alloc.vec.Vec.with_capacity, bind_ok] at made
  obtain ⟨dsts, pushed, made⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp made
  have dstsVal := BeamcProofs.Ssa.push_ok _ _ _ pushed
  cases Result.ok_injective made
  refine ⟨{ row with instrs }, dsts, ?_, ?_, number, ?_, by simpa using dstsVal, appended⟩
  · rw [emittedEq, allocatedEq]
  · rw [emittedEq]; exact types
  · rw [updated, sameBlocks]
    simp [inside]

/-- **Where a command that keeps its row lands.** After the command under the cursor (lifted to
`next`, cursor `k'`) appended rows to the piece's row and kept it active, the pair is on the next
piece if commands remain, else on the next bytecode in the same row. -/
theorem MatchPiecePlacement.land {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' t' : Frame}
    (piece : MatchPiecePlacement core s t) {stop : Usize}
    (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) {k' : Usize} {next : FnLift} {nextRow : ssa.SsaBlock}
    (commandRun : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (active : next.cur = some piece.current)
    (nextAt : next.blocks.val[piece.current.val]? = some nextRow)
    (grows : piece.prefixRow.instrs.val <+: nextRow.instrs.val)
    (sourcePoint : s'.point = { s.point with pc := s.point.pc + 1 })
    (targetPc : t'.point =
      { t.point with pc := t.point.pc + (nextRow.instrs.val.length - piece.prefixRow.instrs.val.length) })
    (registers : LiftFrame.RegistersAgree next piece.site.entry.params.val s'.regs t'.regs)
    (registerWidth : LiftFrame.RegistersSized next)
    (handlers : FrameHandlersAgree piece.site.context next s' t')
    (snapshot : s'.regs 2048 = t'.regs (CoreToFullSsa.slot piece.site.entry.params.val piece.context))
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.point.pc + 1) ∨
      k'.val < piece.commands.val.length) :
    FrameSite core s' t' ∨ PendingPieces core s' t' := by
  obtain ⟨k'', next', after, r, k, commandRun', rest, past, dispatch⟩ := piece.next_command stopAt within
  rw [commandRun] at commandRun'
  obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
  cases sameCursor
  by_cases more : k'.val < piece.commands.val.length
  · right
    have later : nextRow.instrs.val <+: piece.original.instrs.val := by
      obtain ⟨index, _, emission⟩ :=
        piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
      obtain ⟨mid, midAt, _, rowMid⟩ := rest.grows.rows.1 _ _ nextAt
      obtain ⟨final, finalAt, _, midFinal⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ midAt
      obtain rfl := Option.some.inj (piece.originalAt.symm.trans finalAt)
      exact rowMid.trans midFinal
    exact .matchPiece (piece.nextPiece commandRun more
      (by rw [sourcePoint, piece.sourcePoint]; simp [Nat.add_assoc]) active nextAt grows later targetPc
      registers registerWidth handlers snapshot)
  · left
    cases rest with
    | cons inside _ _ => exact absurd inside more
    | nil =>
      have offsets : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some s'.point.pc := by
        rcases lastPc with known | early
        · rw [sourcePoint]; exact known
        · omega
      obtain ⟨index, indexWidth, _⟩ :=
        piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
      have indexEq : index.val = piece.site.bytecode.val + 1 := by simpa using indexWidth
      exact ⟨piece.finish stopAt within dispatch (next := index) indexEq active nextAt grows
        (by rw [indexEq]; exact offsets)
        (by rw [sourcePoint, piece.sourcePoint]; exact piece.site.sourceMod)
        targetPc registers registerWidth handlers⟩

/-- **A data command's step at a piece.** The source runs one reference primitive into `d`; the
target runs a silent prefix to `ready` and the command's reference row there, with the same
arguments and results; the lifter kept the piece's row (`land`). The pair lands on the next piece
or the next bytecode. -/
theorem MatchPiecePlacement.prim_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame) {stop : Usize}
    (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) {k' : Usize} {next : FnLift} {nextRow : ssa.SsaBlock}
    (commandRun : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (active : next.cur = some piece.current)
    (nextAt : next.blocks.val[piece.current.val]? = some nextRow)
    (grows : piece.prefixRow.instrs.val <+: nextRow.instrs.val)
    {ready : State World} {events : Trace} (setup : LiftBranchTrace.Prefix runtime program t ready events)
    {op : Prim} {src : List FullBeam.Src} {d : Nat} {operands : List FullSsa.Operand} {slot : Nat}
    {args : List FullVal} {value : FullVal} {left right : Trace} {beamProcess ssaProcess : Process World}
    (targetAt : program.fetch ready.frame.point = some (.reference (.prim ⟨op, operands, [slot], none⟩)))
    (readyPc : ready.frame.point.pc + 1 =
      t.frame.point.pc + (nextRow.instrs.val.length - piece.prefixRow.instrs.val.length))
    (readyModule : ready.frame.point.modAtom = t.frame.point.modAtom)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec op src [d] none)))
    (sourceRead : src.mapM (FullBeam.Src.read s.frame.regs) = some args)
    (sourceEval : op.eval runtime s.currentModule s.process args = .values [value] beamProcess left)
    (targetRead : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some args)
    (targetEval : op.eval runtime ready.currentModule ready.process args = .values [value] ssaProcess right)
    (observe : eraseInternalEvents left = eraseInternalEvents right)
    (processes : { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (registers : LiftFrame.RegistersAgree next piece.site.entry.params.val (s.frame.regs.write d value)
      (ready.frame.regs.write slot value))
    (registerWidth : LiftFrame.RegistersSized next)
    (handlers : FrameHandlersAgree piece.site.context next (s.advance.withRegs (s.frame.regs.write d value)).frame
      (ready.advance.withRegs (ready.frame.regs.write slot value)).frame)
    (snapshot : (s.frame.regs.write d value) 2048 =
      (ready.frame.regs.write slot value) (CoreToFullSsa.slot piece.site.entry.params.val piece.context))
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      k'.val < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  intro tr s' step
  have destination := piece.land stopAt within commandRun active nextAt grows
    (s' := (s.advance.withRegs (s.frame.regs.write d value)).frame)
    (t' := (ready.advance.withRegs (ready.frame.regs.write slot value)).frame)
    (by simp [State.advance, State.atPc, State.withRegs])
    (by simp [State.advance, State.atPc, State.withRegs, readyPc, readyModule])
    registers registerWidth handlers snapshot lastPc
  exact piece_values_step sourceAt sourceRead sourceEval (by simp [RegFile.writeMany]) setup targetAt
    (.reference _ _ _ _) targetRead targetEval observe processes (by simp [FullSsa.bindResults]) destination
    saved step

/-- **A data command with no result at a piece** (`skip`). As `prim_step`, but the primitive writes
nothing and the target row is any primitive row (`bsSkipInteger` is an extended primitive). -/
theorem MatchPiecePlacement.effect_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame) {stop : Usize}
    (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) {k' : Usize} {next : FnLift} {nextRow : ssa.SsaBlock}
    (commandRun : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (active : next.cur = some piece.current)
    (nextAt : next.blocks.val[piece.current.val]? = some nextRow)
    (grows : piece.prefixRow.instrs.val <+: nextRow.instrs.val)
    {ready : State World} {events : Trace} (setup : LiftBranchTrace.Prefix runtime program t ready events)
    {op : Prim} {src : List FullBeam.Src} {top : LiftSsaExt.Primitive} {body : LiftSsaExt.Block}
    {operands : List FullSsa.Operand}
    {args : List FullVal} {left right : Trace} {beamProcess ssaProcess : Process World}
    (targetAt : program.fetch ready.frame.point = some body)
    (shape : LiftSsaExt.PrimitiveBlock top operands [] none body)
    (readyPc : ready.frame.point.pc + 1 =
      t.frame.point.pc + (nextRow.instrs.val.length - piece.prefixRow.instrs.val.length))
    (readyModule : ready.frame.point.modAtom = t.frame.point.modAtom)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec op src [] none)))
    (sourceRead : src.mapM (FullBeam.Src.read s.frame.regs) = some args)
    (sourceEval : op.eval runtime s.currentModule s.process args = .values [] beamProcess left)
    (targetRead : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some args)
    (targetEval : top.eval runtime ready.currentModule ready.process args = .values [] ssaProcess right)
    (observe : eraseInternalEvents left = eraseInternalEvents right)
    (processes : { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (registers : LiftFrame.RegistersAgree next piece.site.entry.params.val s.frame.regs ready.frame.regs)
    (registerWidth : LiftFrame.RegistersSized next)
    (handlers : FrameHandlersAgree piece.site.context next (s.advance.withRegs s.frame.regs).frame
      (ready.advance.withRegs ready.frame.regs).frame)
    (snapshot : s.frame.regs 2048 = ready.frame.regs (CoreToFullSsa.slot piece.site.entry.params.val piece.context))
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      k'.val < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  intro tr s' step
  have destination := piece.land stopAt within commandRun active nextAt grows
    (s' := (s.advance.withRegs s.frame.regs).frame)
    (t' := (ready.advance.withRegs ready.frame.regs).frame)
    (by simp [State.advance, State.atPc, State.withRegs])
    (by simp [State.advance, State.atPc, State.withRegs, readyPc, readyModule])
    registers registerWidth handlers snapshot lastPc
  exact piece_values_step sourceAt sourceRead sourceEval (by simp [RegFile.writeMany]) setup targetAt
    shape targetRead targetEval observe processes (by simp [FullSsa.bindResults]) destination saved step

end BeamcProofs.Sim.BeamToSsa.LiftMixed
