import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftFrameAdvance
import BeamcProofs.Sim.BeamToSsa.LiftRelocMsg
import BeamcProofs.Top.LiftReadPrefix

/-! G4 `receive` family: the site of each receive and marker opcode at a placed pair.

Each lemma takes the production dispatch of one opcode (`LiftRelocMsg.message_dispatch_parts`) at a
live placement and returns the `LocalStepSite` the pair takes. The rows without results and without
a fail label (`timeout`, `remove_message`, the marker updates) are returning primitives
(`LocalStepSite.fallibleValues`) that keep every register. -/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.BeamToSsa.LiftRecv

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open LiftMixed

variable {World : Type}

open private messageBody message_dispatch_parts from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (MessageOpcode messageOpcode)
open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed
open private evalIndependent from BeamcProofs.Spec.FullPrim

/-- An appended row that keeps the compiler state: the successor placement after it. -/
theorem quiet_advance {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    {skip stop : Usize} {after : FnLift} {instruction : ssa.SsaInstr}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    (emitted : FnLift.emit site.state instruction = ok after)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (sourceRegs targetRegs : RegFile)
    (registers : LiftFrame.RegistersAgree site.state site.entry.params.val sourceRegs targetRegs)
    (handlers : FrameHandlersAgree site.context site.state (s.advance.withRegs sourceRegs).frame
      (t.advance.withRegs targetRegs).frame) :
    ∃ nextRow : ssa.SsaBlock, after.blocks.val[site.current.val]? = some nextRow ∧
      nextRow.instrs.val = site.prefixRow.instrs.val ++ [instruction] ∧
      FrameSite core (s.advance.withRegs sourceRegs).frame (t.advance.withRegs targetRegs).frame := by
  obtain ⟨shape, blocks⟩ := LiftLiteral.emit_fields emitted
  rw [site.active] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  rw [site.prefixAt] at found
  obtain rfl := Option.some.inj found
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [updated]
    simp [(List.getElem?_eq_some_iff.mp site.prefixAt).1]
  have afterActive : after.cur = some site.current := by rw [shape]; exact site.active
  have step : (site.bytecode.val + 1) = site.bytecode.val + 1 + skip.val := by rw [skipZero]; rfl
  obtain ⟨next, width, _⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have nextPc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1) := by
    rw [width, skipZero]; simpa using offset
  refine ⟨_, nextAt, appended, ⟨site.advance stopAt within dispatch width afterActive nextAt nextPc rfl ?_ ?_ ?_ ?_⟩⟩
  · simp [State.advance, State.atPc, State.withRegs, appended]
  · rw [shape]; exact registers
  · rw [shape]; exact site.registerWidth
  · rw [shape]; exact handlers

/-- **`timeout` (opcode 22) at a placed pair**: `RecvTimeout`, no operands, no results. -/
theorem recv_timeout_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 22#u16)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .recvTimeout [] []))) :
    LocalStepSite runtime source program s t site := by
  have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.Prim (alloc.vec.Vec.new ssa.ValId) .RecvTimeout (alloc.vec.Vec.new ssa.ValId) none)
      (CoreToFullSsa.programLink core) = some (.prim ⟨.recvTimeout, [], [], none⟩) := by
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim] <;> rfl
  obtain ⟨body, skipZero⟩ := message_dispatch_parts (kind := .timeout) bytecode opcode dispatch
  simp only [messageBody, FnLift.prim0, ssa.lift.effect_primitive, bind_ok] at body
  obtain ⟨emittedState, emitRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective body)
  have handlers := site.handlers
  obtain ⟨nextRow, nextAt, appended, placed⟩ := quiet_advance site stopAt within dispatch skipZero emitRun
    offset s.frame.regs t.frame.regs site.registers
    (by simpa [State.advance, State.atPc, State.withRegs, FrameHandlersAgree, caughtPayload] using handlers)
  have fetched := site.appended_fetch projected unique fits stopAt within dispatch nextAt appended
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl) lowered
  refine .fallibleValues (op := .recvTimeout) (fail := none) (top := .reference .recvTimeout)
    (targetFail := none) (args := []) (results := []) (ready := t)
    (sourceRegs := s.frame.regs) (targetRegs := t.frame.regs) sourceAt rfl rfl rfl
    (LiftBranchTrace.Prefix.refl runtime program t) fetched (.reference _ _ _ _) rfl rfl rfl ?_ rfl ?_
  · simp only [Prim.eval] at *
    have := congrArg (fun p : Process World => ({ p with mailbox := p.mailbox.reset } : Process World)) process
    simpa using this
  · simpa [State.withRegs] using placed

/-- Two processes equal up to their reduction counts: the second is the first with its own count. -/
theorem process_of_reds {p q : Process World} (h : { p with reds := 0 } = { q with reds := 0 }) :
    q = { p with reds := q.reds } := by
  cases p; cases q
  simp only [Process.mk.injEq] at h
  obtain ⟨rfl, -, rfl, rfl, rfl⟩ := h
  rfl

/-- **`remove_message` (opcode 21) at a placed pair**: `RecvRemove`, the reference `removeMessage`
row, no operands, no results. -/
theorem remove_message_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 21#u16)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .removeMessage [] [])))
    {beamProcess : Process World} {left : Trace}
    (evaluated : Prim.eval runtime s.currentModule s.process .removeMessage [] = .values [] beamProcess left) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨body, skipZero⟩ := message_dispatch_parts (kind := .remove) bytecode opcode dispatch
  simp only [messageBody] at body
  obtain ⟨emittedState, emitRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective body)
  have handlers := site.handlers
  obtain ⟨nextRow, nextAt, appended, placed⟩ := quiet_advance site stopAt within dispatch skipZero emitRun
    offset s.frame.regs t.frame.regs site.registers
    (by simpa [State.advance, State.atPc, State.withRegs, FrameHandlersAgree, caughtPayload] using handlers)
  have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val .RecvRemove
      (CoreToFullSsa.programLink core) = some (.prim ⟨.removeMessage, [], [], none⟩) := by
    simp [CoreToFullSsa.instr]
  have fetched := site.appended_fetch projected unique fits stopAt within dispatch nextAt appended
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl) lowered
  have tProcess := process_of_reds process
  -- the target evaluates on the same mailbox
  have targetEval : Prim.eval runtime t.currentModule t.process .removeMessage [] =
      .values [] { beamProcess with reds := t.process.reds } left := by
    rw [tProcess]
    simp only [Prim.eval, evalIndependent] at evaluated ⊢
    split at evaluated
    · rename_i msg mailbox found
      cases evaluated
      simp [found]
    · cases evaluated
  refine .fallibleValues (op := .removeMessage) (fail := none) (top := .reference .removeMessage)
    (targetFail := none) (args := []) (results := []) (ready := t)
    (sourceRegs := s.frame.regs) (targetRegs := t.frame.regs) sourceAt rfl evaluated rfl
    (LiftBranchTrace.Prefix.refl runtime program t) fetched (.reference _ _ _ _) rfl targetEval rfl ?_ rfl ?_
  · rfl
  · simpa [State.withRegs] using placed

/-- With an empty compiler handler stack there is no exception edge and nothing is emitted
(copied from #1267 `LiftTryRaise.exc_edge_empty`). -/
theorem exc_edge_empty {state after : FnLift} {input : LiftInput} {index : Usize} {edge : Option ssa.BlockId}
    (run : FnLift.exc_edge state input index = ok (.Ok edge, after)) (empty : state.hstack.val = []) :
    edge = none ∧ after = state := by
  unfold FnLift.exc_edge at run
  simp only [alloc.vec.Vec.is_empty, bind_ok] at run
  split at run
  · obtain ⟨found, same⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨(core.result.Result.Ok.inj found).symm, same.symm⟩
  · rename_i occupied
    exfalso
    simp [empty] at occupied

/-- An uncaught source frame has an empty compiler handler stack (copied from #1267). -/
theorem hstack_empty_of_clear {ctx : Frontend.Context} {state : FnLift} {source target : Frame}
    (agreement : FrameHandlersAgree ctx state source target)
    (clear : source.handlers = []) (uncaught : source.caught = none) : state.hstack.val = [] := by
  have paired := agreement.1
  rw [clear, uncaught] at paired
  simp only [Option.map_none, Option.toList_none, List.append_nil] at paired
  have := List.forall₂_nil_left_iff.mp paired
  simpa using this

open private lowerSend emitSend from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg in
/-- The production dispatch of `send` with no handler: read X0 and X1, allocate the result,
append `Send`, clobber the X bank and bind X0. -/
theorem send_parts {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 20#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after))
    (empty : state.hstack.val = []) :
    skip = 0#usize ∧ ∃ (pid msg dst : ssa.ValId) (allocated emitted cleared : FnLift)
      (old : Option ssa.ValId) (write : Option ssa.ValId → alloc.vec.Vec (Option ssa.ValId)),
      FnLift.reg_val state input 0#u32 index = ok (.Ok pid) ∧
      FnLift.reg_val state input 1#u32 index = ok (.Ok msg) ∧
      FnLift.new_val state .Term = ok (dst, allocated) ∧
      FnLift.emit allocated (.Send dst pid msg false) = ok emitted ∧
      FnLift.clobber_x emitted = ok cleared ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId)) cleared.regs 0#usize =
        ok (old, write) ∧
      after = { cleared with regs := write (some dst) } := by
  obtain ⟨body, rfl⟩ := message_dispatch_parts (kind := .send) found opcode run
  refine ⟨rfl, ?_⟩
  replace body : lowerSend state input index = ok (.Ok (), after) := body
  unfold lowerSend at body
  obtain ⟨pid, s1, c1, body⟩ := LiftLiteral.lift_continue_success body
  unfold LiftLiteral.checkedStep at c1
  obtain ⟨st1, r1, c1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp c1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective c1)
  obtain ⟨msg, s2, c2, body⟩ := LiftLiteral.lift_continue_success body
  unfold LiftLiteral.checkedStep at c2
  obtain ⟨st2, r2, c2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp c2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective c2)
  obtain ⟨edge, s3, c3, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨hedge, hs3⟩ := exc_edge_empty c3 empty
  rw [hedge, hs3] at body
  obtain ⟨⟨dst, allocated⟩, allocRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨emitted, sent, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  unfold emitSend at sent
  simp only [ssa.lift.send_instr, bind_ok] at sent
  unfold LiftLiteral.keepX0 at body
  obtain ⟨cleared, clear, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨⟨old, write⟩, indexed, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective body)
  exact ⟨pid, msg, dst, allocated, emitted, cleared, old, write, r1, r2, allocRun, sent, clear, indexed, rfl⟩

/-- **`send` (opcode 20) with no handler, returning, at a placed pair**: the message is the result,
in X0 on the source and in the fresh value's slot on the target; the X bank is clobbered.
`below` / `typesFit` are F-A's `READ-*` inputs (as in #1267's `DispatchReads`); `wide` is G3b
`LayoutWide`. -/
theorem send_returned_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 20#u16)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (below : BeamcProofs.Top.LiftReadPrefix.RegistersBelow site.state)
    (typesFit : site.state.val_types.val.length < 2 ^ 32)
    (wide : 2 ≤ site.state.lay.nx.val)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (clear : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .send [.reg 0, .reg 1] [0])))
    {pidV msgV : FullVal} (vpid : s.frame.regs 0 = some pidV) (vmsg : s.frame.regs 1 = some msgV)
    {beamProcess : Process World} {left : Trace}
    (evaluated : Prim.eval runtime s.currentModule s.process .send [pidV, msgV] =
      .values [msgV] beamProcess left) :
    LocalStepSite runtime source program s t site := by
  have empty := hstack_empty_of_clear site.handlers clear uncaught
  obtain ⟨rfl, pid, msg, dst, allocated, emitted, cleared, old, write, r0, r1, allocRun, emitRun, clear', indexed,
    afterEq⟩ := send_parts bytecode opcode dispatch empty
  have b0 := BeamcProofs.Top.LiftReadPrefix.reg_val_binding r0
  have b1 := BeamcProofs.Top.LiftReadPrefix.reg_val_binding r1
  obtain ⟨allocatedShape, allocatedTypes, dstVal⟩ := BeamcProofs.Top.LiftReadPrefix.new_val_shape allocRun typesFit
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields emitRun
  obtain ⟨clearedShape, clearedWidth, clearedHigh, clearedLow⟩ := LiftFrame.clobber_x_fields clear'
  have allocatedCur : allocated.cur = site.state.cur := by rw [allocatedShape]
  have allocatedBlocks : allocated.blocks = site.state.blocks := by rw [allocatedShape]
  have emittedRegs : emitted.regs = site.state.regs := by rw [emittedShape, allocatedShape]
  have emittedCur : emitted.cur = site.state.cur := by rw [emittedShape]; exact allocatedCur
  have emittedLay : emitted.lay = site.state.lay := by rw [emittedShape, allocatedShape]
  have afterLay : after.lay = site.state.lay := by rw [afterEq, clearedShape, emittedLay]
  have afterHstack : after.hstack = site.state.hstack := by
    rw [afterEq, clearedShape, emittedShape, allocatedShape]
  have afterCur : after.cur = some site.current := by
    rw [afterEq, clearedShape, emittedCur]; exact site.active
  -- the appended row
  rw [allocatedCur, site.active] at emittedBlocks
  obtain ⟨original, instrs, found, updated, appended⟩ := emittedBlocks
  rw [allocatedBlocks, site.prefixAt] at found
  obtain rfl := Option.some.inj found
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [afterEq, clearedShape, updated, allocatedBlocks]
    simp [(List.getElem?_eq_some_iff.mp site.prefixAt).1]
  -- the register file after
  have sized := site.registerWidth
  have x0Slot : 0 < cleared.regs.val.length := by
    rw [clearedWidth, emittedRegs, sized.1]; omega
  obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ indexed
  have afterRegs : after.regs.val = cleared.regs.val.set 0 (some dst) := by
    rw [afterEq, alloc.vec.Vec.set_val_eq]; rfl
  have afterWidth : after.regs.val.length = site.state.regs.val.length := by
    rw [afterRegs, List.length_set, clearedWidth, emittedRegs]
  let entry := site.entry.params.val
  have a0 := site.registers.1 0 (by omega) pid b0
  have a1 := site.registers.1 1 (by omega) msg b1
  have targetRead : [CoreToFullSsa.operand entry pid, CoreToFullSsa.operand entry msg].mapM
      (FullSsa.Operand.read t.frame.regs) = some [pidV, msgV] := by
    simp only [List.mapM_cons, List.mapM_nil, CoreToFullSsa.operand, FullSsa.Operand.read]
    rw [← a0, ← a1, vpid, vmsg]
    rfl
  have registers : LiftFrame.RegistersAgree after entry (s.frame.regs.write 0 msgV)
      (t.frame.regs.write (CoreToFullSsa.slot entry dst) msgV) := by
    constructor
    · intro i bounded id bound
      rw [afterRegs] at bound
      by_cases zero : i = 0
      · subst zero
        rw [List.getElem?_set_self x0Slot] at bound
        obtain rfl : dst = id := Option.some.inj (Option.some.inj bound)
        simp [RegFile.write]
      · rw [List.getElem?_set_ne (Ne.symm zero)] at bound
        rw [afterLay] at bounded
        rw [clearedLow i (by rw [emittedLay]; exact bounded)] at bound
        cases bound
    · intro i bounded id bound
      rw [afterLay] at bounded
      rw [afterRegs, afterLay, List.getElem?_set_ne (by omega), clearedHigh _ (by rw [emittedLay]; omega),
        emittedRegs] at bound
      have kept := site.registers.2 i bounded id bound
      have lower := below _ _ bound
      have distinct : CoreToFullSsa.slot entry dst ≠ CoreToFullSsa.slot entry id := by
        intro same
        have := CoreToFullSsa.slot_injective entry same
        rw [← this] at lower
        omega
      simp only [RegFile.write, show ¬ (0 = 1024 + i) by omega, ite_false, distinct]
      exact kept
  obtain ⟨next, width, _⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have nextPc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1) := by
    rw [width]; simpa using offset
  have placed := site.advance stopAt within dispatch (s' := (s.advance.withRegs (s.frame.regs.write 0 msgV)).frame)
    (t' := (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot entry dst) msgV)).frame)
    width afterCur nextAt nextPc rfl
    (by simp [State.advance, State.atPc, State.withRegs, appended])
    registers ⟨by rw [afterWidth, afterLay]; exact sized.1, by rw [afterWidth]; exact sized.2⟩
    (by
      have handlers := site.handlers
      unfold FrameHandlersAgree at handlers ⊢
      rw [afterHstack]
      simpa [State.advance, State.atPc, State.withRegs, caughtPayload] using handlers)
  have lowered : CoreToFullSsa.instr site.fn site.base entry (.Send dst pid msg false)
      (CoreToFullSsa.programLink core) =
      some (.prim ⟨.send, [CoreToFullSsa.operand entry pid, CoreToFullSsa.operand entry msg],
        [CoreToFullSsa.slot entry dst], none⟩) := by
    simp [CoreToFullSsa.instr] <;> rfl
  have fetched := site.appended_fetch projected unique fits stopAt within dispatch nextAt appended
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl) lowered
  have tProcess := process_of_reds process
  have targetEval : Prim.eval runtime t.currentModule t.process .send [pidV, msgV] =
      .values [msgV] { beamProcess with reds := t.process.reds } left := by
    rw [tProcess]
    simp only [Prim.eval, evalIndependent] at evaluated ⊢
    split at evaluated
    · cases evaluated
      rfl
    · cases evaluated
  refine .fallibleValues (op := .send) (fail := none) (top := .reference .send)
    (targetFail := none) (args := [pidV, msgV]) (results := [msgV]) (ready := t)
    (sourceRegs := s.frame.regs.write 0 msgV)
    (targetRegs := t.frame.regs.write (CoreToFullSsa.slot entry dst) msgV) sourceAt
    (by simp [FullBeam.Src.read, vpid, vmsg]) evaluated rfl
    (LiftBranchTrace.Prefix.refl runtime program t) fetched (.reference _ _ _ _) targetRead targetEval rfl ?_
    (by simp [FullSsa.bindResults]) ⟨placed⟩
  rfl

/-- The program-level inputs of F-A's `read_prefix` at one placed dispatch (`READ-WIDTH`,
`READ-LEAF-LINK`, `READ-LEAF-ENC`, `READ-IMM-LINK`; #1267 `DispatchReads`, restricted to what a read
needs). `final` is the compiler state after the dispatch. -/
structure ReadInputs {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    (final : FnLift) : Prop where
  below : BeamcProofs.Top.LiftReadPrefix.RegistersBelow site.state
  linked : BeamcProofs.Top.LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted
  leaves : BeamcProofs.Top.LiftReadPrefix.PushedLeavesLinked core site.state.lit_base site.lifted.emitted
  encodings : BeamcProofs.Top.LiftReadPrefix.LeafEncodings
  litsFit : site.lifted.emitted.new_lits.val.length < 2 ^ 32
  inRange : ∀ ins arg, site.lifted.input.m.code.val[site.bytecode.val]? = some ins → arg ∈ ins.args.val →
    BeamcProofs.Top.LiftReadPrefix.ArgInRange site.state arg
  lits : final.new_lits.val <+: site.lifted.emitted.new_lits.val
  types : ∀ (id : ssa.ValId) (ty : ssa.ValType), final.val_types.val[id.val]? = some ty →
    site.fn.val_types.val[id.val]? = some ty
  valuesFit : final.val_types.val.length < 2 ^ 32

open private alterMarker from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg in
/-- **`recv_marker_use` / `recv_marker_clear` (opcodes 176 / 174) at a placed pair**: read the
reference operand (a silent target prefix, `read_prefix`), then the primitive with no results. -/
theorem marker_alter_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (use : Bool)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = messageOpcode (.markerUpdate use))
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : ReadInputs site after)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {referenceArg : beam.BeamArg} (argAt : ins.args.val[0]? = some referenceArg)
    {src : FullBeam.Src} (decoded : site.context.src referenceArg = some src)
    (sourceAt : source.fetch s.frame.point = some (.reference
      (.exec (if use then .recvMarkerUse else .recvMarkerClear) [src] [])))
    {x : FullVal} (value : src.read s.frame.regs = some x)
    {beamProcess : Process World} {left : Trace}
    (evaluated : Prim.eval runtime s.currentModule s.process (if use then .recvMarkerUse else .recvMarkerClear) [x] =
      .values [] beamProcess left) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨body, rfl⟩ := message_dispatch_parts (kind := .markerUpdate use) bytecode opcode dispatch
  replace body : alterMarker site.lifted.input ins.args.deref site.bytecode use site.state = ok (.Ok (), after) := body
  unfold alterMarker at body
  obtain ⟨arg0, idx0, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  have argEq : arg0 = referenceArg := by
    obtain ⟨hi, hx⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ idx0
    have h2 : ins.args.deref.val[0]? = some referenceArg := by
      simpa [BeamcProofs.Ssa.deref_val] using argAt
    have h3 := List.getElem?_eq_getElem hi
    simp only [show (0#usize : Usize).val = 0 from rfl] at h3 hx
    rw [h3] at h2
    rw [hx]
    exact Option.some.inj h2
  subst argEq
  obtain ⟨ref, readState, readRun, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨argsSlice, sliced, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨final, primRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨-, hfinal⟩ := Prod.mk.inj (Result.ok_injective body)
  rw [hfinal] at primRun
  have argsVal : (alloc.slice.Slice.into_vec argsSlice).val = [ref] := by
    simp only [lift, Std.Array.to_slice, ok.injEq] at sliced
    subst sliced
    rfl
  let op := if use then ssa.PrimOp.RecvMarkerUse else .RecvMarkerClear
  simp only [FnLift.prim0, ssa.lift.effect_primitive, bind_ok] at primRun
  have mono := BeamcProofs.Top.LiftReadPrefix.read_mono readRun site.active
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields primRun
  obtain ⟨readRegs, readLay, readCur, readBend, readHstack, readLitBase⟩ := mono.fields
  rw [readCur, site.active] at emittedBlocks
  obtain ⟨readRow, instrs, readAt, updated, appended⟩ := emittedBlocks
  have nextAt : after.blocks.val[site.current.val]? = some { readRow with instrs } := by
    rw [updated]
    simp [(List.getElem?_eq_some_iff.mp readAt).1]
  have afterActive : after.cur = some site.current := by rw [emittedShape, readCur]; exact site.active
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨finalRow, atFinal, _, intoFinal⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have later : readRow.instrs.val <+: site.original.instrs.val := by
    refine List.IsPrefix.trans ?_ intoFinal
    exact ⟨_, appended.symm⟩
  have afterTypes : after.val_types = readState.val_types := by rw [emittedShape]
  have afterLits : after.new_lits = readState.new_lits := by rw [emittedShape]
  have inRange := reads.inRange ins arg0 bytecode (List.mem_of_getElem? argAt)
  obtain ⟨ready, events, prefixRun, done, operandRead⟩ :=
    BeamcProofs.Top.LiftReadPrefix.read_prefix (runtime := runtime) site projected unique fits readRun decoded value
      inRange reads.below reads.linked (by rw [← afterLits]; exact reads.lits) readAt later
      (by rw [← afterTypes]; exact reads.types) reads.leaves reads.encodings reads.litsFit
      (by rw [← afterTypes]; exact reads.valuesFit)
  let entry := site.entry.params.val
  -- the primitive row
  have grows := done.grows
  have inOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (readRow.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim (alloc.vec.Vec.new ssa.ValId) op (alloc.slice.Slice.into_vec argsSlice) none) := by
    obtain ⟨rest, complete⟩ := intoFinal
    have len := grows.length_le
    rw [show site.prefixRow.instrs.val.length + (readRow.instrs.val.length - site.prefixRow.instrs.val.length) =
      readRow.instrs.val.length by omega, ← complete, appended, List.append_assoc]
    simp <;> rfl
  obtain ⟨body, lowered, fetched⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits inOriginal
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl)
  have reference : CoreToFullSsa.instr site.fn site.base entry
      (.Prim (alloc.vec.Vec.new ssa.ValId) op (alloc.slice.Slice.into_vec argsSlice) none)
      (CoreToFullSsa.programLink core) =
      some (.prim ⟨if use then .recvMarkerUse else .recvMarkerClear, [CoreToFullSsa.operand entry ref], [], none⟩) := by
    cases use <;> simp [op, CoreToFullSsa.instr, CoreToFullSsa.prim, argsVal] <;> rfl
  rw [LiftSsaExt.Program.lower_reference reference (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl)] at lowered
  obtain rfl := (Option.some.inj lowered)
  have readyFetch : program.fetch ready.frame.point = some (.reference (.prim
      ⟨if use then .recvMarkerUse else .recvMarkerClear, [CoreToFullSsa.operand entry ref], [], none⟩)) := by
    rw [done.point]; exact fetched
  -- the target evaluation
  have readyProcess := prefixRun.process
  have tProcess := process_of_reds process
  have targetEval : Prim.eval runtime ready.currentModule ready.process
      (if use then .recvMarkerUse else .recvMarkerClear) [x] =
      .values [] { beamProcess with reds := ready.process.reds } left := by
    rw [readyProcess, tProcess]
    cases use <;> simp only [Bool.false_eq_true, ite_true, ite_false] at evaluated ⊢ <;>
      (cases x <;> simp only [Prim.eval, evalIndependent] at evaluated ⊢ <;> (cases evaluated; rfl))
  -- the successor
  have sized := site.registerWidth
  have nextPc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1) := by
    rw [width]; simpa using offset
  have placed := site.advance stopAt within dispatch (s' := (s.advance.withRegs s.frame.regs).frame)
    (t' := (ready.advance.withRegs ready.frame.regs).frame)
    width afterActive nextAt nextPc rfl
    (by
      have len := grows.length_le
      rw [show (ready.advance.withRegs ready.frame.regs).frame.point =
        { ready.frame.point with pc := ready.frame.point.pc + 1 } from rfl, done.point]
      simp only [appended, List.length_append, List.length_singleton]
      congr 1
      omega)
    (by rw [emittedShape]; exact done.registers)
    (by rw [emittedShape, readRegs, readLay]; exact sized)
    (by
      have handlers := site.handlers
      unfold FrameHandlersAgree at handlers ⊢
      rw [emittedShape, readHstack]
      have ht := done.handlersTarget
      simpa [State.advance, State.atPc, State.withRegs, caughtPayload, ht.1, ht.2] using handlers)
  refine .fallibleValues (op := if use then .recvMarkerUse else .recvMarkerClear) (fail := none)
    (top := .reference (if use then .recvMarkerUse else .recvMarkerClear))
    (targetFail := none) (args := [x]) (results := []) (ready := ready)
    (sourceRegs := s.frame.regs) (targetRegs := ready.frame.regs) sourceAt
    (by simp [value]) evaluated rfl prefixRun readyFetch (.reference _ _ _ _)
    (by simp [entry, operandRead]) targetEval rfl ?_ rfl ⟨placed⟩
  rw [readyProcess, tProcess]

private theorem prefix_get {α : Type} {l r : List α} (h : l <+: r) {i : Nat} {a : α} (g : l[i]? = some a) :
    r[i]? = some a := by
  obtain ⟨rest, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp g).1]
  exact g

private theorem arg_at {ins : beam.BeamInstr} {i : Usize} {a b : beam.BeamArg}
    (idx : Slice.index_usize ins.args.deref i = ok a) (at_ : ins.args.val[i.val]? = some b) : a = b := by
  obtain ⟨hi, hx⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ idx
  have h2 : ins.args.deref.val[i.val]? = some b := by simpa [BeamcProofs.Ssa.deref_val] using at_
  rw [List.getElem?_eq_getElem hi] at h2
  rw [hx]
  exact Option.some.inj h2

open private bindMarker from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg in
/-- **`recv_marker_bind` (opcode 173) at a placed pair**: read the marker and the reference (two
silent target prefixes, `read_step`), then the primitive with no results. -/
theorem marker_bind_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = messageOpcode .markerBind)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : ReadInputs site after)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {markerArg referenceArg : beam.BeamArg} (markerAt : ins.args.val[0]? = some markerArg)
    (referenceAt : ins.args.val[1]? = some referenceArg)
    {srcM srcR : FullBeam.Src} (decodedM : site.context.src markerArg = some srcM)
    (decodedR : site.context.src referenceArg = some srcR)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .recvMarkerBind [srcM, srcR] [])))
    {xm xr : FullVal} (valueM : srcM.read s.frame.regs = some xm) (valueR : srcR.read s.frame.regs = some xr)
    {beamProcess : Process World} {left : Trace}
    (evaluated : Prim.eval runtime s.currentModule s.process .recvMarkerBind [xm, xr] =
      .values [] beamProcess left) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨body, rfl⟩ := message_dispatch_parts (kind := .markerBind) bytecode opcode dispatch
  replace body : bindMarker site.lifted.input ins.args.deref site.bytecode site.state = ok (.Ok (), after) := body
  unfold bindMarker at body
  obtain ⟨arg0, idx0, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain rfl := arg_at idx0 markerAt
  obtain ⟨vm, r1, read1, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨arg1, idx1, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain rfl := arg_at idx1 referenceAt
  obtain ⟨vr, r2, read2, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨argsSlice, sliced, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨final, primRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨-, hfinal⟩ := Prod.mk.inj (Result.ok_injective body)
  rw [hfinal] at primRun
  have argsVal : (alloc.slice.Slice.into_vec argsSlice).val = [vm, vr] := by
    simp only [lift, Std.Array.to_slice, ok.injEq] at sliced
    subst sliced
    rfl
  simp only [FnLift.prim0, ssa.lift.effect_primitive, bind_ok] at primRun
  have mono1 := BeamcProofs.Top.LiftReadPrefix.read_mono read1 site.active
  obtain ⟨r1Regs, r1Lay, r1Cur, r1Bend, r1Hstack, r1LitBase⟩ := mono1.fields
  have mono2 := BeamcProofs.Top.LiftReadPrefix.read_mono read2 (by rw [r1Cur]; exact site.active)
  obtain ⟨r2Regs, r2Lay, r2Cur, r2Bend, r2Hstack, r2LitBase⟩ := mono2.fields
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields primRun
  rw [r2Cur, r1Cur, site.active] at emittedBlocks
  obtain ⟨row2, instrs, row2At, updated, appended⟩ := emittedBlocks
  obtain ⟨row1, row1At, row1Grows⟩ := mono1.row _ site.prefixAt
  obtain ⟨row2', row2At', row12⟩ := mono2.row _ row1At
  have hr2 : row2' = row2 := Option.some.inj (row2At'.symm.trans row2At)
  rw [hr2] at row12
  have nextAt : after.blocks.val[site.current.val]? = some { row2 with instrs } := by
    rw [updated]
    simp [(List.getElem?_eq_some_iff.mp row2At).1]
  have afterActive : after.cur = some site.current := by
    rw [emittedShape, r2Cur, r1Cur]; exact site.active
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨finalRow, atFinal, _, intoFinal⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have later2 : row2.instrs.val <+: site.original.instrs.val :=
    List.IsPrefix.trans ⟨_, appended.symm⟩ intoFinal
  have later1 : row1.instrs.val <+: site.original.instrs.val := row12.trans later2
  have afterTypes : after.val_types = r2.val_types := by rw [emittedShape]
  have afterLits : after.new_lits = r2.new_lits := by rw [emittedShape]
  have types2 : ∀ (id : ssa.ValId) (ty : ssa.ValType), r2.val_types.val[id.val]? = some ty →
      site.fn.val_types.val[id.val]? = some ty := by rw [← afterTypes]; exact reads.types
  have types1 : ∀ (id : ssa.ValId) (ty : ssa.ValType), r1.val_types.val[id.val]? = some ty →
      site.fn.val_types.val[id.val]? = some ty := fun id ty h => types2 id ty (prefix_get mono2.types h)
  have lits2 : r2.new_lits.val <+: site.lifted.emitted.new_lits.val := by rw [← afterLits]; exact reads.lits
  have lits1 : r1.new_lits.val <+: site.lifted.emitted.new_lits.val := mono2.lits.trans lits2
  have fit2 : r2.val_types.val.length < 2 ^ 32 := by rw [← afterTypes]; exact reads.valuesFit
  have fit1 : r1.val_types.val.length < 2 ^ 32 := lt_of_le_of_lt mono2.types.length_le fit2
  have fit0 : site.state.val_types.val.length < 2 ^ 32 := lt_of_le_of_lt mono1.types.length_le fit1
  have inRangeM := reads.inRange ins arg0 bytecode (List.mem_of_getElem? markerAt)
  have inRangeR : BeamcProofs.Top.LiftReadPrefix.ArgInRange r1 arg1 := by
    have := reads.inRange ins arg1 bytecode (List.mem_of_getElem? referenceAt)
    cases arg1 <;> simp only [BeamcProofs.Top.LiftReadPrefix.ArgInRange, r1Lay] at this ⊢ <;> exact this
  obtain ⟨ready1, events1, prefix1, done1, operand1, grows1⟩ :=
    BeamcProofs.Top.LiftReadPrefix.read_step (runtime := runtime) site projected unique fits
      (BeamcProofs.Top.LiftReadPrefix.ReadDone.start site reads.below) read1 decodedM valueM inRangeM reads.linked
      lits1 row1At later1 types1 reads.leaves reads.encodings reads.litsFit fit0
  obtain ⟨ready, events2, prefix2, done, operand2, grows2⟩ :=
    BeamcProofs.Top.LiftReadPrefix.read_step (runtime := runtime) site projected unique fits
      done1 read2 decodedR valueR inRangeR reads.linked
      lits2 row2At later2 types2 reads.leaves reads.encodings reads.litsFit fit1
  have prefixRun := prefix1.append prefix2
  let entry := site.entry.params.val
  have operand1' : (CoreToFullSsa.operand entry vm).read ready.frame.regs = some xm := by
    have kept := grows2.kept vm grows1.named
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at operand1 ⊢
    rw [kept]; exact operand1
  -- the primitive row
  have grows := done.grows
  have inOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (row2.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim (alloc.vec.Vec.new ssa.ValId) .RecvMarkerBind (alloc.slice.Slice.into_vec argsSlice) none) := by
    obtain ⟨rest, complete⟩ := intoFinal
    have len := grows.length_le
    rw [show site.prefixRow.instrs.val.length + (row2.instrs.val.length - site.prefixRow.instrs.val.length) =
      row2.instrs.val.length by omega, ← complete, appended, List.append_assoc]
    simp
  obtain ⟨body, lowered, fetched⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits inOriginal
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl)
  have reference : CoreToFullSsa.instr site.fn site.base entry
      (.Prim (alloc.vec.Vec.new ssa.ValId) .RecvMarkerBind (alloc.slice.Slice.into_vec argsSlice) none)
      (CoreToFullSsa.programLink core) =
      some (.prim ⟨.recvMarkerBind, [CoreToFullSsa.operand entry vm, CoreToFullSsa.operand entry vr], [], none⟩) := by
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim, argsVal] <;> rfl
  rw [LiftSsaExt.Program.lower_reference reference (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl)] at lowered
  obtain rfl := (Option.some.inj lowered)
  have readyFetch : program.fetch ready.frame.point = some (.reference (.prim
      ⟨.recvMarkerBind, [CoreToFullSsa.operand entry vm, CoreToFullSsa.operand entry vr], [], none⟩)) := by
    rw [done.point]; exact fetched
  have readyProcess := prefixRun.process
  have tProcess := process_of_reds process
  have targetEval : Prim.eval runtime ready.currentModule ready.process .recvMarkerBind [xm, xr] =
      .values [] { beamProcess with reds := ready.process.reds } left := by
    rw [readyProcess, tProcess]
    cases xm <;> cases xr <;> simp only [Prim.eval, evalIndependent] at evaluated ⊢ <;> (cases evaluated; rfl)
  have sized := site.registerWidth
  have nextPc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1) := by
    rw [width]; simpa using offset
  have placed := site.advance stopAt within dispatch (s' := (s.advance.withRegs s.frame.regs).frame)
    (t' := (ready.advance.withRegs ready.frame.regs).frame)
    width afterActive nextAt nextPc rfl
    (by
      have len := grows.length_le
      rw [show (ready.advance.withRegs ready.frame.regs).frame.point =
        { ready.frame.point with pc := ready.frame.point.pc + 1 } from rfl, done.point]
      simp only [appended, List.length_append, List.length_singleton]
      congr 1
      omega)
    (by rw [emittedShape]; exact done.registers)
    (by rw [emittedShape, r2Regs, r2Lay, r1Regs, r1Lay]; exact sized)
    (by
      have handlers := site.handlers
      unfold FrameHandlersAgree at handlers ⊢
      rw [emittedShape, r2Hstack, r1Hstack]
      have ht := done.handlersTarget
      simpa [State.advance, State.atPc, State.withRegs, caughtPayload, ht.1, ht.2] using handlers)
  refine .fallibleValues (op := .recvMarkerBind) (fail := none) (top := .reference .recvMarkerBind)
    (targetFail := none) (args := [xm, xr]) (results := []) (ready := ready)
    (sourceRegs := s.frame.regs) (targetRegs := ready.frame.regs) sourceAt
    (by simp [valueM, valueR]) evaluated rfl prefixRun readyFetch (.reference _ _ _ _)
    (by simp [entry, operand1', operand2]) targetEval rfl ?_ rfl ⟨placed⟩
  rw [readyProcess, tProcess]

/-- Writing one binding at register slot `r` of the compiler file: agreement moves to the written
source register and the value's target slot, when the value is fresh. -/
theorem agree_set {state after : FnLift} {entry : List ssa.ValId} {source target : RegFile}
    (agree : LiftFrame.RegistersAgree state entry source target)
    {v : ssa.ValId} (fresh : ∀ (i : Nat) (id : ssa.ValId), state.regs.val[i]? = some (some id) → id.val < v.val)
    (lay : after.lay = state.lay) (small : state.lay.nx.val ≤ 1024) {r beamSlot : Nat}
    (regs : after.regs.val = state.regs.val.set r (some v))
    (slotOf : (r < state.lay.nx.val ∧ beamSlot = r ∧ r < 1024) ∨
      (state.lay.nx.val ≤ r ∧ r < state.lay.nx.val + state.lay.ny.val ∧ beamSlot = 1024 + (r - state.lay.nx.val)))
    (x : FullVal) :
    LiftFrame.RegistersAgree after entry (source.write beamSlot x)
      (target.write (CoreToFullSsa.slot entry v) x) := by
  have distinct : ∀ (i : Nat) (id : ssa.ValId), state.regs.val[i]? = some (some id) →
      CoreToFullSsa.slot entry v ≠ CoreToFullSsa.slot entry id := by
    intro i id bound same
    have := CoreToFullSsa.slot_injective entry same
    have := fresh i id bound
    rw [‹v = id›] at this
    omega
  constructor
  · intro i bounded id bound
    rw [lay] at bounded
    rw [regs, List.getElem?_set] at bound
    split at bound
    · split at bound
      · obtain rfl : v = id := Option.some.inj (Option.some.inj bound)
        have : beamSlot = i := by omega
        subst this
        simp [RegFile.write]
      · cases bound
    · have kept := agree.1 i bounded id bound
      have slotNe : beamSlot ≠ i := by omega
      simp only [RegFile.write, slotNe, ite_false, distinct i id bound]
      exact kept
  · intro i bounded id bound
    rw [lay] at bounded
    rw [lay, regs, List.getElem?_set] at bound
    split at bound
    · split at bound
      · obtain rfl : v = id := Option.some.inj (Option.some.inj bound)
        have : beamSlot = 1024 + i := by omega
        subst this
        simp [RegFile.write]
      · cases bound
    · have kept := agree.2 i bounded id bound
      have slotNe : beamSlot ≠ 1024 + i := by omega
      simp only [RegFile.write, slotNe, ite_false, distinct _ id bound]
      exact kept

/-- A typed register writes like the plain register of its bank. -/
theorem write_typed (state : FnLift) (input : LiftInput) (r : U32) (isY : Bool) (ty : U32) (v : ssa.ValId)
    (index : Usize) :
    FnLift.write state input (.TypedReg r isY ty) v index =
      FnLift.write state input (if isY then .YReg r else .XReg r) v index := by
  cases isY <;> rfl

/-- **A write to a decoded register**: the compiler binding moves to the register's slot. -/
theorem write_register_slot {state after : FnLift} {input : LiftInput} {index : Usize}
    {dst : beam.BeamArg} {v : ssa.ValId} {beamSlot : Nat}
    (run : FnLift.write state input dst v index = ok (.Ok (), after))
    (decoded : BeamcProofs.Frontend.register dst = some beamSlot)
    (inRange : BeamcProofs.Top.LiftReadPrefix.ArgInRange state dst)
    (sized : LiftFrame.RegistersSized state) :
    after = { state with regs := after.regs } ∧ ∃ r, after.regs.val = state.regs.val.set r (some v) ∧
      ((r < state.lay.nx.val ∧ beamSlot = r ∧ r < 1024) ∨
        (state.lay.nx.val ≤ r ∧ r < state.lay.nx.val + state.lay.ny.val ∧ beamSlot = 1024 + (r - state.lay.nx.val))) := by
  have xCase : ∀ reg : U32, reg.val < state.lay.nx.val → reg.val < 1024 →
      FnLift.write state input (.XReg reg) v index = ok (.Ok (), after) →
      after = { state with regs := after.regs } ∧ ∃ r, after.regs.val = state.regs.val.set r (some v) ∧
        ((r < state.lay.nx.val ∧ reg.val = r ∧ r < 1024) ∨
          (state.lay.nx.val ≤ r ∧ r < state.lay.nx.val + state.lay.ny.val ∧ reg.val = 1024 + (r - state.lay.nx.val))) := by
    intro reg inX small w
    obtain ⟨regs, w', shape⟩ := LiftRegisters.write_x_register state input index reg v (by rw [sized.1]; omega)
    rw [w'] at w
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective w)
    exact ⟨rfl, reg.val, shape, .inl ⟨inX, rfl, small⟩⟩
  have yCase : ∀ reg : U32, reg.val < state.lay.ny.val →
      FnLift.write state input (.YReg reg) v index = ok (.Ok (), after) →
      after = { state with regs := after.regs } ∧ ∃ r, after.regs.val = state.regs.val.set r (some v) ∧
        ((r < state.lay.nx.val ∧ 1024 + reg.val = r ∧ r < 1024) ∨
          (state.lay.nx.val ≤ r ∧ r < state.lay.nx.val + state.lay.ny.val ∧ 1024 + reg.val = 1024 + (r - state.lay.nx.val))) := by
    intro reg inY w
    have fitsU : state.lay.nx.val + reg.val ≤ UScalar.max .U32 := by
      have := sized.2
      rw [UScalar.max_UScalarTy_U32_eq]
      have := sized.1
      omega
    obtain ⟨slot, mapped, slotVal⟩ := BeamcProofs.uadd_ok state.lay.nx reg fitsU
    obtain ⟨regs, w', shape⟩ := LiftFrame.write_y_register state input index v mapped (by rw [sized.1, slotVal]; omega)
    rw [w'] at w
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective w)
    exact ⟨rfl, slot.val, shape, .inr ⟨by omega, by omega, by omega⟩⟩
  cases dst with
  | XReg reg =>
    simp only [BeamcProofs.Frontend.register] at decoded
    split at decoded
    · obtain rfl := Option.some.inj decoded
      exact xCase reg inRange (by assumption) run
    · cases decoded
  | YReg reg =>
    simp only [BeamcProofs.Frontend.register] at decoded
    split at decoded
    · obtain rfl := Option.some.inj decoded
      exact yCase reg inRange run
    · cases decoded
  | TypedReg reg isY ty =>
    rw [write_typed] at run
    simp only [BeamcProofs.Frontend.register] at decoded
    split at decoded
    · obtain rfl := Option.some.inj decoded
      cases isY
      · exact xCase reg (by simpa [BeamcProofs.Top.LiftReadPrefix.ArgInRange] using inRange) (by assumption) run
      · exact yCase reg (by simpa [BeamcProofs.Top.LiftReadPrefix.ArgInRange] using inRange) run
    · cases decoded
  | _ => simp [BeamcProofs.Frontend.register] at decoded

open private writeMarker from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg in
/-- **`recv_marker_reserve` (opcode 175) at a placed pair**: the primitive's one result goes to the
destination register on the source and to the fresh value's slot on the target. `small` is the
X-bank width bound of the layout (`nx ≤ 1024`, G3b). -/
theorem marker_reserve_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = messageOpcode .markerReserve)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (below : BeamcProofs.Top.LiftReadPrefix.RegistersBelow site.state)
    (typesFit : site.state.val_types.val.length < 2 ^ 32)
    (small : site.state.lay.nx.val ≤ 1024)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {dstArg : beam.BeamArg} (dstAt : ins.args.val[0]? = some dstArg)
    {dstSlot : Nat} (decoded : BeamcProofs.Frontend.register dstArg = some dstSlot)
    (inRange : BeamcProofs.Top.LiftReadPrefix.ArgInRange site.state dstArg)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .recvMarkerReserve [] [dstSlot])))
    {result : FullVal} {beamProcess : Process World} {left : Trace}
    (evaluated : Prim.eval runtime s.currentModule s.process .recvMarkerReserve [] =
      .values [result] beamProcess left) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨body, rfl⟩ := message_dispatch_parts (kind := .markerReserve) bytecode opcode dispatch
  replace body : writeMarker site.lifted.input ins.args.deref site.bytecode site.state = ok (.Ok (), after) := body
  unfold writeMarker at body
  obtain ⟨⟨marker, ready⟩, primRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨arg0, idx0, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain rfl : dstArg = arg0 := (arg_at idx0 dstAt).symm
  obtain ⟨⟨⟩, written, writeRun, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨-, hafter⟩ := Prod.mk.inj (Result.ok_injective body)
  rw [hafter] at writeRun
  -- the primitive row
  unfold FnLift.prim1 at primRun
  obtain ⟨⟨dst, allocated⟩, allocRun, primRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp primRun
  obtain ⟨instruction, built, primRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp primRun
  obtain ⟨emitted, emitRun, primRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp primRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective primRun)
  obtain ⟨dsts, rfl, dstsEq⟩ := LiftControl.result_primitive_spec built
  obtain ⟨allocatedShape, allocatedTypes, dstVal⟩ := BeamcProofs.Top.LiftReadPrefix.new_val_shape allocRun typesFit
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields emitRun
  have allocatedCur : allocated.cur = site.state.cur := by rw [allocatedShape]
  have allocatedBlocks : allocated.blocks = site.state.blocks := by rw [allocatedShape]
  have emittedRegs : emitted.regs = site.state.regs := by rw [emittedShape, allocatedShape]
  have emittedLay : emitted.lay = site.state.lay := by rw [emittedShape, allocatedShape]
  have emittedTypes : emitted.val_types = allocated.val_types := by rw [emittedShape]
  have sized := site.registerWidth
  have emittedSized : LiftFrame.RegistersSized emitted := by rw [emittedShape, allocatedShape]; exact sized
  have emittedInRange : BeamcProofs.Top.LiftReadPrefix.ArgInRange emitted dstArg := by
    cases dstArg <;> simp only [BeamcProofs.Top.LiftReadPrefix.ArgInRange, emittedLay] at inRange ⊢ <;> exact inRange
  obtain ⟨afterShape, r, afterRegs, slotOf⟩ := write_register_slot writeRun decoded emittedInRange emittedSized
  have afterLay : after.lay = site.state.lay := by rw [afterShape, emittedLay]
  have afterHstack : after.hstack = site.state.hstack := by
    rw [afterShape, emittedShape, allocatedShape]
  have afterCur : after.cur = some site.current := by
    rw [afterShape, emittedShape, allocatedCur]; exact site.active
  rw [allocatedCur, site.active] at emittedBlocks
  obtain ⟨original, instrs, found, updated, appended⟩ := emittedBlocks
  rw [allocatedBlocks, site.prefixAt] at found
  obtain rfl := Option.some.inj found
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [afterShape, updated, allocatedBlocks]
    simp [(List.getElem?_eq_some_iff.mp site.prefixAt).1]
  let entry := site.entry.params.val
  have registers : LiftFrame.RegistersAgree after entry (s.frame.regs.write dstSlot result)
      (t.frame.regs.write (CoreToFullSsa.slot entry dst) result) := by
    have agree0 : LiftFrame.RegistersAgree emitted entry s.frame.regs t.frame.regs := by
      rw [emittedShape, allocatedShape]; exact site.registers
    have fresh0 : ∀ (i : Nat) (id : ssa.ValId), emitted.regs.val[i]? = some (some id) → id.val < dst.val := by
      intro i id bound
      rw [emittedRegs] at bound
      have := below i id bound
      omega
    exact agree_set agree0 fresh0 (by rw [afterShape]) (by rw [emittedLay]; exact small) afterRegs slotOf result
  have afterWidth : after.regs.val.length = site.state.regs.val.length := by
    rw [afterRegs, List.length_set, emittedRegs]
  obtain ⟨next, width, _⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have nextPc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1) := by
    rw [width]; simpa using offset
  have placed := site.advance stopAt within dispatch
    (s' := (s.advance.withRegs (s.frame.regs.write dstSlot result)).frame)
    (t' := (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot entry dst) result)).frame)
    width afterCur nextAt nextPc rfl
    (by simp [State.advance, State.atPc, State.withRegs, appended])
    registers ⟨by rw [afterWidth, afterLay]; exact sized.1, by rw [afterWidth]; exact sized.2⟩
    (by
      have handlers := site.handlers
      unfold FrameHandlersAgree at handlers ⊢
      rw [afterHstack]
      simpa [State.advance, State.atPc, State.withRegs, caughtPayload] using handlers)
  have lowered : CoreToFullSsa.instr site.fn site.base entry
      (.Prim dsts .RecvMarkerReserve (alloc.vec.Vec.new ssa.ValId) none) (CoreToFullSsa.programLink core) =
      some (.prim ⟨.recvMarkerReserve, [], [CoreToFullSsa.slot entry dst], none⟩) := by
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim, dstsEq] <;> rfl
  have fetched := site.appended_fetch projected unique fits stopAt within dispatch nextAt appended
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl) lowered
  have tProcess := process_of_reds process
  have targetEval : Prim.eval runtime t.currentModule t.process .recvMarkerReserve [] =
      .values [result] { beamProcess with reds := t.process.reds } left := by
    rw [tProcess]
    simp only [Prim.eval, evalIndependent] at evaluated ⊢
    cases evaluated
    rfl
  refine .fallibleValues (op := .recvMarkerReserve) (fail := none) (top := .reference .recvMarkerReserve)
    (targetFail := none) (args := []) (results := [result]) (ready := t)
    (sourceRegs := s.frame.regs.write dstSlot result)
    (targetRegs := t.frame.regs.write (CoreToFullSsa.slot entry dst) result) sourceAt rfl evaluated rfl
    (LiftBranchTrace.Prefix.refl runtime program t) fetched (.reference _ _ _ _) rfl targetEval rfl ?_
    (by simp [FullSsa.bindResults]) ⟨placed⟩
  rfl

open private lowerReceiveJump jumpToLabel from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg in
open private terminate_fields from BeamcProofs.Sim.BeamToSsa.LiftLiteral in
/-- **The first piece of `loop_rec_end` (opcode 24) at a placed pair**: the receive step
`recvNext` (no operands, no results), ending strictly inside the lowering (`PendingPieces.recvEnd`). -/
theorem recv_end_piece_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 24#u16) {label : beam.BeamArg} (arguments : ins.args.val = [label])
    {jumpTo : Nat} (jumpTarget : site.context.jumpTarget label = some jumpTo)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .recvNext [] []))) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨body, rfl⟩ := message_dispatch_parts (kind := .receiveJump false) bytecode opcode dispatch
  replace body : lowerReceiveJump site.state site.lifted.input ins.args.deref site.bytecode false =
    ok (.Ok (), after) := body
  unfold lowerReceiveJump at body
  simp only [Bool.false_eq_true, ite_false] at body
  obtain ⟨ready, primRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨arg0, idx0, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨lab, labRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  replace body : jumpToLabel ready site.lifted.input lab site.bytecode none = ok (.Ok (), after) := body
  unfold jumpToLabel at body
  obtain ⟨⟨tgt, targs⟩, ready2, targeted, body⟩ := LiftLiteral.lift_continue_success body
  unfold LiftLiteral.checkedStep at targeted
  obtain ⟨st, _, targeted⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp targeted
  obtain ⟨-, hready2⟩ := Prod.mk.inj (Result.ok_injective targeted)
  obtain ⟨closed, closeRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  simp only at body
  obtain ⟨-, hclosed⟩ := Prod.mk.inj (Result.ok_injective body)
  rw [hclosed, ← hready2] at closeRun
  simp only [FnLift.prim0, ssa.lift.effect_primitive, bind_ok] at primRun
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields primRun
  rw [site.active] at emittedBlocks
  obtain ⟨original, instrs, found, updated, appended⟩ := emittedBlocks
  rw [site.prefixAt] at found
  obtain rfl := Option.some.inj found
  have readyActive : ready.cur = some site.current := by rw [emittedShape]; exact site.active
  have inside : site.current.val < ready.blocks.val.length := by
    rw [updated, List.length_set]; exact (List.getElem?_eq_some_iff.mp site.prefixAt).1
  obtain ⟨-, closedBlocks⟩ := terminate_fields readyActive inside closeRun
  have nextAt : after.blocks.val[site.current.val]? =
      some { { site.prefixRow with instrs } with term := .Jump tgt targs } := by
    rw [closedBlocks, List.getElem?_set_self inside]
    have elem : ready.blocks.val[site.current.val]'inside = { site.prefixRow with instrs } := by
      have h : ready.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
        rw [updated]; simp [(List.getElem?_eq_some_iff.mp site.prefixAt).1]
      rw [List.getElem?_eq_getElem inside] at h
      exact Option.some.inj h
    rw [elem]
  have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.Prim (alloc.vec.Vec.new ssa.ValId) .RecvNext (alloc.vec.Vec.new ssa.ValId) none)
      (CoreToFullSsa.programLink core) = some (.prim ⟨.recvNext, [], [], none⟩) := by
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim] <;> rfl
  have fetched := site.appended_fetch projected unique fits stopAt within dispatch nextAt appended
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl) lowered
  have tProcess := process_of_reds process
  refine .valuesPiece (op := .recvNext) (fail := none) (top := .reference .recvNext)
    (targetFail := none) (args := []) (results := []) (ready := t)
    (sourceRegs := s.frame.regs) (targetRegs := t.frame.regs)
    (beamProcess := { s.process with mailbox := s.process.mailbox.advance })
    (ssaProcess := { t.process with mailbox := t.process.mailbox.advance }) (left := []) (right := [])
    sourceAt rfl rfl rfl
    (LiftBranchTrace.Prefix.refl runtime program t) fetched (.reference _ _ _ _) rfl rfl rfl ?_ rfl
    (PendingPieces.recvEnd_start site bytecode opcode arguments jumpTarget)
  rw [tProcess]

end BeamcProofs.Sim.BeamToSsa.LiftRecv
