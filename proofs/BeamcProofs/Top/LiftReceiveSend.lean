import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0BifCaught
import BeamcProofs.Top.LiftBitInitSite
import BeamcProofs.Top.LiftReceiveSites
import BeamcProofs.Top.LiftSendAtom

/-! # `send` at a placement (G4 `receive`: 20)

The source sends `x1` to `x0` and writes the message to `x0`. Without a handler the lifter emits the row `Send`,
forgets the X registers and binds `x0` to the result; the linked row is the source primitive on the same two values.

Under a handler the lifter emits a call of `erlang:'!'/2` with the exception edge instead, and the linked call charges
a reduction and runs the runtime's builtin, which the source primitive does not. `ProgramShape.sends` leaves these
programs out: `placed_send` names the two atoms of that call, and `SendsUncaught` says that no row calls them with an
edge.
-/

namespace BeamcProofs.Top.LiftReceiveSend

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftReceiveSites
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions
open private exception_edge_fields from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
open private messageBody lowerSend emitSend from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg

set_option maxHeartbeats 2000000

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- An entry of a fixed array. -/
theorem array_entry {α : Type} {n i : Usize} {a : Array α n} {x : α} (read : Array.index_usize a i = ok x) :
    a.val[i.val]? = some x := by
  unfold Array.index_usize at read
  split at read
  · simp at read
  · rename_i y found
    rw [← Result.ok_injective read]
    exact found

/-- The rows emitted so far fit a `u32`. -/
theorem rows_fit {s t : Frame} (site : FramePlacement core s t) : site.state.blocks.val.length < 2 ^ 32 := by
  have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
  have fits := site.lifted.rows
  by_contra large
  have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
  obtain ⟨_, beyond, _⟩ := (site.lifted.emitsIn_retained site.emission).1 _ _ (List.getElem?_eq_getElem last)
  exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1

/-- **The next bytecode after an instruction whose result replaces the X registers.** The dispatch added one row,
dropped the X registers and bound `x0` to the fresh value `d`; both sides wrote the same result. -/
theorem x0_resume (p : PlacedAt runtime core real lifted folded entry s t op instruction) {skip : Usize}
    {emitted cleared after : FnLift} {d : ssa.ValId} {row : ssa.SsaInstr} {nextRow : ssa.SsaBlock}
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize) (single : p.rest = [])
    (clearRun : FnLift.clobber_x emitted = ok cleared)
    (finish : after = { cleared with regs := cleared.regs.set 0#usize (some d) })
    (regs : emitted.regs = p.site.state.regs) (lay : emitted.lay = p.site.state.lay)
    (stack : emitted.hstack = p.site.state.hstack) (active : emitted.cur = some p.site.current)
    (fresh : p.site.state.val_types.val.length ≤ d.val)
    (rowAt : emitted.blocks.val[p.site.current.val]? = some nextRow)
    (holds : nextRow.instrs.val = p.site.prefixRow.instrs.val ++ [row]) (value : FullVal) :
    FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
      (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot p.site.entry.params.val d) value)).frame := by
  have oneX : 0 < p.site.state.lay.nx.val := lt_of_lt_of_le (show 0 < 3 by decide)
    (layoutWide runtime core real lifted folded s.frame t.frame p.setting p.site)
  obtain ⟨clearShape, clearLen, clearKept, clearX⟩ := LiftFrame.clobber_x_fields clearRun
  obtain ⟨next, nextIdx, emission⟩ :=
    p.site.lifted.emitsIn_successor p.site.emission p.site.active p.stopAt p.within dispatch
  have nextAt : after.blocks.val[p.site.current.val]? = some nextRow := by
    have same : after.blocks = emitted.blocks := by rw [finish, clearShape]
    rw [same]; exact rowAt
  have afterActive : after.cur = some p.site.current := by
    have same : after.cur = emitted.cur := by rw [finish, clearShape]
    rw [same]; exact active
  let dropped : FnLift := { p.site.state with regs := cleared.regs }
  have clearedLen : cleared.regs.val.length = p.site.state.regs.val.length := by rw [clearLen, regs]
  have droppedX : ∀ i < p.site.state.lay.nx.val, cleared.regs.val[i]? = some none := fun i lt =>
    clearX i (by rw [lay]; exact lt)
  have droppedKept : ∀ i, p.site.state.lay.nx.val ≤ i → cleared.regs.val[i]? = p.site.state.regs.val[i]? :=
    fun i le => by rw [clearKept i (by rw [lay]; exact le), regs]
  have droppedAgree : LiftFrame.RegistersAgree dropped p.site.entry.params.val s.frame.regs t.frame.regs := by
    obtain ⟨xs, ys, dxs, dys, fs, dfs⟩ := p.site.registers
    refine ⟨fun i lt id at_ => ?_, fun i lt id at_ => ?_, fun i lt id at_ => ?_, fun i lt id at_ => ?_,
      fun i lt id at_ => ?_, fun i lt id at_ => ?_⟩
    · exact absurd (at_.symm.trans (droppedX i lt)) (by simp)
    · exact ys i lt id ((droppedKept _ (Nat.le_add_right _ _)).symm.trans at_)
    · exact absurd (at_.symm.trans (droppedX i lt)) (by simp)
    · exact dys i lt id ((droppedKept _ (Nat.le_add_right _ _)).symm.trans at_)
    · exact fs i lt id ((droppedKept _ (by omega)).symm.trans at_)
    · exact dfs i lt id ((droppedKept _ (by omega)).symm.trans at_)
  have droppedBelow : RegistersBelow dropped := by
    intro i id at_
    by_cases lt : i < p.site.state.lay.nx.val
    · exact absurd (at_.symm.trans (droppedX i lt)) (by simp)
    · exact (ReadDone.start p.site).below i id ((droppedKept i (by omega)).symm.trans at_)
  have droppedSized : LiftFrame.RegistersSized dropped := by
    have w := p.site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    show cleared.regs.val.length = _ ∧ cleared.regs.val.length ≤ _
    rw [clearedLen]; exact w
  have layoutA : after.lay = dropped.lay := by
    have same : after.lay = emitted.lay := by rw [finish, clearShape]
    rw [same]; exact lay
  have writtenRegs : after.regs.val =
      dropped.regs.val.set ((LiftFrame.Register.x 0#u32).liftSlot dropped) (some d) := by
    rw [finish]
    simp [dropped, LiftFrame.Register.liftSlot]
  have stackA : after.hstack = p.site.state.hstack := by
    have same : after.hstack = emitted.hstack := by rw [finish, clearShape]
    rw [same]; exact stack
  have agree := LiftPrimDispatchSites.registers_write_fresh (value := value) (dst := .x 0#u32)
    (show (LiftFrame.Register.x 0#u32).inRange dropped by
      show (0#u32 : U32).val < p.site.state.lay.nx.val; exact oneX)
    (by simp [LiftFrame.Register.unaliased]) layoutA writtenRegs droppedSized droppedBelow fresh droppedAgree
  have targetPcA : t.advance.frame.point = { t.frame.point with
      pc := t.frame.point.pc + (nextRow.instrs.val.length - p.site.prefixRow.instrs.val.length) } := by
    show { t.frame.point with pc := t.frame.point.pc + 1 } = _
    rw [holds]
    simp
  have sizedA : LiftFrame.RegistersSized after := by
    have w := droppedSized
    unfold LiftFrame.RegistersSized at w ⊢
    rw [writtenRegs, List.length_set, layoutA]; exact w
  exact ⟨p.site.advance p.stopAt p.within dispatch nextIdx afterActive nextAt
    (by rw [nextIdx, skipZero]; exact p.next single) rfl targetPcA agree sizedA
    (LiftPrimDispatchSites.handlers_advance p.site.handlers stackA)⟩

private theorem keeps_self (st : FnLift) : LiftEmissionGrowth.Keeps (2 ^ 32) st st :=
  ⟨rfl, le_refl _, .refl _, ⟨fun _ v _ => by
    have : v.val < 2 ^ 32 := by scalar_tac
    omega, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl, List.prefix_rfl⟩

/-- **`send`** (20). -/
theorem send_opcode : OpcodeRuns .receive 20 := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨i, same, single, at_⟩ := placed_single p family (by decide)
  obtain rfl : i = .exec .send [.reg 0, .reg 1] [0] := by
    generalize p.ins.args.val = args at at_
    match args, at_ with
    | [], at_ => exact (Option.some.inj at_).symm
    | _ :: _, at_ => cases at_
  have fetched := p.fetched.trans (congrArg some same)
  obtain ⟨skip, after, dispatch, skipZero, run⟩ := message_run p .send rfl
  simp only [messageBody] at run
  unfold lowerSend at run
  obtain ⟨pid, st1, pidRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.checkedStep at pidRun
  obtain ⟨status, pidRead, pidRun⟩ := (bind_eq_ok _ _ _).mp pidRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pidRun)
  obtain ⟨msg, st2, msgRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.checkedStep at msgRun
  obtain ⟨status', msgRead, msgRun⟩ := (bind_eq_ok _ _ _).mp msgRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective msgRun)
  obtain ⟨edge, edged, excRun, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨⟨d, allocated⟩, allocate, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, sendRun, keepRun⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cleared, clearRun, finish⟩ := LiftBitInitSite.keep_x0_parts keepRun
  -- the edge and the fresh value
  obtain ⟨edgedShape, typesLe, _, rowsKept, noneIff⟩ := exception_edge_fields excRun (rows_fit p.site)
  have allocShape : allocated = { edged with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  have allocCur : allocated.cur = some p.site.current := by
    rw [allocShape]; change edged.cur = _; rw [edgedShape]; exact p.site.active
  have allocRow : allocated.blocks.val[p.site.current.val]? = some p.site.prefixRow := by
    rw [allocShape]; exact rowsKept _ _ p.site.prefixAt
  -- the row, whichever it is
  obtain ⟨row, emitRun, shape⟩ : ∃ row, FnLift.emit allocated row = ok emitted ∧
      match edge with
      | none => ∃ caught, row = .Send d pid msg caught
      | some e => ∃ m f args, Array.index_usize p.site.lifted.input.extra BeamcCore.Lift.ssa.program.XA_ERLANG = ok m ∧
          Array.index_usize p.site.lifted.input.extra BeamcCore.Lift.ssa.program.XA_SEND = ok f ∧
          row = .CallBif d m f args (some e) := by
    cases edge with
    | none =>
      simp only [emitSend, ssa.lift.send_instr, bind_ok] at sendRun
      exact ⟨_, sendRun, _, rfl⟩
    | some e =>
      simp only [emitSend] at sendRun
      obtain ⟨m, mAt, sendRun⟩ := (bind_eq_ok _ _ _).mp sendRun
      obtain ⟨f, fAt, sendRun⟩ := (bind_eq_ok _ _ _).mp sendRun
      simp only [lift, bind_ok] at sendRun
      exact ⟨_, sendRun, m, f, _, mAt, fAt, rfl⟩
  obtain ⟨instrs, emitShape, emitAt, holds⟩ := emit_at emitRun allocCur allocRow
  obtain ⟨clearShape, _, _, _⟩ := LiftFrame.clobber_x_fields clearRun
  have nextAt : after.blocks.val[p.site.current.val]? = some { p.site.prefixRow with instrs } := by
    have same : after.blocks = emitted.blocks := by rw [finish, clearShape]
    rw [same]; exact emitAt
  cases edge with
  | some e =>
    exfalso
    obtain ⟨m, f, args, mAt, fAt, rfl⟩ := shape
    obtain ⟨ids, updated, _, step, inRow, _, _⟩ := LiftB0BifCaught.FramePlacement.installed_at p.site p.setting.links
      (LiftSsaExt.module_function_at_of_callee (uniqueIds core real) p.site.linked) p.site.lifted.rows
      (original_row p dispatch (i := 0) nextAt holds rfl)
    obtain ⟨new, rfl⟩ := LiftB0BifCaught.set_instr_edge_callBif_some step
    obtain ⟨m', f', m0, f1, erlang, bang⟩ := LiftSendAtom.placed_send p.setting p.site
    have mSame : m = m' := by
      have h := array_entry mAt
      rw [show BeamcCore.Lift.ssa.program.XA_ERLANG.val = 0 by
        unfold BeamcCore.Lift.ssa.program.XA_ERLANG; rfl] at h
      exact Option.some.inj (h.symm.trans m0)
    have fSame : f = f' := by
      have h := array_entry fAt
      rw [show BeamcCore.Lift.ssa.program.XA_SEND.val = 1 by
        unfold BeamcCore.Lift.ssa.program.XA_SEND; rfl] at h
      exact Option.some.inj (h.symm.trans f1)
    subst mSame fSame
    exact LiftFamilySites.sendsUncaught_of_shape real p.shape p.site.fn p.site.lifted.installed p.site.row
      (List.mem_of_getElem? p.site.rowAt) d m f args new (List.mem_of_getElem? inRow) ⟨erlang, bang⟩
  | none =>
    obtain ⟨caught, rfl⟩ := shape
    -- no handler on either side
    have emptyStack : p.site.state.hstack.val = [] := noneIff.mp rfl
    have sourceClear : s.frame.handlers = [] := by
      have h := p.site.handlers.1
      rw [p.uncaught, emptyStack] at h
      simpa using h
    have targetClear : t.frame.handlers = [] := p.site.handlers.2.1
    -- the operands
    have wide : 3 ≤ p.site.state.lay.nx.val :=
      layoutWide runtime core real lifted folded s.frame t.frame p.setting p.site
    obtain ⟨x, xSource, xTarget⟩ := p.site.registers.mapped_defined_x (i := 0) (by omega) (reg_val_binding pidRead)
    obtain ⟨y, ySource, yTarget⟩ := p.site.registers.mapped_defined_x (i := 1) (by omega) (reg_val_binding msgRead)
    have srcsRead : [FullBeam.Src.reg 0, .reg 1].mapM (FullBeam.Src.read s.frame.regs) = some [x, y] := by
      simp [FullBeam.Src.read, xSource, ySource]
    have targetRead : [CoreToFullSsa.operand p.site.entry.params.val pid,
        CoreToFullSsa.operand p.site.entry.params.val msg].mapM (FullSsa.Operand.read t.frame.regs) = some [x, y] := by
      simp [CoreToFullSsa.operand, FullSsa.Operand.read, xTarget, yTarget]
    -- the linked row
    obtain ⟨body, lowered, code⟩ := first_row p dispatch nextAt holds rfl
    have lower : lifted.lowerInstr (.ofProgram core) p.site.fn p.site.base p.site.entry.params.val
        (.Send d pid msg caught) (CoreToFullSsa.programLink core real.funTable) =
        some (.reference (.prim ⟨.send, [CoreToFullSsa.operand p.site.entry.params.val pid,
          CoreToFullSsa.operand p.site.entry.params.val msg], [CoreToFullSsa.slot p.site.entry.params.val d], none⟩)) :=
      LiftSsaExt.Program.lower_reference rfl rfl
    obtain rfl := Option.some.inj (lowered.symm.trans lower)
    have sameModule : s.currentModule = t.currentModule := by
      show s.frame.point.modAtom = t.frame.point.modAtom
      rw [p.site.sourceMod, p.site.functionMod, p.site.targetPc]
    have evalOf (q : Process World) : (LiftSsaExt.Primitive.reference .send).eval runtime t.currentModule q [x, y] =
        Prim.send.eval runtime s.currentModule q [x, y] := by
      simp only [LiftSsaExt.Primitive.eval]
      rw [← sameModule]
    -- the value is fresh
    obtain ⟨_, _, _, valuesFit⟩ := LiftB0Test.dispatch_bounds p.site p.site.lifted.rows p.stopAt p.within dispatch
    have edgedBelow : edged.val_types.val.length < 2 ^ 32 := by
      have grown := (LiftEmissionGrowth.Worker.new_val _ _ (keeps_self edged) _ allocate).2.2.1
      have types : after.val_types = allocated.val_types := by rw [finish, clearShape, emitShape]
      rw [types] at valuesFit
      simp only [LiftEmissionGrowth.count] at grown
      omega
    obtain ⟨_, _, dVal⟩ := new_val_shape allocate edgedBelow
    have resume := x0_resume p dispatch skipZero single clearRun finish
      (by rw [emitShape, allocShape]; change edged.regs = _; rw [edgedShape])
      (by rw [emitShape, allocShape]; change edged.lay = _; rw [edgedShape])
      (by rw [emitShape, allocShape]; change edged.hstack = _; rw [edgedShape])
      (by rw [emitShape]; exact allocCur) (by rw [dVal]; exact typesLe) emitAt holds y
    -- the send returns the message or raises
    obtain ⟨p', left, eval | ⟨exc, eval⟩⟩ : ∃ p' left,
        Prim.send.eval runtime s.currentModule s.process [x, y] = .values [y] p' left ∨
          ∃ exc, Prim.send.eval runtime s.currentModule s.process [x, y] = .failed exc p' left := by
      have shape : Prim.send.eval runtime s.currentModule s.process [x, y] =
          (let (result, world) := runtime.send s.process.world s.process.pid x y
           match result with
           | .returned _ => .values [y] { s.process with world } [.evSend s.process.pid x y]
           | .raised exception => .failed exception { s.process with world }) := rfl
      rw [shape]
      generalize runtime.send s.process.world s.process.pid x y = sent
      obtain ⟨result, world⟩ := sent
      cases result with
      | returned _ => exact ⟨_, _, .inl rfl⟩
      | raised _ => exact ⟨_, _, .inr ⟨_, rfl⟩⟩
    · obtain ⟨q', evalT, sameT⟩ := eval_reds eval p.agree.process
      exact (ExecOutcome.ofValues fetched srcsRead eval rfl ⟨_, .placed p.site (.fallibleValues fetched srcsRead eval
        rfl (LiftBranchTrace.Prefix.refl runtime lifted t) code (.inl ⟨none, .reference _ _ _ _⟩) targetRead
        ((evalOf _).trans evalT) rfl sameT (by simp [FullSsa.bindResults]) resume)⟩).continuing
    · obtain ⟨q', evalT, sameT⟩ := fail_reds eval p.agree.process
      have sourceStep : LiftGuard.sourceStep runtime folded s =
          (({ s with process := p' } : State World).raise exc).prepend left := by
        rw [LiftGuard.source_fetch_reference runtime folded s fetched]
        simp only [FullBeam.exec, srcsRead, eval]
      exact ⟨_, .raising sourceClear targetClear sourceStep (LiftSsaExt.unhandled_primitive_step runtime lifted t code
        (.reference _ _ _ _) targetRead ((evalOf _).trans evalT)) rfl sameT⟩

end BeamcProofs.Top.LiftReceiveSend
