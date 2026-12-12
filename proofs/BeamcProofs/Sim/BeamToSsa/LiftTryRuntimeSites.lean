import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftTryRaiseSites
import BeamcProofs.Sim.BeamToSsa.LiftFrameAdvance
import BeamcProofs.Sim.BeamToSsa.LiftRelocMisc

/-! `build_stacktrace` (opcode 160) at a placed pair (G4 `try`).

The production lifter reads X0, appends `BuildStacktrace` as a one-result primitive without an
edge, clobbers the X bank and binds X0 to the result (`ssa/lift.rs`, `OP_BUILD_STACKTRACE`). The
primitive never fails, so the pair is a returning `LocalStepSite.fallibleValues` step: both sides
evaluate the same primitive on the same value, and the successor is placed after the appended row. -/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.BeamToSsa.LiftTryRaise

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open LiftMixed

variable {World : Type}

private theorem new_val_types {state after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (run : FnLift.new_val state ty = ok (id, after)) :
    after.val_types.val = state.val_types.val ++ [ty] := by
  unfold FnLift.new_val at run
  obtain ⟨types, pushed, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨last, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact BeamcProofs.Ssa.push_ok _ _ _ pushed

open private rewriteX0 miscBody miscUnit misc_dispatch_eq from BeamcProofs.Sim.BeamToSsa.LiftRelocMisc in
/-- The production dispatch of `build_stacktrace`: read X0, emit the primitive, clobber X, bind X0. -/
theorem build_stacktrace_parts {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 160#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ (v dst : ssa.ValId) (emitted cleared : FnLift) (old : Option ssa.ValId)
      (write : Option ssa.ValId → alloc.vec.Vec (Option ssa.ValId)),
      FnLift.reg_val state input 0#u32 index = ok (.Ok v) ∧
      FnLift.prim1 state .BuildStacktrace (LiftLiteral.oneValue v) .Term none = ok (dst, emitted) ∧
      FnLift.clobber_x emitted = ok cleared ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId)) cleared.regs 0#usize =
        ok (old, write) ∧
      after = { cleared with regs := write (some dst) } := by
  rw [misc_dispatch_eq .buildStacktrace state input found opcode (fun clause => by cases clause)] at run
  simp only [miscBody, miscUnit, rewriteX0] at run
  obtain ⟨_, mid, unitRun, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨skipEq, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨v, ready, checked, body⟩ := LiftLiteral.lift_continue_success unitRun
  unfold LiftLiteral.checkedStep at checked
  obtain ⟨status, regRun, checked⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp checked
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective checked)
  obtain ⟨⟨dst, emitted⟩, primRun, keep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  unfold LiftLiteral.keepX0 at keep
  obtain ⟨cleared, clear, keep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp keep
  obtain ⟨⟨old, write⟩, indexed, keep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp keep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective keep)
  exact ⟨(core.result.Result.Ok.inj skipEq).symm, v, dst, emitted, cleared, old, write, regRun, primRun, clear,
    indexed, rfl⟩

open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed in
/-- **`build_stacktrace` at a placed pair**, from the production dispatch: a returning
`fallibleValues` step. `wide` is G3b `FramePlacement.layoutWide` (X0 is an X register). -/
theorem build_stacktrace_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 160#u16)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : DispatchReads site after) (wide : 3 ≤ site.state.lay.nx.val)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .buildStacktrace [.reg 0] [0])))
    {raw : FullVal} (value : s.frame.regs 0 = some raw) :
    LocalStepSite runtime source program s t site := by
  have parts := build_stacktrace_parts bytecode opcode dispatch
  obtain ⟨rfl, v, dst, emitted, cleared, old, write, regRun, primRun, clear, indexed, afterEq⟩ := parts
  have binding := BeamcProofs.Top.LiftReadPrefix.reg_val_binding regRun
  -- the primitive row
  unfold FnLift.prim1 at primRun
  obtain ⟨⟨dst', allocated⟩, allocRun, primRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp primRun
  obtain ⟨instruction, built, primRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp primRun
  obtain ⟨emittedState, emitRun, primRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp primRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective primRun.symm)
  obtain ⟨dsts, rfl, dstsEq⟩ := LiftControl.result_primitive_spec built
  have allocatedShape := LiftRegisters.value_allocation_shape allocRun
  have allocatedTypes := new_val_types allocRun
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields emitRun
  obtain ⟨clearedShape, clearedWidth, clearedHigh, clearedLow⟩ := LiftFrame.clobber_x_fields clear
  have allocatedCur : allocated.cur = site.state.cur := by rw [allocatedShape]
  have allocatedRegs : allocated.regs = site.state.regs := by rw [allocatedShape]
  have allocatedBlocks : allocated.blocks = site.state.blocks := by rw [allocatedShape]
  have emittedRegs : emitted.regs = site.state.regs := by rw [emittedShape]; exact allocatedRegs
  have emittedCur : emitted.cur = site.state.cur := by rw [emittedShape]; exact allocatedCur
  have emittedLay : emitted.lay = site.state.lay := by rw [emittedShape, allocatedShape]
  have afterTypes : after.val_types = allocated.val_types := by
    rw [afterEq, clearedShape, emittedShape]
  have afterLay : after.lay = site.state.lay := by
    rw [afterEq, clearedShape, emittedShape, allocatedShape]
  have afterHstack : after.hstack = site.state.hstack := by
    rw [afterEq, clearedShape, emittedShape, allocatedShape]
  have afterCur : after.cur = some site.current := by
    rw [afterEq, clearedShape, emittedCur]; exact site.active
  have stateFits : site.state.val_types.val.length < 2 ^ 32 := by
    have := reads.valuesFit
    rw [afterTypes, allocatedTypes, List.length_append] at this
    simp at this
    omega
  obtain ⟨_, _, dstVal⟩ := BeamcProofs.Top.LiftReadPrefix.new_val_shape allocRun stateFits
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
  -- the step
  let entry := site.entry.params.val
  let result := (unpackStacktrace raw).2
  have xAgree := site.registers.1 0 (by omega) v binding
  have targetRead : [CoreToFullSsa.operand entry v].mapM (FullSsa.Operand.read t.frame.regs) = some [raw] := by
    simp only [List.mapM_cons, List.mapM_nil, CoreToFullSsa.operand, FullSsa.Operand.read]
    rw [← xAgree, value]
    rfl
  have registers : LiftFrame.RegistersAgree after entry (s.frame.regs.write 0 result)
      (t.frame.regs.write (CoreToFullSsa.slot entry dst) result) := by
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
      have below := reads.below _ _ bound
      have distinct : CoreToFullSsa.slot entry dst ≠ CoreToFullSsa.slot entry id := by
        intro same
        have := CoreToFullSsa.slot_injective entry same
        rw [← this] at below
        omega
      simp only [RegFile.write, show ¬ (0 = 1024 + i) by omega, ite_false, distinct]
      exact kept
  obtain ⟨next, width, _⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have nextPc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1) := by
    rw [width]; simpa using offset
  have placed := site.advance stopAt within dispatch (s' := (s.advance.withRegs (s.frame.regs.write 0 result)).frame)
    (t' := (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot entry dst) result)).frame)
    width afterCur nextAt nextPc rfl
    (by simp [State.advance, State.atPc, State.withRegs, appended])
    registers ⟨by rw [afterWidth, afterLay]; exact sized.1, by rw [afterWidth]; exact sized.2⟩
    (by
      have handlers := site.handlers
      unfold FrameHandlersAgree at handlers ⊢
      rw [afterHstack]
      simpa [State.advance, State.atPc, State.withRegs, caughtPayload] using handlers)
  have lowered : CoreToFullSsa.instr site.fn site.base entry (.Prim dsts .BuildStacktrace (LiftLiteral.oneValue v) none)
      (CoreToFullSsa.programLink core) =
      some (.prim ⟨.buildStacktrace, [CoreToFullSsa.operand entry v], [CoreToFullSsa.slot entry dst], none⟩) := by
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim, dstsEq, LiftLiteral.oneValue]
    rfl
  have fetched := site.appended_fetch projected unique fits stopAt within dispatch nextAt appended
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl) lowered
  refine .fallibleValues (op := .buildStacktrace) (fail := none) (top := .reference .buildStacktrace)
    (targetFail := none) (args := [raw]) (results := [result]) (ready := t)
    (sourceRegs := s.frame.regs.write 0 result)
    (targetRegs := t.frame.regs.write (CoreToFullSsa.slot entry dst) result) sourceAt (by simp [FullBeam.Src.read, value]) rfl rfl (LiftBranchTrace.Prefix.refl runtime program t)
    fetched (.reference _ _ _ _) targetRead rfl rfl process (by simp [FullSsa.bindResults]) ⟨placed⟩

/-! ### `raw_raise` (opcode 161)

The production lifter reads X0..X2, resolves the exception edge, appends `RawRaise` as a one-result
primitive with that edge, and binds X0 to the result (`OP_RAW_RAISE`). With a valid class the
primitive raises; otherwise it returns `badarg` into X0. -/

open private evalIndependent exceptionClass from BeamcProofs.Spec.FullPrim in
/-- `raw_raise` either raises one exception or returns `badarg`, whatever the process. -/
theorem raw_raise_outcome (runtime : Runtime World) (vc vr vt : FullVal) :
    (∃ exc : Exception, ∀ (m : Nat) (p : Process World),
      Prim.rawRaise.eval runtime m p [vc, vr, vt] = .failed exc p []) ∨
    (∀ (m : Nat) (p : Process World), Prim.rawRaise.eval runtime m p [vc, vr, vt] = .values [.atom atomBadarg] p []) := by
  have unfolded : ∀ (m : Nat) (p : Process World), Prim.rawRaise.eval runtime m p [vc, vr, vt] =
      match exceptionClass vc with
      | some cls => .failed ⟨cls, vr, (unpackStacktrace vt).2⟩ p
      | none => .values [.atom atomBadarg] p := fun _ _ => rfl
  cases h : exceptionClass vc with
  | some cls => exact .inl ⟨_, fun m p => by rw [unfolded, h]⟩
  | none => exact .inr fun m p => by rw [unfolded, h]

private theorem prim1_parts {state emitted : FnLift} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {edge : Option ssa.BlockId} {dst : ssa.ValId} {current : U32}
    (run : FnLift.prim1 state op args .Term edge = ok (dst, emitted))
    (active : state.cur = some current)
    (fits : emitted.val_types.val.length < 2 ^ 32) :
    ∃ (dsts : alloc.vec.Vec ssa.ValId) (instrs : alloc.vec.Vec ssa.SsaInstr) (row : ssa.SsaBlock),
      state.blocks.val[current.val]? = some row ∧ dsts.val = [dst] ∧ dst.val = state.val_types.val.length ∧
      emitted.val_types.val = state.val_types.val ++ [.Term] ∧
      emitted.regs = state.regs ∧ emitted.cur = state.cur ∧ emitted.lay = state.lay ∧
      emitted.hstack = state.hstack ∧
      emitted.blocks.val[current.val]? = some { row with instrs } ∧
      emitted.blocks.val.length = state.blocks.val.length ∧
      instrs.val = row.instrs.val ++ [.Prim dsts op args edge] := by
  unfold FnLift.prim1 at run
  obtain ⟨⟨dst', allocated⟩, allocRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨instruction, built, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨emittedState, emitRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run.symm)
  obtain ⟨dsts, rfl, dstsEq⟩ := LiftControl.result_primitive_spec built
  have allocatedShape := LiftRegisters.value_allocation_shape allocRun
  have allocatedTypes := new_val_types allocRun
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields emitRun
  have emittedTypes : emitted.val_types = allocated.val_types := by rw [emittedShape]
  have stateFits : state.val_types.val.length < 2 ^ 32 := by
    rw [emittedTypes, allocatedTypes, List.length_append] at fits; simp at fits; omega
  obtain ⟨_, _, dstVal⟩ := BeamcProofs.Top.LiftReadPrefix.new_val_shape allocRun stateFits
  have allocatedCur : allocated.cur = state.cur := by rw [allocatedShape]
  have allocatedBlocks : allocated.blocks = state.blocks := by rw [allocatedShape]
  rw [allocatedCur, active] at emittedBlocks
  obtain ⟨row, instrs, found, updated, appended⟩ := emittedBlocks
  rw [allocatedBlocks] at found
  refine ⟨dsts, instrs, row, found, dstsEq, dstVal, by rw [emittedTypes, allocatedTypes], by rw [emittedShape, allocatedShape],
    by rw [emittedShape, allocatedShape], by rw [emittedShape, allocatedShape], by rw [emittedShape, allocatedShape],
    ?_, by rw [updated, List.length_set, allocatedBlocks], appended⟩
  rw [updated, allocatedBlocks]
  simp [(List.getElem?_eq_some_iff.mp found).1]

open private runtime_raise_dispatch_body rawRaiseBody runtimeRaiseBody from BeamcProofs.Sim.BeamToSsa.LiftRelocMore in
/-- The production dispatch of `raw_raise`. -/
theorem raw_raise_parts {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 161#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId) (ready : FnLift)
      (dst : ssa.ValId) (emitted : FnLift),
      FnLift.x_args state input 3#u32 index = ok (.Ok args) ∧
      FnLift.exc_edge state input index = ok (.Ok edge, ready) ∧
      FnLift.prim1 ready .RawRaise args .Term edge = ok (dst, emitted) ∧
      0 < emitted.regs.val.length ∧
      after = { emitted with regs := emitted.regs.set 0#usize (some dst) } := by
  obtain ⟨raised, rfl⟩ := runtime_raise_dispatch_body (raw := true) found (by rw [opcode]; rfl) run
  simp only [runtimeRaiseBody, ite_true, rawRaiseBody] at raised
  obtain ⟨status, collected, raised⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp raised
  obtain ⟨args, initial, read, raised⟩ := LiftLiteral.lift_continue_success raised
  obtain ⟨⟨rfl⟩, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  obtain ⟨edge, ready, resolved, raised⟩ := LiftLiteral.lift_continue_success raised
  obtain ⟨⟨dst, emitted⟩, primitive, raised⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp raised
  obtain ⟨⟨_, put⟩, writable, raised⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp raised
  obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ writable
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective raised)
  exact ⟨rfl, args, edge, ready, dst, emitted, collected, resolved, primitive, inside, rfl⟩

open private collected_args collected_bindings from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites in
/-- The three X operands `raw_raise` collects read as the source's X0..X2 on the target. -/
theorem raw_raise_operands {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t)
    (wide : 3 ≤ site.state.lay.nx.val) {input : LiftInput} {index : Usize} {args : alloc.vec.Vec ssa.ValId}
    (run : FnLift.x_args site.state input 3#u32 index = ok (.Ok args))
    {vc vr vt : FullVal} (v0 : s.regs 0 = some vc) (v1 : s.regs 1 = some vr) (v2 : s.regs 2 = some vt) :
    (args.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read t.regs) =
      some [vc, vr, vt] := by
  obtain ⟨len, bound⟩ := collected_bindings (collected_args run)
  have len3 : args.val.length = 3 := by rw [len]; rfl
  obtain ⟨a0, a1, a2, shape⟩ := List.length_eq_three.mp len3
  have b0 : site.state.regs.val[0]? = some (some a0) := by
    simpa only [BeamcProofs.Ssa.deref_val] using bound 0 a0 (by simp [shape])
  have b1 : site.state.regs.val[1]? = some (some a1) := by
    simpa only [BeamcProofs.Ssa.deref_val] using bound 1 a1 (by simp [shape])
  have b2 : site.state.regs.val[2]? = some (some a2) := by
    simpa only [BeamcProofs.Ssa.deref_val] using bound 2 a2 (by simp [shape])
  have r0 := site.registers.1 0 (by omega) a0 b0
  have r1 := site.registers.1 1 (by omega) a1 b1
  have r2 := site.registers.1 2 (by omega) a2 b2
  simp only [shape, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, CoreToFullSsa.operand,
    FullSsa.Operand.read]
  rw [← r0, ← r1, ← r2, v0, v1, v2]
  rfl

/-- After `raw_raise` returns, only X0 changed: it holds the fresh result on both sides. -/
private theorem registers_after_x0 {state after : FnLift} {entry : List ssa.ValId} {source target : RegFile}
    {dst : ssa.ValId} (agree : LiftFrame.RegistersAgree state entry source target)
    (below : ∀ (i : Nat) (id : ssa.ValId), state.regs.val[i]? = some (some id) → id.val < dst.val)
    (wide : 0 < state.lay.nx.val) (lay : after.lay = state.lay) (inside : 0 < state.regs.val.length)
    (regs : after.regs.val = state.regs.val.set 0 (some dst)) (value : FullVal) :
    LiftFrame.RegistersAgree after entry (source.write 0 value)
      (target.write (CoreToFullSsa.slot entry dst) value) := by
  have distinct : ∀ (i : Nat) (id : ssa.ValId), state.regs.val[i]? = some (some id) →
      CoreToFullSsa.slot entry dst ≠ CoreToFullSsa.slot entry id := by
    intro i id bound same
    have := CoreToFullSsa.slot_injective entry same
    have := below i id bound
    rw [‹dst = id›] at this
    omega
  constructor
  · intro i bounded id bound
    rw [regs] at bound
    rw [lay] at bounded
    by_cases zero : i = 0
    · subst zero
      rw [List.getElem?_set_self inside] at bound
      obtain rfl : dst = id := Option.some.inj (Option.some.inj bound)
      simp [RegFile.write]
    · rw [List.getElem?_set_ne (Ne.symm zero)] at bound
      have kept := agree.1 i bounded id bound
      simp only [RegFile.write, show ¬ (0 = i) by omega, ite_false, distinct i id bound]
      exact kept
  · intro i bounded id bound
    rw [lay] at bounded
    rw [regs, lay, List.getElem?_set_ne (by omega)] at bound
    have kept := agree.2 i bounded id bound
    simp only [RegFile.write, show ¬ (0 = 1024 + i) by omega, ite_false, distinct _ id bound]
    exact kept

open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed in
/-- **`raw_raise` at a placed pair**, from the production dispatch, with or without a handler: a
valid class raises (`RaiseTarget.saved` / `current`); any other value returns `badarg` into X0
(`LocalStepSite.fallibleValues` / `caughtValues`). -/
theorem raw_raise_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 161#u16)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : DispatchReads site after) (caughtKind : CaughtKindAt site after)
    (wide : 3 ≤ site.state.lay.nx.val)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (uncaught : s.frame.caught = none)
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec .rawRaise [.reg 0, .reg 1, .reg 2] [0])))
    {vc vr vt : FullVal} (v0 : s.frame.regs 0 = some vc) (v1 : s.frame.regs 1 = some vr)
    (v2 : s.frame.regs 2 = some vt) :
    ContinuingSite runtime source program core s t := by
  obtain ⟨rfl, args, edge, ready, dst, emitted, xRun, edgeRun, primRun, x0Slot, afterEq⟩ :=
    raw_raise_parts bytecode opcode dispatch
  have targetRead := raw_raise_operands site wide xRun v0 v1 v2
  have sourceRead : [FullBeam.Src.reg 0, .reg 1, .reg 2].mapM (FullBeam.Src.read s.frame.regs) = some [vc, vr, vt] := by
    simp [FullBeam.Src.read, v0, v1, v2]
  obtain ⟨readyEq, readyTypes, _, readyRows, readyLonger, edgeNone⟩ := exc_edge_grows edgeRun
  have readyActive : ready.cur = some site.current := by rw [readyEq]; exact site.active
  have readyRegs : ready.regs = site.state.regs := by rw [readyEq]
  have readyLay : ready.lay = site.state.lay := by rw [readyEq]
  have readyHstack : ready.hstack = site.state.hstack := by rw [readyEq]
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have afterGrows : after.blocks.val.length ≤ site.lifted.emitted.blocks.val.length :=
    (site.lifted.emitsIn_retained emission).length_le
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have afterTypes : after.val_types = emitted.val_types := by rw [afterEq]
  have emittedFits : emitted.val_types.val.length < 2 ^ 32 := by rw [← afterTypes]; exact reads.valuesFit
  obtain ⟨dsts, instrs, row, rowFound, dstsEq, dstVal, _, emittedRegs, emittedCur, emittedLay, emittedHstack,
    emittedRow, emittedLen, appended⟩ := prim1_parts primRun readyActive emittedFits
  have afterBlocks : after.blocks = emitted.blocks := by rw [afterEq]
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    rw [afterBlocks, emittedLen] at afterGrows
    omega
  rw [readyRows rowsFit _ _ site.prefixAt] at rowFound
  obtain rfl := Option.some.inj rowFound
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [afterBlocks]; exact emittedRow
  have afterCur : after.cur = some site.current := by
    rw [afterEq]; exact emittedCur.trans readyActive
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.Prim dsts .RawRaise args edge) := by
    obtain ⟨final, atFinal, _, ⟨rest, complete⟩⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    rw [← complete]
    change (instrs.val ++ rest)[_]? = _
    rw [appended, List.append_assoc]
    simp
  -- the successor placement once X0 holds the result
  let entry := site.entry.params.val
  have belowDst : ∀ (i : Nat) (id : ssa.ValId), site.state.regs.val[i]? = some (some id) → id.val < dst.val := by
    intro i id bound
    have := reads.below i id bound
    have := readyTypes.length_le
    omega
  have afterRegs : after.regs.val = site.state.regs.val.set 0 (some dst) := by
    rw [afterEq, alloc.vec.Vec.set_val_eq, emittedRegs, readyRegs]; rfl
  have afterLay : after.lay = site.state.lay := by
    rw [afterEq]; exact emittedLay.trans readyLay
  have afterHstack : after.hstack = site.state.hstack := by
    rw [afterEq]; exact emittedHstack.trans readyHstack
  have x0Inside : 0 < site.state.regs.val.length := by
    rw [← readyRegs, ← emittedRegs]; exact x0Slot
  have afterWidth : after.regs.val.length = site.state.regs.val.length := by
    rw [afterRegs, List.length_set]
  have placedAfter : ∀ value : FullVal, FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
      (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot entry dst) value)).frame := fun value =>
    ⟨site.advance stopAt within dispatch (s' := (s.advance.withRegs (s.frame.regs.write 0 value)).frame)
      (t' := (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot entry dst) value)).frame)
      width afterCur nextAt (by rw [width]; simpa [State.advance, State.atPc, State.withRegs] using offset) rfl
      (by simp [State.advance, State.atPc, State.withRegs, appended])
      (registers_after_x0 site.registers belowDst (by omega) afterLay x0Inside afterRegs value)
      ⟨by rw [afterWidth, afterLay]; exact site.registerWidth.1, by rw [afterWidth]; exact site.registerWidth.2⟩
      (by
        have handlers := site.handlers
        unfold FrameHandlersAgree at handlers ⊢
        rw [afterHstack]
        simpa [State.advance, State.atPc, State.withRegs, caughtPayload] using handlers)⟩
  cases edge with
  | none =>
    have empty : site.state.hstack.val = [] := edgeNone.mp rfl
    have sourceClear := handlers_clear_of_hstack_empty site.handlers empty
    have lowered : CoreToFullSsa.instr site.fn site.base entry (.Prim dsts .RawRaise args none)
        (CoreToFullSsa.programLink core) =
        some (.prim ⟨.rawRaise, args.val.map (CoreToFullSsa.operand entry), [CoreToFullSsa.slot entry dst], none⟩) := by
      simp [CoreToFullSsa.instr, CoreToFullSsa.prim, dstsEq]
      rfl
    have fetched := site.appended_fetch projected unique fits stopAt within dispatch nextAt appended
      (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl) lowered
    rcases raw_raise_outcome runtime vc vr vt with ⟨exc, raises⟩ | returns
    · have sourceSite := LiftBranchTrace.RaiseSource.runtimeRaise (runtime := runtime) (kind := .rawRaise)
        (exc := exc) sourceAt sourceRead (raises _ _)
      exact .raiseSite sourceSite (.saved (LiftBranchTrace.Prefix.refl runtime program t) sourceClear
        site.handlers.2.1 (.primitive (op := .reference .rawRaise) (values := [vc, vr, vt]) fetched
          (.reference _ _ _ _) targetRead (raises _ _)))
    · exact .placed site (.fallibleValues (op := .rawRaise) (fail := none) (top := .reference .rawRaise)
        (targetFail := none) (args := [vc, vr, vt]) (results := [.atom atomBadarg]) (ready := t)
        (sourceRegs := s.frame.regs.write 0 (.atom atomBadarg))
        (targetRegs := t.frame.regs.write (CoreToFullSsa.slot entry dst) (.atom atomBadarg))
        sourceAt sourceRead (returns _ _) rfl (LiftBranchTrace.Prefix.refl runtime program t) fetched
        (.reference _ _ _ _) targetRead (returns _ _) rfl process (by simp [FullSsa.bindResults])
        (placedAfter _))
  | some installedEdge =>
    cases sourceHandlers : s.frame.handlers with
    | nil =>
      exfalso
      have paired := site.handlers.1
      rw [sourceHandlers, uncaught] at paired
      simp only [Option.map_none, Option.toList_none, List.nil_append, List.forall₂_nil_left_iff,
        List.reverse_eq_nil_iff] at paired
      cases edgeNone.mpr paired
    | cons handler outer =>
    have located := LiftSsaExt.module_function_at_of_callee unique site.linked
    obtain ⟨installed, body, rowAt, primLowered, primFetched⟩ :=
      fetch_edge_instruction site projected located fits primAt
    obtain ⟨landing, landingAt, kindEq⟩ := caughtKind handler outer sourceHandlers 0 dsts .RawRaise args installed
      rowAt ⟨_, nextAt, by simp [appended]⟩
    have bodyEq := caught_runtime_lowered (raw := true) projected site.lifted.installed located primLowered landingAt
    rw [bodyEq] at primFetched
    have fetched : program.fetch t.frame.point = some (.caughtPrimitive (.reference .rawRaise)
        (args.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) landing) := by
      simpa using primFetched
    rcases raw_raise_outcome runtime vc vr vt with ⟨exc, raises⟩ | returns
    · have sourceSite := LiftBranchTrace.RaiseSource.runtimeRaise (runtime := runtime) (kind := .rawRaise)
        (exc := exc) sourceAt sourceRead (raises _ _)
      exact .raiseSite sourceSite (.current (LiftBranchTrace.Prefix.refl runtime program t) sourceHandlers
        site.handlers.2.1 (.caught (op := .reference .rawRaise) (values := [vc, vr, vt]) fetched targetRead
          (raises _ _)) kindEq)
    · exact .placed site (.caughtValues (op := .rawRaise) (top := .reference .rawRaise) (handler := landing)
        (args := [vc, vr, vt]) (results := [.atom atomBadarg]) (ready := t)
        (sourceRegs := s.frame.regs.write 0 (.atom atomBadarg))
        (targetRegs := t.frame.regs.write (CoreToFullSsa.slot entry dst) (.atom atomBadarg))
        sourceAt sourceRead (returns _ _) rfl (LiftBranchTrace.Prefix.refl runtime program t) fetched
        targetRead (returns _ _) rfl process (by simp [FullSsa.bindResults, dstsEq]) (placedAfter _))
