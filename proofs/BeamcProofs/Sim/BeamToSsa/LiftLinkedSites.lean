import BeamcProofs.Sim.BeamToSsa.LiftEdgeLabel

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput lift_function)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (Segment eraseInternalEvents eraseInternalEvents_append)
open ProgramSimulation (Steps)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- Closing the active block fixes the output of that scheduled block.
Later scheduled blocks start from this actual output. -/
theorem LinkedLift.emitsIn_terminator {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index skip : Usize} {state after : FnLift}
    {current : U32} {stop : Usize}
    (emission : lifted.emitsIn block index state)
    (active : state.cur = some current) (stopAt : state.bend.val[block.val]? = some stop)
    (within : index < stop)
    (dispatch : FnLift.lift_instr state lifted.input index block = ok (.Ok skip, after))
    (closed : after.cur = none) :
    ∃ next : Usize, next.val = block.val + 1 ∧
      LiftCfgSim.FunctionEmissionSteps lifted.input (after, next) (lifted.emitted, lifted.stop) := by
  obtain ⟨index', _, next, blockIn, blockOut, start, finish, path, blockRun, width, suffix,
    initialized, before, remaining, last⟩ := lifted.emitsIn_successor emission active stopAt within dispatch
  obtain rfl := remaining.closed closed
  change LiftCfgSim.blockBody lifted.input block (after, index') = _ at last
  rw [LiftCfgSim.blockBody_closed closed] at last
  obtain ⟨_, _, final⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp last
  obtain same := (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective final))).2
  change after = blockOut at same
  exact ⟨next, width, by rwa [same]⟩

theorem LinkedLift.jump_site {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {external : Exports} {target : LiftSsaExt.Program}
    (projected : LiftSsaExt.program core external funIndex = some target)
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {i j : Nat} {original destination : ssa.SsaBlock} {dst : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId}
    (row : lifted.emitted.blocks.val[i]? = some original)
    (reached : LiftReachability.Reachable lifted.emitted.blocks i)
    (term : original.term = .Jump dst args) (destIndex : j = dst.val)
    (destRow : lifted.emitted.blocks.val[j]? = some destination)
    (destReached : LiftReachability.Reachable lifted.emitted.blocks j) :
    ∃ (base : Nat) (entry : ssa.SsaBlock) (dense dest : U32) (final finalDest : ssa.SsaBlock),
      f.blocks.val[dense.val]? = some final ∧ f.blocks.val[dest.val]? = some finalDest ∧
      finalDest.params = destination.params ∧
      target.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base dense.val + final.instrs.val.length⟩ =
        some (.reference (.control (.condBr (.constant (.bool true))
          ⟨CoreToFullSsa.blockPc f base dest.val, (destination.params.val.zip args.val).map
            (fun (d, a) => (CoreToFullSsa.slot entry.params.val d, CoreToFullSsa.operand entry.params.val a))⟩
          ⟨CoreToFullSsa.blockPc f base dest.val, (destination.params.val.zip args.val).map
            (fun (d, a) => (CoreToFullSsa.slot entry.params.val d, CoreToFullSsa.operand entry.params.val a))⟩))) := by
  obtain ⟨_, ids, _, _, _, _, _, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits lifted.compaction
  obtain ⟨dense, moved, final, _, _, _, remapped, finalRow, _, _, finalTerm, _⟩ :=
    retained i original row reached
  obtain ⟨dest, _, finalDest, _, destId, _, _, finalDestRow, _, params, _, _⟩ :=
    retained j destination destRow destReached
  obtain ⟨base, entry, codeTerm, _, translated, atCode, _⟩ :=
    LiftSsaExt.linked_row projected lifted.installed finalRow
  have remappedTerm := remapped.2.2.2
  rw [term] at remappedTerm
  obtain ⟨newId, numbered, newTerm⟩ := LiftEdges.remap_jump remappedTerm
  rw [BeamcProofs.Ssa.deref_val] at numbered
  rw [← destIndex, destId] at numbered
  obtain rfl := Option.some.inj numbered
  rw [finalTerm, newTerm] at translated
  by_cases arity : destination.params.val.length = args.val.length
  · simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, CoreToFullSsa.edge, finalDestRow, params, arity] at translated
    obtain rfl := translated
    exact ⟨base, entry, dense, dest, final, finalDest, finalRow, finalDestRow, params, atCode⟩
  · simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, CoreToFullSsa.edge, finalDestRow, params, arity] at translated

/-- The integer arithmetic instruction is fetched from its real emitted
position even when comparisons elsewhere require the extended projection. -/
theorem LinkedLift.arithmetic_site {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {external : Exports} {target : LiftSsaExt.Program}
    (projected : LiftSsaExt.program core external funIndex = some target)
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {i offset : Nat} {original : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {kind : ssa.lift.ArithmeticOp} {dst lhs rhs : ssa.ValId} {m n : U32}
    {args : alloc.vec.Vec ssa.ValId}
    (row : lifted.emitted.blocks.val[i]? = some original)
    (reached : LiftReachability.Reachable lifted.emitted.blocks i)
    (read : original.instrs.val[offset]? = some instruction)
    (emitted : ssa.lift.bif_instr dst m n args none (some kind) = ok instruction)
    (arguments : args.val = [lhs, rhs]) (typed : f.val_types.val[dst.val]? = some .Term) :
    ∃ (pc : Nat) (entry : List ssa.ValId), target.fetch ⟨f.mod_atom.val, pc⟩ = some (.reference
      (.prim ⟨LiftControl.arithmeticPrim kind, [CoreToFullSsa.operand entry lhs,
        CoreToFullSsa.operand entry rhs], [CoreToFullSsa.slot entry dst], none⟩)) := by
  have noEdge := LiftControl.arithmetic_emission emitted arguments
  have noException : ssa.verify.instr_edge instruction = ok none := by
    rw [noEdge]
    cases kind <;> rfl
  obtain ⟨dense, final, shift, atRow, _, atIndex⟩ :=
    LiftCfgSim.compacted_instruction fits lifted.compaction row reached read noException
  obtain ⟨base, entry, _, _, _, _, atBody⟩ := LiftSsaExt.linked_row projected lifted.installed atRow
  obtain ⟨actual, translated, placed⟩ := atBody (offset + shift) instruction atIndex
  rw [LiftSsaExt.Program.lower_reference (target := target) (LiftControl.arithmetic_projection f base entry.params.val
    (CoreToFullSsa.programLink core funIndex) dst lhs rhs m n args kind instruction emitted arguments typed) noException] at translated
  exact ⟨_, entry.params.val, (Option.some.inj translated).symm ▸ placed⟩

theorem source_type_guard (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (before : State World) {test : LiftGuard.SourceGuard} {value : FullVal}
    {link : Frontend.Linkage} {module : beam.BeamModule} {literals : List (Option FullVal)}
    (projected : LiftGuard.projectSource link module literals = some source)
    (fetched : source.fetch before.frame.point = some (.guard test))
    (read : test.subject.read before.frame.regs = some value)
    (defined : test.guard.defined value = true) :
    ∃ passes : Bool,
      (∀ (caller : Nat) (proc : Process World),
        test.guard.primitive.eval runtime caller proc [value] = .values [.bool passes] proc []) ∧
      LiftGuard.sourceStep runtime source before =
        if passes then .next [] before.advance else jump runtime before test.failure := by
  have castSound := LiftGuard.project_source_guard_cast projected fetched
  cases source with
  | reference old => simp [LiftGuard.SourceProgram.fetch, Option.map_eq_some_iff] at fetched
  | extended tables code =>
    have step : LiftGuard.sourceStep runtime (.extended tables code) before = test.step runtime before := by
      simp only [LiftGuard.sourceStep, State.currentModule]
      rw [show (code before.frame.point.modAtom)[before.frame.point.pc]? = _ from fetched]
    refine ⟨test.guard.test value, fun caller proc => test.guard.target_eval castSound runtime caller proc value defined, ?_⟩
    simp [step, LiftGuard.SourceGuard.step, read, defined]

/-- Entering a compiled callee installs the same positional arguments in
both machines. The production entry binder justifies the SSA names of
those arguments and leaves the previously empty Y bank unbound. -/
theorem call_entry_register_agreement {state : FnLift} {entry : U32} {params : Slice ssa.ValId}
    {blocks : Slice ssa.SsaBlock} {regs : Slice (Option ssa.ValId)} {cur : Option U32}
    (started : ssa.lift.start_entry (alloc.vec.Vec.deref state.blocks)
      (alloc.vec.Vec.deref state.regs) state.cur entry params = ok (blocks, regs, cur))
    (width : params.val.length ≤ state.lay.nx.val) (distinct : params.val.Nodup)
    (empty : ∀ (i : Nat) (id : ssa.ValId), state.regs.val[i]? ≠ some (some id))
    (values : List FullVal) (enough : params.val.length ≤ values.length) :
    LiftFrame.RegistersAgree
      { state with
        blocks := alloc.slice.Slice.into_vec blocks
        regs := alloc.slice.Slice.into_vec regs
        cur := cur }
      params.val (fun i => values[i]?) (fun i => values[i]?) := by
  have bindings := LiftLiteral.start_entry_register_bindings started
  have binding : ∀ i id, regs.val[i]? = some (some id) →
      ∃ w : i < params.val.length, params.val[i] = id := by
    intro i valueId found
    by_cases within : i < params.val.length
    · rw [bindings i, ite_eq_left within, List.getElem?_eq_getElem within] at found
      exact ⟨within, Option.some.inj (Option.some.inj found)⟩
    · rw [bindings i, ite_eq_right within] at found
      exact False.elim (empty i valueId (by simpa only [BeamcProofs.Ssa.deref_val] using found))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ valueId found
    obtain ⟨inside, atParam⟩ := binding i valueId found
    have location : params.val.idxOf? valueId = some i :=
      List.idxOf?_eq_some_iff.mpr ⟨inside, atParam, fun j before equal => by
        have same : j = i := distinct.getElem_inj_iff.mp (equal.trans atParam.symm)
        omega⟩
    change values[i]? = values[CoreToFullSsa.slot params.val valueId]?
    simp only [CoreToFullSsa.slot, location]
  · intro i _ valueId found
    obtain ⟨inside, _⟩ := binding (state.lay.nx.val + i) valueId found
    omega
  · intro i _ valueId found
    obtain ⟨inside, _⟩ := binding i valueId found
    simp [List.getElem?_eq_getElem (show i < values.length by omega)]
  · intro i _ valueId found
    obtain ⟨inside, _⟩ := binding (state.lay.nx.val + i) valueId found
    omega
  · intro i _ valueId found
    obtain ⟨inside, _⟩ := binding (state.lay.nx.val + state.lay.ny.val + i) valueId found
    omega
  · intro i _ valueId found
    obtain ⟨inside, _⟩ := binding (state.lay.nx.val + state.lay.ny.val + i) valueId found
    omega

theorem frame_move_step (runtime : Runtime World) (program : LiftGuard.SourceProgram)
    (source target : State World) (state : FnLift) (input : LiftInput)
    (index block : Usize) (entry : List ssa.ValId)
    {instruction : beam.BeamInstr} {src dst : LiftFrame.Register} {srcSlot dstSlot : U32}
    {id : ssa.ValId} {value : FullVal}
    (bytecode : input.m.code.val[index.val]? = some instruction) (opcode : instruction.opcode = 64#u16)
    (arguments : instruction.args.val = [src.operand, dst.operand])
    (srcRange : src.inRange state) (dstRange : dst.inRange state) (aliasFree : dst.unaliased state)
    (srcMapped : FnLift.rid state src.operand = ok (some srcSlot))
    (dstMapped : FnLift.rid state dst.operand = ok (some dstSlot))
    (binding : state.regs.val[srcSlot.val]? = some (some id))
    (inside : dstSlot.val < state.regs.val.length)
    (sourceAt : program.fetch source.frame.point = some (.reference (.exec .move [.reg src.beamSlot] [dst.beamSlot])))
    (sourceRead : source.frame.regs src.beamSlot = some value)
    (agree : LiftFrame.RegistersAgree state entry source.frame.regs target.frame.regs) :
    ∃ after,
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧ after.blocks = state.blocks ∧
      LiftGuard.sourceStep runtime program source =
        .next [] (source.advance.withRegs (source.frame.regs.write dst.beamSlot value)) ∧
      LiftFrame.RegistersAgree after entry (source.frame.regs.write dst.beamSlot value) target.frame.regs := by
  obtain ⟨after, emitted, blocks, _, successor⟩ := LiftFrame.frame_move_registers source.frame.regs target.frame.regs
    state input index block entry bytecode opcode arguments srcRange dstRange aliasFree srcMapped dstMapped
    binding inside sourceRead agree
  have sameBlocks := congrArg FnLift.blocks blocks
  refine ⟨after, emitted, sameBlocks, ?_, successor⟩
  rw [LiftGuard.source_fetch_reference runtime program source sourceAt]
  simp [FullBeam.exec, FullBeam.Src.read, sourceRead, Prim.eval, RegFile.writeMany,
    State.advance, State.atPc, State.withRegs]

/-- A static exception edge transports the selected handler's pending value
to its compacted destination in the installed function. -/
theorem emitted_exception_arrival (runtime : Runtime World) {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {base : Nat}
    {ctx : Frontend.Context} {state after : FnLift} {index : Usize}
    {edge : ssa.BlockId} {s t : State World} {original : ssa.SsaBlock} (exc : Exception)
    (_emission : lifted.emitsAt index state)
    (emitted : FnLift.exc_edge state lifted.input index = ok (.Ok (some edge), after))
    (retained : LiftReachability.Reachable lifted.emitted.blocks edge.val)
    (row : lifted.emitted.blocks.val[edge.val]? = some original)
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (_linked : (CoreToFullSsa.programLink (funIndex := none) core).callee f.id = some (f, base))
    (targetMod : t.currentModule = f.mod_atom.val)
    (agreement : FrameHandlersAgree ctx state s.frame t.frame) :
    ∃ (handler : Handler) (trace : Trace) (s' t' : State World) (dense : U32) (final : ssa.SsaBlock),
      f.blocks.val[dense.val]? = some final ∧ s.raise exc = .next [] s' ∧
      LiftSsaExt.exceptionEdge runtime t (CoreToFullSsa.blockPc f base dense.val) handler exc = .next trace t' ∧
      t'.frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base dense.val⟩ ∧
      LandedHandlersAgree ctx state s'.frame t'.frame := by
  obtain ⟨handler, rest, _, _, _, _, _, raised, pending⟩ := emitted_exception_handler exc emitted agreement
  obtain ⟨_, _, _, _, _, _, _, _, survivors⟩ :=
    LiftLayout.compacted_retained_block fits lifted.compaction
  obtain ⟨dense, _, final, _, _, _, _, placed, _, _, _, _⟩ := survivors edge.val original row retained
  let arrived := t.atPc (CoreToFullSsa.blockPc f base dense.val)
  refine ⟨handler, [], { s with frame := LiftSsaExt.handlerLanding s.frame handler rest exc },
    { arrived with frame := { arrived.frame with caught := some (handler, exc) } },
    dense, final, placed, raised, rfl, ?_, ?_⟩
  · exact congrArg (fun m => (⟨m, CoreToFullSsa.blockPc f base dense.val⟩ : Point)) targetMod
  · exact pending

/-- An actual emission prefix and the register relation determine the
successor's dense row and exact target PC by the production compactor.
The caller supplies the source bytecode position and its live names. -/
theorem LinkedLift.frame_site {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {source target : Frame} {context : Frontend.Context}
    {bytecode : Usize} {state : FnLift} {current : U32} {before original entry : ssa.SsaBlock} {base : Nat}
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (sameModule : context.module = lifted.input.m)
    (sourcePc : context.offsets[bytecode.val]? = some source.point.pc)
    (sourceMod : source.point.modAtom = context.modAtom) (functionMod : context.modAtom = f.mod_atom.val)
    (emission : lifted.emitsAt bytecode state) (active : state.cur = some current)
    (prefixAt : state.blocks.val[current.val]? = some before)
    (originalAt : lifted.emitted.blocks.val[current.val]? = some original)
    (reached : LiftReachability.Reachable lifted.emitted.blocks current.val)
    (instructions : before.instrs.val <+: original.instrs.val)
    (linked : (CoreToFullSsa.programLink (funIndex := none) core).callee f.id = some (f, base))
    (entryAt : f.blocks.val.head? = some entry)
    (registers : LiftFrame.RegistersAgree state entry.params.val source.regs target.regs)
    (registerWidth : LiftFrame.RegistersSized state)
    (handlers : FrameHandlersAgree context state source target)
    (contextOrigin : ∀ src, ProgOf.prog core = some src →
      ∃ i, src.beam.modules.val[i]? = some lifted.input.m ∧
        Frontend.moduleContext src.link lifted.input.m (src.literals i) = some context) :
    ∃ point, FrameSite core source { target with point } := by
  obtain ⟨visited, _, _, size, _, _, marked, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, atFinal, _, _, _, body⟩ :=
    retained current.val original originalAt reached
  obtain ⟨width, _⟩ := LiftEdges.remap_instructions remapped.2.2.1
  obtain ⟨lower, upper⟩ := header_width header moved.instrs.val
  rw [← body, width] at lower upper
  let offset := before.instrs.val.length + (final.instrs.val.length - original.instrs.val.length)
  let point : Point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base dense.val + offset⟩
  obtain ⟨block, emission⟩ := emission
  exact ⟨point, ⟨⟨f, lifted, context, block, bytecode, state, base, offset, current, dense, original, before,
    final, entry, visited, sameModule, sourcePc, emission, active, prefixAt, originalAt, reached,
    size, marked, rank, sourceMod, functionMod, linked, atFinal, entryAt, instructions, lower, upper,
    rfl, rfl, registers, registerWidth, handlers, contextOrigin⟩⟩⟩

private theorem get_exception_destinations {cls reason stacktrace : ssa.ValId}
    {instruction : ssa.SsaInstr}
    (run : ssa.lift.get_exception_instr cls reason stacktrace = ok instruction) :
    ∃ dsts : alloc.vec.Vec ssa.ValId, dsts.val = [cls, reason, stacktrace] ∧
      instruction = .Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none := by
  unfold ssa.lift.get_exception_instr at run
  obtain ⟨first, pushClass, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨second, pushReason, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨dsts, pushTrace, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  refine ⟨dsts, ?_, (Result.ok_injective run).symm⟩
  rw [BeamcProofs.Ssa.push_ok _ _ _ pushTrace, BeamcProofs.Ssa.push_ok _ _ _ pushReason,
    BeamcProofs.Ssa.push_ok _ _ _ pushClass]
  rfl

/-- The actual TRY_CASE dispatch determines the exception reader, clears the
handler's compiler slot, advances the emission cursor and pops the handler
of the static stack: the site is the source frame before the unwind, with
that handler still open. -/
theorem production_try_case_successor {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {after : FnLift} {ins : beam.BeamInstr} {a : beam.BeamArg} {y : U32}
    {handler : Handler} {rest : List Handler} {stop : Usize}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 106#u16) (operand : ins.args.val[0]? = some a)
    (isY : a = .YReg y ∨ ∃ ty, a = .TypedReg y true ty)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok 0#usize, after))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (active : s.handlers = handler :: rest) :
    ∃ (next : Usize) (dsts : alloc.vec.Vec ssa.ValId) (cls reason trace : ssa.ValId)
      (prefixRow : ssa.SsaBlock) (regs : alloc.vec.Vec (Option ssa.ValId)) (clearedSlot : U32),
      clearedSlot.val = site.state.lay.nx.val + y.val ∧
      next.val = site.bytecode.val + 1 ∧ site.lifted.emitsIn site.block next after ∧
      dsts.val = [cls, reason, trace] ∧
      after.blocks.val[site.current.val]? = some prefixRow ∧
      prefixRow.instrs.val = site.prefixRow.instrs.val ++
        [.Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none] ∧
      after.regs = ((regs.set 0#usize (some cls)).set 1#usize (some reason)).set 2#usize (some trace) ∧
      (∀ i < site.state.lay.nx.val, regs.val[i]? = some none) ∧
      after.lay = site.state.lay ∧
      regs.val.length = site.state.regs.val.length ∧
      after.regs.val.length = site.state.regs.val.length ∧
      (∀ i, site.state.lay.nx.val ≤ i →
        regs.val[i]? = (site.state.regs.val.set clearedSlot.val none)[i]?) ∧
      (∀ i, 3 ≤ i → site.state.lay.nx.val ≤ i →
        after.regs.val[i]? = (site.state.regs.val.set clearedSlot.val none)[i]?) ∧
      FrameHandlersAgree site.context after { s with handlers := rest } t ∧
      after.cur = some site.current ∧
      ∃ popped first second allocated : FnLift, popped.val_types = site.state.val_types ∧
        FnLift.new_val popped .Term = ok (cls, first) ∧ FnLift.new_val first .Term = ok (reason, second) ∧
        FnLift.new_val second .Term = ok (trace, allocated) ∧ after.val_types = allocated.val_types := by
  obtain ⟨slot, popped, allocated, emitted, clobbered, cls, reason, trace, instruction,
    clearedSlot, poppedRun, poppedBlocks, poppedCur, allocatedShape, built, append, clobber, afterShape, _,
    first, second, classRun, reasonRun, traceRun⟩ :=
    LiftFrame.try_case_dispatch_fields bytecode opcode operand isY dispatch
  obtain ⟨dsts, resultSlots, rfl⟩ := get_exception_destinations built
  have emittedFields := LiftLiteral.emit_fields append
  have clobberedFields := LiftFrame.clobber_x_fields clobber
  have cur : allocated.cur = some site.current := by rw [allocatedShape]; exact poppedCur.trans site.active
  obtain ⟨original, body, beforeAt, appended, instructions⟩ := cur ▸ emittedFields.2
  have beforeSame : original = site.prefixRow := by
    rw [allocatedShape] at beforeAt
    change popped.blocks.val[site.current.val]? = some original at beforeAt
    rw [poppedBlocks, site.prefixAt] at beforeAt
    exact (Option.some.inj beforeAt).symm
  subst original
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have finalRow : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs := body } := by
    rw [afterShape, clobberedFields.1]
    change emitted.blocks.val[site.current.val]? = _
    rw [appended]
    apply List.getElem?_set_self
    rw [allocatedShape]
    change site.current.val < popped.blocks.val.length
    rwa [poppedBlocks]
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have advance : next.val = site.bytecode.val + 1 := by simpa using width
  obtain ⟨_, eff, effectRead, stackRun⟩ := LiftFrame.apply_hstack_fields poppedRun
  have effectiveRead : FnLift.eff site.state site.bytecode = ok eff := effectRead
  obtain ⟨_, _, _, _, noPush, pop, noTrim⟩ := site.lifted.computed_handler_end_effect site.emission
    bytecode (.inr (.inr opcode)) effectiveRead
  have sourceStack : after.hstack = popped.hstack := by
    rw [afterShape, clobberedFields.1, emittedFields.1, allocatedShape]
  have handlerRelation := site.handlers.normal_pop (after := after) active noPush pop noTrim
    (by simpa only [sourceStack] using stackRun)
  have registers (i : Nat) (bounded : i < site.state.lay.nx.val) :
      clobbered.regs.val[i]? = some none := by
    apply clobberedFields.2.2.2
    rw [emittedFields.1, allocatedShape]
    have fields := (LiftFrame.apply_hstack_fields poppedRun).1
    rw [fields]
    exact bounded
  have poppedShape := (LiftFrame.apply_hstack_fields poppedRun).1
  have emittedRegs : emitted.regs = site.state.regs.set (UScalar.cast .Usize slot) none := by
    rw [emittedFields.1, allocatedShape, poppedShape]
  have emittedLayout : emitted.lay = site.state.lay := by
    rw [emittedFields.1, allocatedShape, poppedShape]
  have afterLayout : after.lay = site.state.lay := by
    rw [afterShape, clobberedFields.1]
    exact emittedLayout
  have clobberedWidth : clobbered.regs.val.length = site.state.regs.val.length := by
    rw [clobberedFields.2.1, emittedRegs, alloc.vec.Vec.set_val_eq, List.length_set]
  have width : after.regs.val.length = site.state.regs.val.length := by
    rw [afterShape]
    simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using clobberedWidth
  have untouched (i : Nat) (outside : site.state.lay.nx.val ≤ i) :
      clobbered.regs.val[i]? = (site.state.regs.val.set slot.val none)[i]? := by
    rw [clobberedFields.2.2.1 i (by simpa only [emittedLayout] using outside),
      emittedRegs, alloc.vec.Vec.set_val_eq, BeamcProofs.Ssa.cast_usize]
  refine ⟨next, dsts, cls, reason, trace, _, clobbered.regs, slot, clearedSlot, advance, emission, resultSlots,
    finalRow, instructions, by rw [afterShape], registers, afterLayout, clobberedWidth,
    width, untouched, ?_, handlerRelation, ?_, popped, first, second, allocated, ?_, classRun, reasonRun, traceRun, ?_⟩
  · intro i bank outside
    rw [afterShape]
    simp only [alloc.vec.Vec.set_val_eq, show (2#usize).val = 2 from rfl, show (1#usize).val = 1 from rfl,
      show (0#usize).val = 0 from rfl, List.getElem?_set_ne (by omega : 2 ≠ i),
      List.getElem?_set_ne (by omega : 1 ≠ i), List.getElem?_set_ne (by omega : 0 ≠ i)]
    exact untouched i outside
  · rw [afterShape, clobberedFields.1, emittedFields.1]
    exact cur
  · have h1 := congrArg FnLift.val_types poppedShape
    exact h1
  · have h1 := congrArg FnLift.val_types afterShape
    have h2 := congrArg FnLift.val_types clobberedFields.1
    have h3 := congrArg FnLift.val_types emittedFields.1
    exact h1.trans (h2.trans h3)

/-- The caught case consumes the pending exception after the trampoline
has installed the caught value and passed the live edge parameters. The
site is the source frame before the unwind (`caughtFrame`). -/
theorem production_catch_end_site {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {source target : Frame} {value : FullVal} {handler : Handler}
    (site : FramePlacement core { caughtFrame source handler with regs := source.regs.write 0 value } target)
    {ins : beam.BeamInstr} {stop skip : Usize}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 63#u16) {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (source.point.pc + 1)) :
    FrameSite core { source with
      point := { source.point with pc := source.point.pc + 1 }
      regs := source.regs.write 0 value
      caught := none } target := by
  refine site.after_handler_end bytecode (.inl opcode) dispatch stopAt within offset rfl rfl rfl rfl ?_
  intro effect analyzed stack
  obtain ⟨_, _, _, _, noPush, pop, noTrim⟩ := site.lifted.computed_handler_end_effect site.emission
    bytecode (.inl opcode) analyzed
  exact site.handlers.normal_pop rfl noPush pop noTrim stack

/-- The direct, resolved-import and fallback cases enter the same paired
callee relation. An ordinary call adds the corresponding result-bearing
continuations, and a tail call carries the existing stack forward. -/
theorem matched_call (runtime : Runtime World) {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program)
    (s t : State World) (site : CallSite) {sourcePc targetPc : Nat}
    {args : List FullBeam.Src} {operands : List FullSsa.Operand} {values : List FullVal}
    {sourceMode targetMode : CallMode}
    (sourceAt : source.fetch s.frame.point = some (.reference (site.source sourcePc args sourceMode)))
    (targetAt : program.fetch t.frame.point =
      some (.reference (.control (site.target targetPc operands targetMode))))
    (sourceArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetArgs : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (resolves : site.resolves runtime source.tables program.tables t sourcePc targetPc values.length)
    (agreement : StatesAgree core program s t)
    (continuations : CallContinuationsAgree core program s t sourceMode targetMode)
    (callee : FrameSite core ⟨⟨site.module s, sourcePc⟩, fun i => values[i]?, [], none⟩
      ⟨⟨site.module t, targetPc⟩, fun i => values[i]?, [], none⟩) :
    let s' := afterCall (s.charge runtime 1).2 ⟨site.module s, sourcePc⟩ values sourceMode
    let t' := afterCall (t.charge runtime 1).2 ⟨site.module t, targetPc⟩ values targetMode
    LiftGuard.sourceStep runtime source s = .next (s.charge runtime 1).1 s' ∧
      ObservedSteps core runtime source program s t (s.charge runtime 1).1
        ((t.charge runtime 1).1 ++ site.extraEvents values) s' t' ∧ StatesAgree core program s' t' := by
  dsimp only
  obtain ⟨beamRun, ssaRun, _⟩ := observed_call runtime source program s t site
    sourceAt targetAt sourceArgs targetArgs resolves agreement
  exact ⟨beamRun, ssaRun, call_preserves_agreement runtime s t _ _ values agreement continuations callee⟩

theorem matched_protected_call {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t : State World}
    {edge : LiftSsaExt.ExceptionTarget} {values : List FullVal} {left right : Trace}
    {sourceEntry targetEntry : Point} {dst : Nat} {workerDsts : Option (List Nat)}
    (site : ProtectedCallSite runtime source program s t edge values sourceEntry targetEntry dst workerDsts left right)
    (clear : t.frame.handlers = []) (agreement : StatesAgree core program s t)
    (saved : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
      (LiftSsaExt.protectedContinuation t edge dst workerDsts))
    (callee : FrameSite core ⟨sourceEntry, fun i => values[i]?, [], none⟩
      ⟨targetEntry, fun i => values[i]?, [], none⟩) :
    let s' := afterCall (s.charge runtime 1).2 sourceEntry values (.keep 0)
    let t' : State World := ⟨⟨targetEntry, fun i => values[i]?, [], none⟩,
      LiftSsaExt.protectedContinuation t edge dst workerDsts :: t.stack, (t.charge runtime 1).2.process⟩
    LiftGuard.sourceStep runtime source s = .next ((s.charge runtime 1).1 ++ left) s' ∧
      ObservedSteps core runtime source program s t ((s.charge runtime 1).1 ++ left)
        ((t.charge runtime 1).1 ++ right) s' t' ∧ StatesAgree core program s' t' := by
  intro s' t'
  obtain ⟨beam, paired, _⟩ := observed_protected_call site clear agreement
  exact ⟨beam, paired, .inl callee, .cons saved agreement.saved, agreement.process⟩

private theorem split_landing_header (body : List ssa.SsaInstr) :
    ∃ header, body = header ++ LiftSsaExt.afterReductionHeader body ∧
      ∀ i ∈ header, LiftSsaExt.isRuntimeCheck i = true :=
  ⟨body.takeWhile LiftSsaExt.isRuntimeCheck,
    (List.takeWhile_append_dropWhile ..).symm, fun _ m => List.all_eq_true.mp List.all_takeWhile _ m⟩

private theorem linked_checks {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {program : LiftSsaExt.Program} {base index : Nat} {entry row : ssa.SsaBlock}
    (linked : LinkedBody program core funIndex f base index entry row) :
    ∀ (header : List ssa.SsaInstr) (k : Nat) (frame : Frame),
      (∀ j (i : ssa.SsaInstr), header[j]? = some i → row.instrs.val[k + j]? = some i) →
      (∀ i ∈ header, LiftSsaExt.isRuntimeCheck i = true) →
      frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index + k⟩ →
      LandingPrefix program frame
        { frame with point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index + k + header.length⟩ }
  | [], k, frame, _, _, atEntry => by
    simpa only [List.length_nil, Nat.add_zero, ← atEntry] using LandingPrefix.done (program := program) frame
  | i :: rest, k, frame, rows, checks, atEntry => by
    have isCheck := checks i (List.mem_cons_self ..)
    cases i with
    | RedsCheck cost =>
      have here := rows 0 _ rfl
      rw [Nat.add_zero] at here
      obtain ⟨actual, lowered, fetched⟩ := linked k _ here
      rw [LiftSsaExt.Program.lower_reference (target := program) rfl rfl] at lowered
      obtain rfl := Option.some.inj lowered
      have entered : program.fetch frame.point = some (.reference (.control (.checkReductions cost.val))) := by
        rw [atEntry]; exact fetched
      refine .check entered ?_
      have next := linked_checks linked rest (k + 1)
        { frame with point := { frame.point with pc := frame.point.pc + 1 } }
        (fun j i h => by
          have := rows (j + 1) i (by simpa using h)
          rwa [show k + 1 + j = k + (j + 1) by omega])
        (fun i m => checks i (List.mem_cons_of_mem _ m))
        (by rw [atEntry]; rfl)
      have length : CoreToFullSsa.blockPc f base index + (k + 1) + rest.length =
          CoreToFullSsa.blockPc f base index + k + (ssa.SsaInstr.RedsCheck cost :: rest).length := by
        simp only [List.length_cons]; omega
      rw [length] at next
      exact next
    | HeapCheck words =>
      have here := rows 0 _ rfl
      rw [Nat.add_zero] at here
      obtain ⟨actual, lowered, fetched⟩ := linked k _ here
      rw [LiftSsaExt.Program.lower_reference (target := program) rfl rfl] at lowered
      obtain rfl := Option.some.inj lowered
      have entered : program.fetch frame.point =
          some (.reference (.prim ⟨.gcSafepoint words.val, [], [], none⟩)) := by
        rw [atEntry]; exact fetched
      refine .safepoint entered ?_
      have next := linked_checks linked rest (k + 1)
        { frame with point := { frame.point with pc := frame.point.pc + 1 } }
        (fun j i h => by
          have := rows (j + 1) i (by simpa using h)
          rwa [show k + 1 + j = k + (j + 1) by omega])
        (fun i m => checks i (List.mem_cons_of_mem _ m))
        (by rw [atEntry]; rfl)
      have length : CoreToFullSsa.blockPc f base index + (k + 1) + rest.length =
          CoreToFullSsa.blockPc f base index + k + (ssa.SsaInstr.HeapCheck words :: rest).length := by
        simp only [List.length_cons]; omega
      rw [length] at next
      exact next
    | _ => simp at isCheck

private theorem linked_header_path {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {program : LiftSsaExt.Program} {base index : Nat} {entry row : ssa.SsaBlock}
    {header : List ssa.SsaInstr}
    (linked : LinkedBody program core funIndex f base index entry row)
    (split : row.instrs.val = header ++ LiftSsaExt.afterReductionHeader row.instrs.val)
    (layout : ∀ i ∈ header, LiftSsaExt.isRuntimeCheck i = true)
    (frame : Frame) (atEntry : frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index⟩) :
    LandingPrefix program frame
      { frame with point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index + header.length⟩ } := by
  have path := linked_checks linked header 0 frame
    (fun j i h => by
      rw [Nat.zero_add, split, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
      exact h)
    layout (by rw [atEntry]; rfl)
  simpa only [Nat.add_zero] using path

private theorem linked_reader {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {program : LiftSsaExt.Program} {base index : Nat} {entry row : ssa.SsaBlock}
    {header rest : List ssa.SsaInstr} {kind : HandlerKind} {dsts : alloc.vec.Vec ssa.ValId}
    (linked : LinkedBody program core funIndex f base index entry row)
    (shape : row.instrs.val = header ++ .Prim dsts (match kind with
      | .tryHandler => .GetException
      | .catchHandler => .CatchValue) (alloc.vec.Vec.new ssa.ValId) none :: rest) :
    program.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index + header.length⟩ =
      some (.landing kind (dsts.val.map (CoreToFullSsa.slot entry.params.val))) := by
  let op : ssa.PrimOp := match kind with
    | .tryHandler => .GetException
    | .catchHandler => .CatchValue
  let instruction := ssa.SsaInstr.Prim dsts op (alloc.vec.Vec.new ssa.ValId) none
  have shape' : row.instrs.val = header ++ instruction :: rest := by
    cases kind <;> exact shape
  have rowAt : row.instrs.val[header.length]? = some instruction := by
    refine (congrArg (fun list : List ssa.SsaInstr => list[header.length]?) shape').trans ?_
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  obtain ⟨actual, lowered, fetched⟩ := linked _ _ rowAt
  have equal : actual = .landing kind (dsts.val.map (CoreToFullSsa.slot entry.params.val)) := by
    cases kind with
    | tryHandler => exact LiftSsaExt.Program.lower_landing (kind := .tryHandler) (dsts := dsts) lowered
    | catchHandler => exact LiftSsaExt.Program.lower_landing (kind := .catchHandler) (dsts := dsts) lowered
  exact fetched.trans (congrArg some equal)

private theorem linked_jump_prefix {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {program : LiftSsaExt.Program} {base index : Nat} {pad : ssa.BlockId}
    {entry row landing : ssa.SsaBlock} {args : alloc.vec.Vec ssa.ValId} {dest : FullSsa.Edge}
    (source : LinkedBody program core funIndex f base index entry row)
    (target : LinkedBody program core funIndex f base pad.val entry landing)
    (padAt : f.blocks.val[pad.val]? = some landing)
    (empty : LiftSsaExt.afterReductionHeader row.instrs.val = [])
    (lowered : CoreToFullSsa.edge f base entry.params.val pad args.val = some dest)
    (fetched : program.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index + row.instrs.val.length⟩ =
      some (.reference (.control (.condBr (.constant (.bool true)) dest dest))))
    {frame : Frame} {values : List FullVal}
    (starts : frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index⟩)
    (read : args.val.mapM (fun id => (CoreToFullSsa.operand entry.params.val id).read frame.regs) = some values)
    (distinct : landing.params.val.Nodup) :
    ∃ header reached, landing.instrs.val = header ++ LiftSsaExt.afterReductionHeader landing.instrs.val ∧
      reached.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base pad.val + header.length⟩ ∧
      LandingPrefix program frame reached ∧
      ∀ id value, (id, value) ∈ landing.params.val.zip values →
        reached.regs (CoreToFullSsa.slot entry.params.val id) = some value := by
  obtain ⟨startHeader, startShape, startCheck⟩ := split_landing_header row.instrs.val
  obtain ⟨padHeader, padShape, padCheck⟩ := split_landing_header landing.instrs.val
  have size : row.instrs.val.length = startHeader.length := by rw [startShape, empty, List.append_nil]
  have targetPc : dest.target = CoreToFullSsa.blockPc f base pad.val := by
    by_cases arity : landing.params.val.length = args.val.length
    · have physical := lowered
      simp [CoreToFullSsa.edge, padAt, arity] at physical
      rw [← physical]
    · simp [CoreToFullSsa.edge, padAt, arity] at lowered
  obtain ⟨writes, collected, bindings⟩ := linked_edge_bindings frame.regs padAt lowered read distinct
  let mid : Frame := { frame with point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index + startHeader.length⟩ }
  let jumped : Frame := { mid with
    point := { mid.point with pc := dest.target }
    regs := writes.foldl (fun regs (slot, value) => regs.write slot value) mid.regs }
  have before : LandingPrefix program frame mid := linked_header_path source startShape startCheck frame starts
  have atJump : program.fetch mid.point = some (.reference (.control
      (.condBr (.constant (.bool true)) dest dest))) := by simpa only [mid, size] using fetched
  have after : LandingPrefix program jumped
      { jumped with point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base pad.val + padHeader.length⟩ } :=
    linked_header_path target padShape padCheck jumped (by simp only [jumped, mid, targetPc])
  exact ⟨padHeader, _, padShape, rfl, before.append (.jump atJump collected after), bindings⟩

/-- A call enters the linked synthetic block at its ABI base. That block's
reduction check and parameterized jump transfer control to the first real
body row, including any reduction check inserted there. -/
theorem linked_callee_entry {core : ssa.SsaProgram} {f : ssa.SsaFunction} {external : Exports}
    {program : LiftSsaExt.Program} {pad : ssa.BlockId} {entry body : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (member : f ∈ core.functions.val)
    (entryAt : f.blocks.val[0]? = some entry) (bodyAt : f.blocks.val[pad.val]? = some body)
    (onlyReduction : LiftSsaExt.afterReductionHeader entry.instrs.val = [])
    (jump : entry.term = .Jump pad args) :
    ∃ base, f.blocks.val.head? = some entry ∧
      ∀ (passed values : List FullVal),
        args.val.mapM (fun id => (CoreToFullSsa.operand entry.params.val id).read (fun i => passed[i]?)) =
          some values → body.params.val.Nodup →
        ∃ header reached,
          body.instrs.val = header ++ LiftSsaExt.afterReductionHeader body.instrs.val ∧
          reached.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base pad.val + header.length⟩ ∧
          LandingPrefix program ⟨⟨f.mod_atom.val, base⟩, fun i => passed[i]?, [], none⟩ reached ∧
          ∀ id value, (id, value) ∈ body.params.val.zip values →
            reached.regs (CoreToFullSsa.slot entry.params.val id) = some value := by
  have entryHead : f.blocks.val.head? = some entry := List.head?_eq_getElem?.trans entryAt
  obtain ⟨base, rows⟩ := LiftSsaExt.linked_rows projected member
  obtain ⟨linkedEntry, linkedTail, linkedHead, lowered, fetched, entryRows⟩ := rows _ _ entryAt
  obtain ⟨linkedBody, _, bodyHead, _, _, bodyRows⟩ := rows _ _ bodyAt
  have eqEntry := Option.some.inj (linkedHead.symm.trans entryHead)
  have eqBody := Option.some.inj (bodyHead.symm.trans entryHead)
  subst linkedEntry linkedBody
  rw [jump] at lowered
  simp only [LiftSsaExt.termBlock] at lowered
  obtain ⟨referenceTerm, refRun, refBlock⟩ := Option.map_eq_some_iff.mp lowered
  change (CoreToFullSsa.edge f base entry.params.val pad args.val).bind (fun dest =>
    some (FullSsa.Term.condBr (.constant (.bool true)) dest dest)) = some referenceTerm at refRun
  obtain ⟨dest, translated, equal⟩ := Option.bind_eq_some_iff.mp refRun
  rw [← refBlock, ← Option.some.inj equal] at fetched
  refine ⟨base, entryHead, fun passed values read distinct => ?_⟩
  exact linked_jump_prefix entryRows bodyRows bodyAt onlyReduction translated fetched
    (frame := ⟨⟨f.mod_atom.val, base⟩, fun i => passed[i]?, [], none⟩) rfl read distinct

/-- `linked_callee_entry` at a given function base (`ModuleFunctionAt`). -/
theorem linked_callee_entry_at {core : ssa.SsaProgram} {f : ssa.SsaFunction} {external : Exports}
    {program : LiftSsaExt.Program} {pad : ssa.BlockId} {entry body : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (member : f ∈ core.functions.val)
    (entryAt : f.blocks.val[0]? = some entry) (bodyAt : f.blocks.val[pad.val]? = some body)
    (onlyReduction : LiftSsaExt.afterReductionHeader entry.instrs.val = [])
    (jump : entry.term = .Jump pad args) {base : Nat} (placed : CoreToFullSsa.ModuleFunctionAt core f base) :
    f.blocks.val.head? = some entry ∧
      ∀ (passed values : List FullVal),
        args.val.mapM (fun id => (CoreToFullSsa.operand entry.params.val id).read (fun i => passed[i]?)) =
          some values → body.params.val.Nodup →
        ∃ header reached,
          body.instrs.val = header ++ LiftSsaExt.afterReductionHeader body.instrs.val ∧
          reached.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base pad.val + header.length⟩ ∧
          LandingPrefix program ⟨⟨f.mod_atom.val, base⟩, fun i => passed[i]?, [], none⟩ reached ∧
          ∀ id value, (id, value) ∈ body.params.val.zip values →
            reached.regs (CoreToFullSsa.slot entry.params.val id) = some value := by
  have entryHead : f.blocks.val.head? = some entry := List.head?_eq_getElem?.trans entryAt
  have rows := LiftSsaExt.linked_rows_at projected member placed
  obtain ⟨linkedEntry, linkedTail, linkedHead, lowered, fetched, entryRows⟩ := rows _ _ entryAt
  obtain ⟨linkedBody, _, bodyHead, _, _, bodyRows⟩ := rows _ _ bodyAt
  have eqEntry := Option.some.inj (linkedHead.symm.trans entryHead)
  have eqBody := Option.some.inj (bodyHead.symm.trans entryHead)
  subst linkedEntry linkedBody
  rw [jump] at lowered
  simp only [LiftSsaExt.termBlock] at lowered
  obtain ⟨referenceTerm, refRun, refBlock⟩ := Option.map_eq_some_iff.mp lowered
  change (CoreToFullSsa.edge f base entry.params.val pad args.val).bind (fun dest =>
    some (FullSsa.Term.condBr (.constant (.bool true)) dest dest)) = some referenceTerm at refRun
  obtain ⟨dest, translated, equal⟩ := Option.bind_eq_some_iff.mp refRun
  rw [← refBlock, ← Option.some.inj equal] at fetched
  refine ⟨entryHead, fun passed values read distinct => ?_⟩
  exact linked_jump_prefix entryRows bodyRows bodyAt onlyReduction translated fetched
    (frame := ⟨⟨f.mod_atom.val, base⟩, fun i => passed[i]?, [], none⟩) rfl read distinct

/-- `linked_jump_prefix` stopping after a chosen run of leading runtime checks of the landing row. -/
private theorem linked_jump_prefix_to {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {program : LiftSsaExt.Program} {base index : Nat} {pad : ssa.BlockId}
    {entry row landing : ssa.SsaBlock} {args : alloc.vec.Vec ssa.ValId} {dest : FullSsa.Edge}
    (source : LinkedBody program core funIndex f base index entry row)
    (target : LinkedBody program core funIndex f base pad.val entry landing)
    (padAt : f.blocks.val[pad.val]? = some landing)
    (empty : LiftSsaExt.afterReductionHeader row.instrs.val = [])
    (lowered : CoreToFullSsa.edge f base entry.params.val pad args.val = some dest)
    (fetched : program.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index + row.instrs.val.length⟩ =
      some (.reference (.control (.condBr (.constant (.bool true)) dest dest))))
    {frame : Frame} {values : List FullVal}
    (starts : frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index⟩)
    (read : args.val.mapM (fun id => (CoreToFullSsa.operand entry.params.val id).read frame.regs) = some values)
    (distinct : landing.params.val.Nodup)
    {header rest : List ssa.SsaInstr} (split : landing.instrs.val = header ++ rest)
    (checks : ∀ i ∈ header, LiftSsaExt.isRuntimeCheck i = true) :
    ∃ reached, reached.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base pad.val + header.length⟩ ∧
      LandingPrefix program frame reached ∧
      ∀ id value, (id, value) ∈ landing.params.val.zip values →
        reached.regs (CoreToFullSsa.slot entry.params.val id) = some value := by
  obtain ⟨startHeader, startShape, startCheck⟩ := split_landing_header row.instrs.val
  have size : row.instrs.val.length = startHeader.length := by rw [startShape, empty, List.append_nil]
  have targetPc : dest.target = CoreToFullSsa.blockPc f base pad.val := by
    by_cases arity : landing.params.val.length = args.val.length
    · have physical := lowered
      simp [CoreToFullSsa.edge, padAt, arity] at physical
      rw [← physical]
    · simp [CoreToFullSsa.edge, padAt, arity] at lowered
  obtain ⟨writes, collected, bindings⟩ := linked_edge_bindings frame.regs padAt lowered read distinct
  let mid : Frame := { frame with point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index + startHeader.length⟩ }
  let jumped : Frame := { mid with
    point := { mid.point with pc := dest.target }
    regs := writes.foldl (fun regs (slot, value) => regs.write slot value) mid.regs }
  have before : LandingPrefix program frame mid := linked_header_path source startShape startCheck frame starts
  have atJump : program.fetch mid.point = some (.reference (.control
      (.condBr (.constant (.bool true)) dest dest))) := by simpa only [mid, size] using fetched
  have after : LandingPrefix program jumped
      { jumped with point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base pad.val + header.length⟩ } := by
    have path := linked_checks target header 0 jumped
      (fun j i h => by
        rw [Nat.zero_add, split, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
        exact h)
      checks (by simp only [jumped, mid, targetPc]; rfl)
    simpa only [Nat.add_zero] using path
  exact ⟨_, rfl, before.append (.jump atJump collected after), bindings⟩

/-- `linked_callee_entry_at` landing after a chosen run of leading runtime checks of the body row. -/
theorem linked_callee_landing {core : ssa.SsaProgram} {f : ssa.SsaFunction} {external : Exports}
    {program : LiftSsaExt.Program} {pad : ssa.BlockId} {entry body : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (member : f ∈ core.functions.val)
    (entryAt : f.blocks.val[0]? = some entry) (bodyAt : f.blocks.val[pad.val]? = some body)
    (onlyReduction : LiftSsaExt.afterReductionHeader entry.instrs.val = [])
    (jump : entry.term = .Jump pad args) {base : Nat} (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    {header rest : List ssa.SsaInstr} (split : body.instrs.val = header ++ rest)
    (checks : ∀ i ∈ header, LiftSsaExt.isRuntimeCheck i = true)
    (passed values : List FullVal)
    (read : args.val.mapM (fun id => (CoreToFullSsa.operand entry.params.val id).read (fun i => passed[i]?)) =
      some values) (distinct : body.params.val.Nodup) :
    ∃ reached, reached.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base pad.val + header.length⟩ ∧
      LandingPrefix program ⟨⟨f.mod_atom.val, base⟩, fun i => passed[i]?, [], none⟩ reached ∧
      ∀ id value, (id, value) ∈ body.params.val.zip values →
        reached.regs (CoreToFullSsa.slot entry.params.val id) = some value := by
  have entryHead : f.blocks.val.head? = some entry := List.head?_eq_getElem?.trans entryAt
  have rows := LiftSsaExt.linked_rows_at projected member placed
  obtain ⟨linkedEntry, linkedTail, linkedHead, lowered, fetched, entryRows⟩ := rows _ _ entryAt
  obtain ⟨linkedBody, _, bodyHead, _, _, bodyRows⟩ := rows _ _ bodyAt
  have eqEntry := Option.some.inj (linkedHead.symm.trans entryHead)
  have eqBody := Option.some.inj (bodyHead.symm.trans entryHead)
  subst linkedEntry linkedBody
  rw [jump] at lowered
  simp only [LiftSsaExt.termBlock] at lowered
  obtain ⟨referenceTerm, refRun, refBlock⟩ := Option.map_eq_some_iff.mp lowered
  change (CoreToFullSsa.edge f base entry.params.val pad args.val).bind (fun dest =>
    some (FullSsa.Term.condBr (.constant (.bool true)) dest dest)) = some referenceTerm at refRun
  obtain ⟨dest, translated, equal⟩ := Option.bind_eq_some_iff.mp refRun
  rw [← refBlock, ← Option.some.inj equal] at fetched
  exact linked_jump_prefix_to entryRows bodyRows bodyAt onlyReduction translated fetched
    (frame := ⟨⟨f.mod_atom.val, base⟩, fun i => passed[i]?, [], none⟩) rfl read distinct split checks

/-- The actual compacted zero-parameter try trampoline and its reader have
one shared function base. Both optional reduction checks are fetched at
their real PCs. Ordered edge arguments establish the reader's live-in SSA
bindings. -/
theorem linked_try_landing {core : ssa.SsaProgram} {f : ssa.SsaFunction} {external : Exports}
    {program : LiftSsaExt.Program} {edge pad : ssa.BlockId} {row landing : ssa.SsaBlock}
    {args dsts : alloc.vec.Vec ssa.ValId} {rest : List ssa.SsaInstr}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (member : f ∈ core.functions.val)
    (rowAt : f.blocks.val[edge.val]? = some row) (padAt : f.blocks.val[pad.val]? = some landing)
    (empty : LiftSsaExt.afterReductionHeader row.instrs.val = [])
    (jump : row.term = .Jump pad args)
    (reader : LiftSsaExt.afterReductionHeader landing.instrs.val =
      .Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none :: rest) :
    ∃ (base : Nat) (entry : ssa.SsaBlock),
      f.blocks.val.head? = some entry ∧
      LiftSsaExt.exceptionTarget f base edge = some ⟨CoreToFullSsa.blockPc f base edge.val, .tryHandler⟩ ∧
      ∀ (frame : Frame) (values : List FullVal),
        frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base edge.val⟩ →
        args.val.mapM (fun id => (CoreToFullSsa.operand entry.params.val id).read frame.regs) = some values →
        landing.params.val.Nodup →
        ∃ reached, LandingPrefix program frame reached ∧
          program.fetch reached.point = some (.landing .tryHandler (dsts.val.map (CoreToFullSsa.slot entry.params.val))) ∧
          ∀ id value, (id, value) ∈ landing.params.val.zip values →
            reached.regs (CoreToFullSsa.slot entry.params.val id) = some value := by
  obtain ⟨base, linked⟩ := LiftSsaExt.linked_rows projected member
  obtain ⟨entry, term, head, translated, fetched, trampBody⟩ := linked _ _ rowAt
  obtain ⟨sameEntry, _, padHead, _, _, padBody⟩ := linked _ _ padAt
  have same := Option.some.inj (padHead.symm.trans head)
  subst sameEntry
  rw [jump] at translated
  simp only [LiftSsaExt.termBlock] at translated
  obtain ⟨referenceTerm, refRun, refBlock⟩ := Option.map_eq_some_iff.mp translated
  change (CoreToFullSsa.edge f base entry.params.val pad args.val).bind (fun dest =>
    some (FullSsa.Term.condBr (.constant (.bool true)) dest dest)) = some referenceTerm at refRun
  obtain ⟨dest, lowered, termEq⟩ := Option.bind_eq_some_iff.mp refRun
  rw [← refBlock, ← Option.some.inj termEq] at fetched
  refine ⟨base, entry, head, LiftSsaExt.try_trampoline_target rowAt empty jump padAt reader, ?_⟩
  intro frame values starts read distinct
  obtain ⟨header, reached, shape, point, path, bindings⟩ :=
    linked_jump_prefix trampBody padBody padAt empty lowered fetched starts read distinct
  refine ⟨reached, path, ?_, bindings⟩
  rw [point]
  exact linked_reader padBody (kind := .tryHandler) (shape.trans (congrArg (header ++ ·) reader))

private theorem linked_catch_landing_from_rows {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {program : LiftSsaExt.Program} {base : Nat} {edge pad : ssa.BlockId} {row body : ssa.SsaBlock}
    {args dsts : alloc.vec.Vec ssa.ValId}
    (rows : ∀ index block, f.blocks.val[index]? = some block →
      ∃ (entry : ssa.SsaBlock) (term : LiftSsaExt.Block),
        f.blocks.val.head? = some entry ∧
        LiftSsaExt.termBlock f base entry.params.val block.term (CoreToFullSsa.programLink core funIndex) = some term ∧
        program.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base index + block.instrs.val.length⟩ = some term ∧
        LinkedBody program core funIndex f base index entry block)
    (rowAt : f.blocks.val[edge.val]? = some row)
    (bodyAt : f.blocks.val[pad.val]? = some body)
    (reader : LiftSsaExt.afterReductionHeader row.instrs.val =
      [.Prim dsts .CatchValue (alloc.vec.Vec.new ssa.ValId) none])
    (jump : row.term = .Jump pad args) :
    ∃ (entry : ssa.SsaBlock) (dest : FullSsa.Edge),
      f.blocks.val.head? = some entry ∧
      CoreToFullSsa.edge f base entry.params.val pad args.val = some dest ∧
      LiftSsaExt.exceptionTarget f base edge = some ⟨CoreToFullSsa.blockPc f base edge.val, .catchHandler⟩ ∧
      (∀ frame : Frame, frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base edge.val⟩ →
        ∃ reached, LandingPrefix program frame reached ∧
          program.fetch reached.point = some (.landing .catchHandler (dsts.val.map (CoreToFullSsa.slot entry.params.val))) ∧
          program.fetch { reached.point with pc := reached.point.pc + 1 } =
            some (.reference (.control (.condBr (.constant (.bool true)) dest dest))) ∧
          reached.regs = frame.regs ∧ reached.point.modAtom = frame.point.modAtom) ∧
      ∃ header : List ssa.SsaInstr,
        body.instrs.val = header ++ LiftSsaExt.afterReductionHeader body.instrs.val ∧
        ∀ frame : Frame, frame.point = ⟨f.mod_atom.val, dest.target⟩ →
          LandingPrefix program frame
            { frame with point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base pad.val + header.length⟩ } := by
  obtain ⟨entry, linkedTail, head, lowered, fetched, linked⟩ := rows _ _ rowAt
  obtain ⟨bodyEntry, _, bodyHead, _, _, linkedBody⟩ := rows _ _ bodyAt
  have sameEntry := Option.some.inj (bodyHead.symm.trans head)
  subst bodyEntry
  rw [jump] at lowered
  simp only [LiftSsaExt.termBlock] at lowered
  obtain ⟨referenceTerm, refRun, refBlock⟩ := Option.map_eq_some_iff.mp lowered
  change (CoreToFullSsa.edge f base entry.params.val pad args.val).bind (fun dest =>
    some (FullSsa.Term.condBr (.constant (.bool true)) dest dest)) = some referenceTerm at refRun
  obtain ⟨dest, translated, equality⟩ := Option.bind_eq_some_iff.mp refRun
  rw [← refBlock, ← Option.some.inj equality] at fetched
  obtain ⟨hdr, shape, check⟩ := split_landing_header row.instrs.val
  have size : row.instrs.val.length = hdr.length + 1 := by
    rw [shape, reader, List.length_append, List.length_singleton]
  refine ⟨entry, dest, head, translated, LiftSsaExt.catch_trampoline_target rowAt reader, ?_, ?_⟩
  · intro frame atEdge
    exact ⟨_, linked_header_path linked shape check frame atEdge,
      linked_reader linked (kind := .catchHandler) (shape.trans (congrArg (hdr ++ ·) reader)),
      by simpa only [size, Nat.add_assoc] using fetched, rfl,
      (congrArg Point.modAtom atEdge).symm⟩
  · obtain ⟨bodyHeader, bodyShape, bodyCheck⟩ := split_landing_header body.instrs.val
    have targetPc : dest.target = CoreToFullSsa.blockPc f base pad.val := by
      by_cases arity : body.params.val.length = args.val.length
      · have physical := translated
        simp [CoreToFullSsa.edge, bodyAt, arity] at physical
        rw [← physical]
      · simp [CoreToFullSsa.edge, bodyAt, arity] at translated
    refine ⟨bodyHeader, bodyShape, fun frame starts => ?_⟩
    exact linked_header_path linkedBody bodyShape bodyCheck frame (by rwa [targetPc] at starts)

/-- Both the catch trampoline and the block it jumps to may have inserted
reduction checks. Their readers, terminators, and parameters share the same
function base and entry layout. -/
theorem linked_catch_landing {core : ssa.SsaProgram} {f : ssa.SsaFunction} {external : Exports}
    {program : LiftSsaExt.Program} {edge pad : ssa.BlockId} {row body : ssa.SsaBlock}
    {args dsts : alloc.vec.Vec ssa.ValId}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (member : f ∈ core.functions.val)
    (rowAt : f.blocks.val[edge.val]? = some row)
    (bodyAt : f.blocks.val[pad.val]? = some body)
    (reader : LiftSsaExt.afterReductionHeader row.instrs.val =
      [.Prim dsts .CatchValue (alloc.vec.Vec.new ssa.ValId) none])
    (jump : row.term = .Jump pad args) :
    ∃ (base : Nat) (entry : ssa.SsaBlock) (dest : FullSsa.Edge),
      f.blocks.val.head? = some entry ∧
      CoreToFullSsa.edge f base entry.params.val pad args.val = some dest ∧
      LiftSsaExt.exceptionTarget f base edge = some ⟨CoreToFullSsa.blockPc f base edge.val, .catchHandler⟩ ∧
      (∀ frame : Frame, frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base edge.val⟩ →
        ∃ reached, LandingPrefix program frame reached ∧
          program.fetch reached.point = some (.landing .catchHandler (dsts.val.map (CoreToFullSsa.slot entry.params.val))) ∧
          program.fetch { reached.point with pc := reached.point.pc + 1 } =
            some (.reference (.control (.condBr (.constant (.bool true)) dest dest))) ∧
          reached.regs = frame.regs) ∧
      ∃ header : List ssa.SsaInstr,
        body.instrs.val = header ++ LiftSsaExt.afterReductionHeader body.instrs.val ∧
        ∀ frame : Frame, frame.point = ⟨f.mod_atom.val, dest.target⟩ →
          LandingPrefix program frame
            { frame with point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base pad.val + header.length⟩ } := by
  obtain ⟨base, rows⟩ := LiftSsaExt.linked_rows projected member
  obtain ⟨entry, dest, head, translated, target, landing, landingBody⟩ :=
    linked_catch_landing_from_rows rows rowAt bodyAt reader jump
  refine ⟨base, entry, dest, head, translated, target, ?_, landingBody⟩
  intro frame atEdge
  obtain ⟨reached, path, fetched, jumped, regs, _⟩ := landing frame atEdge
  exact ⟨reached, path, fetched, jumped, regs⟩

/-- Both the catch trampoline and the block it jumps to may have inserted
reduction checks. Their readers, terminators, and parameters share the same
function base and entry layout. -/
theorem linked_catch_landing_at {core : ssa.SsaProgram} {f : ssa.SsaFunction} {external : Exports}
    {program : LiftSsaExt.Program} {base : Nat} {edge pad : ssa.BlockId} {row body : ssa.SsaBlock}
    {args dsts : alloc.vec.Vec ssa.ValId}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (member : f ∈ core.functions.val)
    (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (rowAt : f.blocks.val[edge.val]? = some row)
    (bodyAt : f.blocks.val[pad.val]? = some body)
    (reader : LiftSsaExt.afterReductionHeader row.instrs.val =
      [.Prim dsts .CatchValue (alloc.vec.Vec.new ssa.ValId) none])
    (jump : row.term = .Jump pad args) :
    ∃ (entry : ssa.SsaBlock) (dest : FullSsa.Edge),
      f.blocks.val.head? = some entry ∧
      CoreToFullSsa.edge f base entry.params.val pad args.val = some dest ∧
      LiftSsaExt.exceptionTarget f base edge = some ⟨CoreToFullSsa.blockPc f base edge.val, .catchHandler⟩ ∧
      (∀ frame : Frame, frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base edge.val⟩ →
        ∃ reached, LandingPrefix program frame reached ∧
          program.fetch reached.point = some (.landing .catchHandler (dsts.val.map (CoreToFullSsa.slot entry.params.val))) ∧
          program.fetch { reached.point with pc := reached.point.pc + 1 } =
            some (.reference (.control (.condBr (.constant (.bool true)) dest dest))) ∧
          reached.regs = frame.regs ∧ reached.point.modAtom = frame.point.modAtom) ∧
      ∃ header : List ssa.SsaInstr,
        body.instrs.val = header ++ LiftSsaExt.afterReductionHeader body.instrs.val ∧
        ∀ frame : Frame, frame.point = ⟨f.mod_atom.val, dest.target⟩ →
          LandingPrefix program frame
            { frame with point := ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base pad.val + header.length⟩ } :=
  linked_catch_landing_from_rows (LiftSsaExt.linked_rows_at projected member placed) rowAt bodyAt reader jump

/-- A physical reduction check at the start of a linked row is fetched
directly from the extended whole program. -/
theorem linked_reduction_header {core : ssa.SsaProgram} {external : Exports}
    {target : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {row : Nat} {block : ssa.SsaBlock} {cost : U32}
    (projection : LiftSsaExt.program core external funIndex = some target)
    (installed : f ∈ core.functions.val) (placed : f.blocks.val[row]? = some block)
    (check : block.instrs.val[0]? = some (.RedsCheck cost)) :
    ∃ base, target.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row⟩ =
      some (.reference (.control (.checkReductions cost.val))) := by
  obtain ⟨base, _, body, _, translated, _, fetch, _⟩ :=
    LiftSsaExt.linked_block projection installed placed check
  have same := (LiftSsaExt.Program.lower_reference
    (target := target) (names := .ofProgram core) (f := f) (base := base)
    (entry := _ ) (link := CoreToFullSsa.programLink core funIndex)
    (instruction := .RedsCheck cost) rfl rfl).symm.trans translated
  rw [← Option.some.inj same] at fetch
  exact ⟨base, by simpa only [Nat.add_zero] using fetch⟩

/-- After either an edge or a call transfers control to a reduction check,
executing the check adds only a scheduler event. The successor frame is
the same register file at the following PC. -/
theorem matched_reduction_header {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t s' arrived : State World} {left right : Trace} {cost : Nat}
    (emitted : ObservedSteps core runtime source program s t left right s' arrived)
    (check : program.fetch arrived.frame.point =
      some (.reference (.control (.checkReductions cost))))
    (saved : List.Forall₂ (SavedFramesAgree core program) s'.stack arrived.stack)
    (process : { s'.process with reds := 0 } = { arrived.process with reds := 0 })
    (active : FrameSite core s'.frame arrived.advance.frame) :
    let charged := arrived.charge runtime cost
    ObservedSteps core runtime source program s t left (right ++ charged.1)
      s' charged.2.advance ∧ StatesAgree core program s' charged.2.advance := by
  dsimp only
  have next : LiftSsaExt.step runtime program arrived =
      .next (arrived.charge runtime cost).1 (arrived.charge runtime cost).2.advance := by
    simp only [LiftSsaExt.step_of_fetch runtime program arrived check, LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm]
  have silent : eraseInternalEvents (arrived.charge runtime cost).1 = [] := by
    simp only [State.charge, Spec.charge]
    split <;> rfl
  have step : ObservedSteps core runtime source program s' arrived []
      (arrived.charge runtime cost).1 s' (arrived.charge runtime cost).2.advance :=
    .ordinary (.refl _) (by simpa only [List.append_nil] using Steps.next next (.refl _)) silent.symm
  refine ⟨by simpa only [List.append_nil] using emitted.append step, .inl active, saved, ?_⟩
  exact process

/-- Register renaming and frame resets can advance a source PC without
emitting a target instruction. Their effects are witnessed by the exact
new register names in the successor's production frame site. -/
theorem matched_frame_stutter {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {s t : State World} {updated : RegFile}
    (step : LiftGuard.sourceStep runtime source s = .next [] (s.advance.withRegs updated))
    (agreement : StatesAgree core program s t)
    (active : FrameSite core (s.advance.withRegs updated).frame t.frame) :
    LiftGuard.sourceStep runtime source s = .next [] (s.advance.withRegs updated) ∧
      ObservedSteps core runtime source program s t [] [] (s.advance.withRegs updated) t ∧
      StatesAgree core program (s.advance.withRegs updated) t :=
  ⟨step, .ordinary (Steps.next step (.refl _)) (.refl _) rfl, .inl active, agreement.saved, agreement.process⟩


end BeamcProofs.Sim.BeamToSsa.LiftMixed
