import BeamcProofs.Sim.BeamToSsa.LiftCall
import BeamcProofs.Sim.BeamToSsa.LiftFrame
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftLiteral
import BeamcProofs.Opt.FullPassSound.ReachingDefs

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput lift_function)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents eraseRuntimeEvents_append)
open ProgramSimulation (Steps)

/-- The compiled rows, including blocks with no emitted instructions, come
from the original `lift_function` execution and the production compactor. -/
structure LinkedLift (core : ssa.SsaProgram) (f : ssa.SsaFunction) where
  input : LiftInput
  ready : FnLift
  emitted : FnLift
  installed : f ∈ core.functions.val
  liftAll : FnLift.lift_all ready input = ok (.Ok (), emitted)
  compaction : ssa.verify.compact_and_mark_loops_core emitted.blocks = ok (.Ok f.blocks)
  start : FnLift
  stop : Usize
  schedule : LiftCfgSim.FunctionEmissionSteps input (start, 0#usize) (emitted, stop)

theorem linked_lift {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : BeamcCore.Lift.ssa.program.ProgCtx}
    {lits : Slice ssa.LitNode} {id : ssa.FuncId} {locals : alloc.vec.Vec ssa.LitNode}
    (run : lift_function prog ctx lits id = ok (.Ok (f, locals)))
    (installed : f ∈ core.functions.val) : Nonempty (LinkedLift core f) := by
  obtain ⟨_, m, mc, _, _, _, _, _, _, _, _, _, _, ready, emitted, _, all, compact, _, _⟩ :=
    LiftFunction.lift_function_emission run
  obtain ⟨start, schedule⟩ := LiftCfgSim.function_emissions all
  exact ⟨⟨⟨alloc.vec.Vec.deref ctx.atoms.names, ctx.extra, m, mc, lits⟩,
    ready, emitted, installed, all, compact, start, alloc.vec.Vec.len ready.bstart, schedule⟩⟩

/-- The source bytecode index occurs in a block on the actual function
emission schedule. The prefix determines its register bindings. -/
def LinkedLift.emitsAt {core : ssa.SsaProgram} {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    (index : Usize) (state : FnLift) : Prop :=
  ∃ (block next : Usize) (blockIn blockOut : FnLift) (start finish : FnLift × Usize),
    LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, block) ∧
    FnLift.lift_block blockIn lifted.input block = ok (.Ok (), blockOut) ∧ next.val = block.val + 1 ∧
    LiftCfgSim.FunctionEmissionSteps lifted.input (blockOut, next) (lifted.emitted, lifted.stop) ∧
    LiftLiteral.BlockStarts blockIn block start ∧
    LiftCfgSim.EmissionSteps lifted.input block start (state, index) ∧
    LiftCfgSim.EmissionSteps lifted.input block (state, index) finish ∧
    FnLift.lift_block_loop2.body lifted.input.atoms lifted.input.extra lifted.input.m lifted.input.mc
      lifted.input.lits block finish.1 finish.2 = ok (.done (.Ok (), blockOut))

theorem LinkedLift.jump_site {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {external : Exports} {tables : FullSsa.Program}
    {code : Nat → Array LiftSsaExt.Block}
    (projected : LiftSsaExt.program core external = some (.extended tables code))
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
      (code f.mod_atom.val)[CoreToFullSsa.blockPc f base dense.val + final.instrs.val.length]? =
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
  · simp [CoreToFullSsa.term, CoreToFullSsa.edge, finalDestRow, params, arity] at translated
    obtain rfl := translated
    exact ⟨base, entry, dense, dest, final, finalDest, finalRow, finalDestRow, params, atCode⟩
  · simp [CoreToFullSsa.term, CoreToFullSsa.edge, finalDestRow, params, arity] at translated

/-- The integer arithmetic instruction is fetched from its real emitted
position even when comparisons elsewhere require the extended projection. -/
theorem LinkedLift.arithmetic_site {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {external : Exports} {tables : FullSsa.Program}
    {code : Nat → Array LiftSsaExt.Block}
    (projected : LiftSsaExt.program core external = some (.extended tables code))
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {i offset : Nat} {original : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {kind : ssa.lift.ArithmeticOp} {dst lhs rhs : ssa.ValId} {m n : U32}
    {args : alloc.vec.Vec ssa.ValId}
    (row : lifted.emitted.blocks.val[i]? = some original)
    (reached : LiftReachability.Reachable lifted.emitted.blocks i)
    (read : original.instrs.val[offset]? = some instruction)
    (emitted : ssa.lift.bif_instr dst m n args none (some kind) = ok instruction)
    (arguments : args.val = [lhs, rhs]) (typed : f.val_types.val[dst.val]? = some .Term) :
    ∃ (pc : Nat) (entry : List ssa.ValId), (code f.mod_atom.val)[pc]? = some (.reference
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
  rw [LiftSsaExt.instr_reference (LiftControl.arithmetic_projection f base entry.params.val
    (CoreToFullSsa.programLink core) dst lhs rhs m n args kind instruction emitted arguments typed)] at translated
  exact ⟨_, entry.params.val, (Option.some.inj translated).symm ▸ placed⟩

/-- A control terminator that has no intra-function edge is fetched at the
end of its actual retained block. This includes returns and all tail-call
forms supported by the projection. -/
theorem LinkedLift.terminal_site {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {external : Exports} {tables : FullSsa.Program}
    {code : Nat → Array LiftSsaExt.Block}
    (projected : LiftSsaExt.program core external = some (.extended tables code))
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {i : Nat} {original : ssa.SsaBlock}
    (row : lifted.emitted.blocks.val[i]? = some original)
    (reached : LiftReachability.Reachable lifted.emitted.blocks i)
    (same : ∀ ids, ssa.verify.remap_term original.term ids = ok original.term) :
    ∃ (base : Nat) (dense : U32) (final : ssa.SsaBlock) (entry : List ssa.ValId) (terminal : FullSsa.Term),
      f.blocks.val[dense.val]? = some final ∧
      CoreToFullSsa.term f base entry (fun _ => none) original.term (CoreToFullSsa.programLink core) =
        some terminal ∧
      (code f.mod_atom.val)[CoreToFullSsa.blockPc f base dense.val + final.instrs.val.length]? =
        some (.reference (.control terminal)) := by
  obtain ⟨_, ids, _, _, _, _, _, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits lifted.compaction
  obtain ⟨dense, moved, final, _, _, _, remapped, finalRow, _, _, finalTerm, _⟩ :=
    retained i original row reached
  have unchanged := Result.ok_injective (remapped.2.2.2.symm.trans (same (alloc.vec.Vec.deref ids)))
  obtain ⟨base, entry, term, _, translated, placed, _⟩ :=
    LiftSsaExt.linked_row projected lifted.installed finalRow
  rw [finalTerm, unchanged] at translated
  exact ⟨base, dense, final, entry.params.val, term, finalRow, translated, placed⟩

private theorem advance_jump (runtime : Runtime World) (state : State World) (pc : Nat) :
    ∃ trace next, jump runtime state pc = .next trace next ∧
      eraseRuntimeEvents trace = [] ∧ next.frame = (state.atPc pc).frame ∧
      next.stack = state.stack ∧ next.process = { state.process with reds := next.process.reds } := by
  unfold jump
  split
  · exact ⟨(state.charge runtime 1).1, (state.charge runtime 1).2.atPc pc, rfl,
      by simp only [State.charge, Spec.charge]; split <;> rfl, rfl, rfl, rfl⟩
  · exact ⟨[], state.atPc pc, rfl, rfl, rfl, rfl, by cases state; rfl⟩

private theorem charge_events (runtime : Runtime World) (state : State World) :
    eraseRuntimeEvents (state.charge runtime 1).1 = [] := by
  simp only [State.charge, Spec.charge]
  split <;> rfl

private theorem observed_jump (runtime : Runtime World) (state : State World) {pc : Nat}
    {trace : Trace} {next : State World} (run : jump runtime state pc = .next trace next) :
    eraseRuntimeEvents trace = [] := by
  obtain ⟨_, _, actual, observed, _⟩ := advance_jump runtime state pc
  rw [run] at actual
  exact (TracedStep.next.inj actual).1.symm ▸ observed

/-- An unconditional edge copies all block arguments from the predecessor
register file before charging reductions, whether it goes forward or back. -/
theorem jump_with_arguments (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block)
    (before target : State World) (pc : Nat) (edge : FullSsa.Edge)
    {writes : List (Nat × FullVal)}
    (sourceAt : source.fetch before.frame.point = some (.reference (.jump pc)))
    (atCode : (code target.currentModule)[target.frame.point.pc]? =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (arguments : edge.arguments.mapM (fun (slot, value) =>
      (value.read target.frame.regs).map (slot, ·)) = some writes) :
    let written := target.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) target.frame.regs)
    ∃ (left right : Trace) (sourceNext targetNext : State World),
      LiftGuard.sourceStep runtime source before = .next left sourceNext ∧
      LiftSsaExt.step runtime (.extended tables code) target = .next right targetNext ∧
      eraseRuntimeEvents left = eraseRuntimeEvents right ∧
      sourceNext.frame = (before.atPc pc).frame ∧ targetNext.frame = (written.atPc edge.target).frame ∧
      sourceNext.stack = before.stack ∧ targetNext.stack = target.stack ∧
      sourceNext.process = { before.process with reds := sourceNext.process.reds } ∧
      targetNext.process = { target.process with reds := targetNext.process.reds } := by
  dsimp only
  obtain ⟨left, sourceNext, jumpSource, silent, sourceFrame, sourceStack, sourceProcess⟩ :=
    advance_jump runtime before pc
  let written := target.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) target.frame.regs)
  obtain ⟨right, targetNext, jumpTarget, silentTarget, targetFrame, targetStack, targetProcess⟩ :=
    advance_jump runtime written edge.target
  have targetStep : LiftSsaExt.step runtime (.extended tables code) target = jump runtime written edge.target := by
    simp only [LiftSsaExt.step, atCode, LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm]
    change FullSsa.execEdge runtime target edge = _
    unfold FullSsa.execEdge
    rw [arguments]
  have sourceStep := LiftGuard.source_fetch_reference runtime source before sourceAt
  exact ⟨left, right, sourceNext, targetNext, sourceStep.trans jumpSource, targetStep.trans jumpTarget,
    silent.trans silentTarget.symm, sourceFrame, targetFrame, sourceStack, targetStack,
    sourceProcess, targetProcess⟩

private theorem edge_values (registers : RegFile) (entry : List ssa.ValId)
    {params args : List ssa.ValId} {values : List FullVal}
    (arity : params.length = args.length)
    (read : args.mapM (fun id => (CoreToFullSsa.operand entry id).read registers) = some values) :
    ((params.zip args).map fun (dst, arg) => (CoreToFullSsa.slot entry dst,
        CoreToFullSsa.operand entry arg)).mapM (fun (slot, operand) =>
          (operand.read registers).map (slot, ·)) = some ((params.map (CoreToFullSsa.slot entry)).zip values) ∧
    params.length = values.length := by
  induction params generalizing args values with
  | nil =>
    cases args with
    | nil =>
      obtain rfl : [] = values := Option.some.inj read
      exact ⟨rfl, rfl⟩
    | cons _ _ => simp at arity
  | cons dst params ih =>
    cases args with
    | nil => simp at arity
    | cons src args =>
      simp only [List.mapM_cons] at read
      obtain ⟨v, readValue, readTail⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨rest, readRest, result⟩ := Option.bind_eq_some_iff.mp readTail
      obtain rfl := Option.some.inj result
      obtain ⟨restValues, count⟩ := ih (Nat.succ.inj arity) readRest
      exact ⟨by simp [List.mapM_cons, readValue, restValues], by simp [count]⟩

private theorem write_edge_values (regs : RegFile) {slots : List Nat} {values : List FullVal}
    (width : slots.length = values.length) :
    regs.writeMany slots values = some ((slots.zip values).foldl
      (fun rs (dst, value) => rs.write dst value) regs) := by
  induction slots generalizing regs values with
  | nil => cases values <;> simp_all [RegFile.writeMany]
  | cons s ss ih =>
    cases values with
    | nil => simp at width
    | cons v vs => exact ih (regs.write s v) (Nat.succ.inj width)

/-- The exact projected edge transfers the predecessor bindings in parameter
order. Distinct CoreSSA parameters give distinct target slots, so each
slot reads the value of its paired argument after the parallel transfer. -/
theorem linked_edge_bindings {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dest : ssa.BlockId} {block : ssa.SsaBlock} {args : List ssa.ValId}
    {edge : FullSsa.Edge} {values : List FullVal} (registers : RegFile)
    (atDest : f.blocks.val[dest.val]? = some block)
    (lowered : CoreToFullSsa.edge f base entry dest args = some edge)
    (read : args.mapM (fun id => (CoreToFullSsa.operand entry id).read registers) = some values)
    (distinct : block.params.val.Nodup) :
    ∃ writes, edge.arguments.mapM (fun (slot, operand) => (operand.read registers).map (slot, ·)) = some writes ∧
      ∀ id value, (id, value) ∈ block.params.val.zip values →
        (writes.foldl (fun rs (slot, v) => rs.write slot v) registers) (CoreToFullSsa.slot entry id) = some value := by
  by_cases arity : block.params.val.length = args.length
  · simp [CoreToFullSsa.edge, atDest, arity] at lowered
    obtain rfl := lowered
    obtain ⟨collected, width⟩ := edge_values registers entry arity read
    refine ⟨_, collected, ?_⟩
    intro id value paired
    have slotPair : (CoreToFullSsa.slot entry id, value) ∈
        (block.params.val.map (CoreToFullSsa.slot entry)).zip values := by
      rw [List.zip_map_left]
      exact List.mem_map.mpr ⟨(id, value), paired, rfl⟩
    exact BeamcProofs.Opt.FullPassSound.writeMany_read_result
      (write_edge_values registers (by simpa using width))
      (distinct.map (CoreToFullSsa.slot_injective entry)) slotPair
  · simp [CoreToFullSsa.edge, atDest, arity] at lowered

/-- The linked edge and the actual successor block initialization agree
on all live X and Y registers when the edge arguments carry the source values
in parameter order. The block reset eliminates stale predecessor bindings. -/
theorem linked_edge_entry {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {inputState : FnLift} {block : Usize} {start : FnLift × Usize} {id : U32}
    {row compacted : ssa.SsaBlock} {slots : alloc.vec.Vec U32}
    {dest : ssa.BlockId} {args : List ssa.ValId} {edge : FullSsa.Edge} {values : List FullVal}
    (source target : RegFile)
    (started : LiftLiteral.BlockStarts inputState block start)
    (numbered : inputState.ssa_of.val[block.val]? = some id)
    (atRow : inputState.blocks.val[id.val]? = some row)
    (atSlots : inputState.param_regs.val[block.val]? = some slots)
    (distinctRegs : slots.val.Nodup) (distinctParams : compacted.params.val.Nodup)
    (atDest : f.blocks.val[dest.val]? = some compacted) (sameParams : compacted.params = row.params)
    (lowered : CoreToFullSsa.edge f base entry dest args = some edge)
    (reads : args.mapM (fun id => (CoreToFullSsa.operand entry id).read target) = some values)
    (sourceValues : ∀ (i : Nat) (slot : U32), slots.val[i]? = some slot →
      ∃ value, values[i]? = some value ∧
        source (if slot.val < inputState.lay.nx.val then slot.val
          else 1024 + (slot.val - inputState.lay.nx.val)) = some value) :
    ∃ writes, edge.arguments.mapM (fun (slot, operand) => (operand.read target).map (slot, ·)) = some writes ∧
      LiftFrame.RegistersAgree start.1 entry source
        (writes.foldl (fun rs (slot, value) => rs.write slot value) target) := by
  obtain ⟨writes, collected, copied⟩ := linked_edge_bindings target atDest lowered reads distinctParams
  obtain ⟨layout, _, fromParam⟩ := LiftLiteral.block_start_registers started numbered atRow atSlots distinctRegs
  have registerValue (r : Nat) (valId : ssa.ValId) (binding : start.1.regs.val[r]? = some (some valId)) :
      source (if r < inputState.lay.nx.val then r else 1024 + (r - inputState.lay.nx.val)) =
        (writes.foldl (fun rs (slot, value) => rs.write slot value) target) (CoreToFullSsa.slot entry valId) := by
    obtain ⟨i, slot, address, slotAt, nameAt⟩ := fromParam r valId binding
    obtain ⟨value, valueAt, sourceAt⟩ := sourceValues i slot slotAt
    have paired : (compacted.params.val.zip values)[i]? = some (valId, value) := by
      rw [sameParams, List.getElem?_zip_eq_some]
      exact ⟨nameAt, valueAt⟩
    rw [address] at sourceAt
    exact sourceAt.trans (copied _ _ (List.mem_of_getElem? paired)).symm
  refine ⟨writes, collected, ?_, ?_⟩
  · intro i inX valId binding
    rw [layout] at inX
    simpa only [ite_eq_left inX] using registerValue i valId binding
  · intro i _ valId binding
    rw [layout] at binding
    have outsideX : ¬ inputState.lay.nx.val + i < inputState.lay.nx.val := by omega
    simpa only [ite_eq_right outsideX, Nat.add_sub_cancel_left] using
      registerValue (inputState.lay.nx.val + i) valId binding

private theorem arithmetic_outcome (runtime : Runtime World) (caller : Nat)
    (process : Process World) (kind : ssa.lift.ArithmeticOp) (lhs rhs : FullVal) :
    (LiftControl.arithmeticPrim kind).eval runtime caller process [lhs, rhs] =
      match lhs, rhs with
      | .int x, .int y => .values [LiftControl.arithmeticValue x y kind] process []
      | _, _ => .failed ⟨.error, .atom atomBadarith, .nil⟩ process [] := by
  cases kind <;> cases lhs <;> first | rfl | cases rhs <;> rfl

private theorem nil_prepend (step : TracedStep (State World)) : TracedStep.prepend [] step = step := by
  cases step <;> rfl

/-- Both machines use the same integer result or raise `badarith` on the
same non-integer operand. On failure the machines unwind their respective
frames. The caller must relate their handlers and saved frames to extend
this local theorem through an exception. -/
theorem arithmetic_steps (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block)
    (before target : State World) (kind : ssa.lift.ArithmeticOp)
    (src : List FullBeam.Src) (operands : List FullSsa.Operand)
    (sourceDst targetDst : Nat) (lhs rhs : FullVal)
    (sourceAt : source.fetch before.frame.point =
      some (.reference (.exec (LiftControl.arithmeticPrim kind) src [sourceDst])))
    (targetAt : (code target.currentModule)[target.frame.point.pc]? = some (.reference
      (.prim ⟨LiftControl.arithmeticPrim kind, operands, [targetDst], none⟩)))
    (sourceRead : src.mapM (FullBeam.Src.read before.frame.regs) = some [lhs, rhs])
    (targetRead : operands.mapM (FullSsa.Operand.read target.frame.regs) = some [lhs, rhs]) :
    match lhs, rhs with
    | .int x, .int y =>
      let value := LiftControl.arithmeticValue x y kind
      LiftGuard.sourceStep runtime source before =
        .next [] (before.advance.withRegs (before.frame.regs.write sourceDst value)) ∧
      LiftSsaExt.step runtime (.extended tables code) target =
        .next [] (target.advance.withRegs (target.frame.regs.write targetDst value))
    | _, _ =>
      let exception : Exception := ⟨.error, .atom atomBadarith, .nil⟩
      LiftGuard.sourceStep runtime source before = before.raise exception ∧
      LiftSsaExt.step runtime (.extended tables code) target = target.raise exception := by
  have beamStep := LiftGuard.source_fetch_reference runtime source before sourceAt
  simp only [beamStep, FullBeam.exec, sourceRead, LiftSsaExt.step, targetAt, LiftSsaExt.exec,
    FullSsa.exec, FullSsa.execPrim, targetRead, arithmetic_outcome]
  cases lhs <;> first
    | solve | constructor <;> simp [nil_prepend]
    | cases rhs <;> constructor <;> simp [nil_prepend, RegFile.writeMany,
        FullSsa.bindResults, State.advance, State.atPc, State.withRegs]

private theorem unwind_unhandled (process : Process World) (exception : Exception)
    (frame : Frame) (stack : List Continuation) (unhandled : frame.handlers = [])
    (savedUnhandled : ∀ caller ∈ stack, caller.frame.handlers = []) :
    unwind process exception frame stack = .done [.evExit exception] (.exited exception) := by
  induction stack generalizing frame with
  | nil => simp [unwind, unhandled]
  | cons caller rest ih =>
    rw [unwind, unhandled]
    exact ih caller.frame (savedUnhandled caller (List.mem_cons_self))
      (fun c mem => savedUnhandled c (List.mem_cons_of_mem _ mem))

/-- With no handler in either active or saved frame, the corresponding
arithmetic failure exits both machines with the exact same event and reason. -/
theorem unhandled_badarith (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block)
    (s t : State World) (kind : ssa.lift.ArithmeticOp)
    (src : List FullBeam.Src) (operands : List FullSsa.Operand)
    (sourceDst targetDst : Nat) (lhs rhs : FullVal)
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (LiftControl.arithmeticPrim kind) src [sourceDst])))
    (targetAt : (code t.currentModule)[t.frame.point.pc]? = some (.reference
      (.prim ⟨LiftControl.arithmeticPrim kind, operands, [targetDst], none⟩)))
    (sourceRead : src.mapM (FullBeam.Src.read s.frame.regs) = some [lhs, rhs])
    (targetRead : operands.mapM (FullSsa.Operand.read t.frame.regs) = some [lhs, rhs])
    (nonInteger : ∀ x y, lhs ≠ .int x ∨ rhs ≠ .int y)
    (noSourceHandler : s.frame.handlers = []) (noTargetHandler : t.frame.handlers = [])
    (noSourceSaved : ∀ caller ∈ s.stack, caller.frame.handlers = [])
    (noTargetSaved : ∀ caller ∈ t.stack, caller.frame.handlers = []) :
    let exception : Exception := ⟨.error, .atom atomBadarith, .nil⟩
    LiftGuard.sourceStep runtime source s = .done [.evExit exception] (.exited exception) ∧
    LiftSsaExt.step runtime (.extended tables code) t = .done [.evExit exception] (.exited exception) := by
  have step := arithmetic_steps runtime source tables code s t kind src operands
    sourceDst targetDst lhs rhs sourceAt targetAt sourceRead targetRead
  let exception : Exception := ⟨.error, .atom atomBadarith, .nil⟩
  have finish (failure : LiftGuard.sourceStep runtime source s = s.raise exception ∧
      LiftSsaExt.step runtime (.extended tables code) t = t.raise exception) :
      LiftGuard.sourceStep runtime source s = .done [.evExit exception] (.exited exception) ∧
      LiftSsaExt.step runtime (.extended tables code) t = .done [.evExit exception] (.exited exception) :=
    ⟨failure.1.trans (unwind_unhandled _ _ _ _ noSourceHandler noSourceSaved),
      failure.2.trans (unwind_unhandled _ _ _ _ noTargetHandler noTargetSaved)⟩
  cases lhs <;> first
  | exact finish step
  | rename_i x
    cases rhs <;> first
    | exact finish step
    | rename_i y
      exact False.elim ((nonInteger x y).elim (· rfl) (· rfl))

/-- Match the source guard's pass or fail transition with the real boolean
slot and the compiled parameter transfer. Backward branches may charge
either machine, independently of the other machine's remaining budget. -/
theorem guard_transfer (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block)
    (before target : State World) {op : LiftSsaExt.Primitive} {inputs : List FullSsa.Operand}
    {terms : List FullVal} {dst failure : Nat} {yes no : FullSsa.Edge} {passes : Bool}
    {values : List (Nat × FullVal)}
    (beamStep : LiftGuard.sourceStep runtime source before =
      if passes then .next [] before.advance else jump runtime before failure)
    (testAt : (code target.currentModule)[target.frame.point.pc]? =
      some (.primitive op inputs [dst] none))
    (branchAt : (code target.currentModule)[target.frame.point.pc + 1]? =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (readInputs : inputs.mapM (FullSsa.Operand.read target.frame.regs) = some terms)
    (eval : op.eval runtime target.currentModule target.process terms = .values [.bool passes] target.process [])
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values) :
    ∃ (left right : Trace) (s t : State World),
      LiftGuard.sourceStep runtime source before = .next left s ∧
      Steps (LiftSsaExt.step runtime (.extended tables code)) target right t ∧
      eraseRuntimeEvents left = eraseRuntimeEvents right ∧
      (if passes then s = before.advance else jump runtime before failure = .next left s) ∧
      jump runtime (target.advance.withRegs (values.foldl (fun rs (slot, value) => rs.write slot value)
        (target.frame.regs.write dst (.bool passes)))) (if passes then yes else no).target = .next right t := by
  obtain ⟨right, next, jumped, targetSteps⟩ :=
    LiftSsaExt.boolean_branch_transfer runtime tables code target testAt branchAt readInputs eval readEdge
  have observed := observed_jump runtime _ jumped
  cases passes
  · obtain ⟨left, s, step, silent, _⟩ := advance_jump runtime before failure
    exact ⟨left, right, s, next, beamStep.trans step, targetSteps, silent.trans observed.symm, step, jumped⟩
  · exact ⟨[], right, before.advance, next, beamStep, targetSteps, observed.symm, rfl, jumped⟩

theorem source_type_guard (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (before : State World) {test : LiftGuard.SourceGuard} {value : FullVal}
    (fetched : source.fetch before.frame.point = some (.guard test))
    (read : test.subject.read before.frame.regs = some value) :
    ∃ passes : Bool,
      (∀ (caller : Nat) (proc : Process World),
        test.guard.primitive.eval runtime caller proc [value] = .values [.bool passes] proc []) ∧
      LiftGuard.sourceStep runtime source before =
        if passes then .next [] before.advance else jump runtime before test.failure := by
  cases source with
  | reference old => simp [LiftGuard.SourceProgram.fetch, Option.map_eq_some_iff] at fetched
  | extended tables code =>
    have step : LiftGuard.sourceStep runtime (.extended tables code) before = test.step runtime before := by
      simp only [LiftGuard.sourceStep, State.currentModule]
      rw [show (code before.frame.point.modAtom)[before.frame.point.pc]? = _ from fetched]
    have eval : ∃ passes, ∀ (caller : Nat) (proc : Process World),
        test.guard.primitive.eval runtime caller proc [value] = .values [.bool passes] proc [] := by
      cases test.guard <;> exact ⟨_, fun _ _ => rfl⟩
    obtain ⟨passes, eval⟩ := eval
    refine ⟨passes, eval, ?_⟩
    cases passes <;> simp [step, LiftGuard.SourceGuard.step, read, eval]

theorem source_comparison_guard (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (before : State World) {names : List String} {kind : ssa.CmpOp} {lhs rhs : FullBeam.Src}
    {x y : FullVal} {passes : Bool} {failure : Nat}
    (fetched : source.fetch before.frame.point = some (.reference
      (.exec (LiftCompare.comparisonPrim names kind) [lhs, rhs] [] (some failure))))
    (readLhs : lhs.read before.frame.regs = some x) (readRhs : rhs.read before.frame.regs = some y)
    (decides : LiftCompare.comparisonResult names x y kind = some passes) :
    LiftGuard.sourceStep runtime source before =
      if passes then .next [] before.advance else jump runtime before failure := by
  have step := LiftGuard.source_fetch_reference runtime source before fetched
  have decision := LiftCompare.comparison_eval runtime before.currentModule before.process names kind x y passes decides
  cases passes <;> simp [step, FullBeam.exec, readLhs, readRhs, decision,
    RegFile.writeMany, nil_prepend, State.withRegs, State.advance, State.atPc]

inductive CallSite where
  | direct
  | resolved (m f : Nat)
  | fallback (m f : Nat) (modOperand funOperand : FullSsa.Operand)

def CallSite.source (site : CallSite) (pc : Nat) (args : List FullBeam.Src) (mode : CallMode) : FullBeam.Instr :=
  match site with
  | .direct => .callLocal pc args mode
  | .resolved m f | .fallback m f _ _ => .callExt m f args mode

def CallSite.target (site : CallSite) (pc : Nat) (args : List FullSsa.Operand) (mode : CallMode) : FullSsa.Term :=
  match site with
  | .direct => .callDirect pc args mode
  | .resolved m f => .callImport m f args mode
  | .fallback _ _ m f => .callApply m f args mode

def CallSite.module (site : CallSite) (s : State World) : Nat :=
  match site with
  | .direct => s.currentModule
  | .resolved m _ | .fallback m _ _ _ => m

def CallSite.extraEvents (site : CallSite) (values : List FullVal) : Trace :=
  match site with
  | .direct | .resolved _ _ => []
  | .fallback m f _ _ => [.evApply m f values]

def CallSite.resolves (site : CallSite) (source : FullBeam.Program) (target : FullSsa.Program)
    (t : State World) (sourcePc targetPc arity : Nat) : Prop :=
  match site with
  | .direct => True
  | .resolved m f => source.exports m f arity = .function sourcePc ∧
      target.exports m f arity = .function targetPc
  | .fallback m f modOperand funOperand =>
      modOperand.read t.frame.regs = some (.atom m) ∧ funOperand.read t.frame.regs = some (.atom f) ∧
      source.exports m f arity = .function sourcePc ∧ target.exports m f arity = .function targetPc

def afterCall (s : State World) (point : Point) (values : List FullVal) (mode : CallMode) : State World :=
  ⟨⟨point, fun i => values[i]?, [], none⟩,
    match mode with
    | .tail => s.stack
    | .keep dst => ⟨s.advance.frame, dst, none⟩ :: s.stack
    | .keepMany dest => ⟨s.advance.frame, 0, some dest⟩ :: s.stack,
    s.process⟩

/-- Ordinary and tail entries preserve the same passed values with their
own PCs and continuations. Only the exact fallback site emits an extra
`evApply`, after the target's charge. -/
theorem call_entry_steps (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block)
    (s t : State World) (site : CallSite) {sourcePc targetPc : Nat}
    {args : List FullBeam.Src} {operands : List FullSsa.Operand} {values : List FullVal}
    {sourceMode targetMode : CallMode}
    (sourceAt : source.fetch s.frame.point = some (.reference (site.source sourcePc args sourceMode)))
    (targetAt : (code t.currentModule)[t.frame.point.pc]? =
      some (.reference (.control (site.target targetPc operands targetMode))))
    (sourceArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetArgs : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (resolves : site.resolves source.tables tables t sourcePc targetPc values.length) :
    LiftGuard.sourceStep runtime source s = .next (s.charge runtime 1).1
      (afterCall (s.charge runtime 1).2 ⟨site.module s, sourcePc⟩ values sourceMode) ∧
    LiftSsaExt.step runtime (.extended tables code) t =
      .next ((t.charge runtime 1).1 ++ site.extraEvents values)
      (afterCall (t.charge runtime 1).2 ⟨site.module t, targetPc⟩ values targetMode) := by
  rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
  simp only [LiftSsaExt.step, targetAt, LiftSsaExt.exec, FullSsa.exec]
  cases site with
  | direct =>
    simp [CallSite.source, CallSite.target, CallSite.module, CallSite.extraEvents,
      FullBeam.exec, FullSsa.execTerm, sourceArgs, targetArgs, callLocal, enterCall, afterCall, TracedStep.prepend,
      State.currentModule, State.charge]
    exact ⟨rfl, rfl⟩
  | resolved m f =>
    obtain ⟨resolvedSource, resolvedTarget⟩ := resolves
    simp [CallSite.source, CallSite.target, CallSite.module, CallSite.extraEvents, FullBeam.exec,
      FullSsa.execTerm, sourceArgs, targetArgs, callExt, invokeExport, resolvedSource, resolvedTarget,
      enterCall, afterCall, TracedStep.prepend]
    exact ⟨rfl, rfl⟩
  | fallback m f modOperand funOperand =>
    obtain ⟨mRead, fRead, resolvedSource, resolvedTarget⟩ := resolves
    simp [CallSite.source, CallSite.target, CallSite.module, CallSite.extraEvents, FullBeam.exec,
      FullSsa.execTerm, sourceArgs, targetArgs, callExt, apply, invokeExport, resolvedSource, resolvedTarget,
      mRead, fRead, enterCall, afterCall, TracedStep.prepend]
    exact ⟨rfl, rfl⟩

theorem stack_reset_step (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s t : State World) {state after : FnLift} {entry : List ssa.ValId}
    {input : LiftInput} {index block : Usize} {instruction : beam.BeamInstr}
    (bytecode : input.m.code.val[index.val]? = some instruction)
    (opcode : instruction.opcode = 12#u16 ∨ instruction.opcode = 18#u16)
    (reset : FnLift.kill_y state = ok after)
    (fetched : source.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))))
    (agree : LiftFrame.RegistersAgree state entry s.frame.regs t.frame.regs) :
    FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
    LiftGuard.sourceStep runtime source s = .next [] s.advance ∧
    LiftFrame.RegistersAgree after entry s.advance.frame.regs t.frame.regs := by
  have run := LiftGuard.source_fetch_reference runtime source s fetched
  refine ⟨LiftFrame.stack_reset_dispatch state after input index block bytecode opcode reset, ?_,
    LiftFrame.registers_agree_after_reset reset agree⟩
  rw [run]
  simp [FullBeam.exec, jump, State.advance]

theorem frame_move_step (runtime : Runtime World) (program : LiftGuard.SourceProgram)
    (source target : State World) (state : FnLift) (input : LiftInput)
    (index block : Usize) (entry : List ssa.ValId)
    {instruction : beam.BeamInstr} {src dst : LiftFrame.Register} {srcSlot dstSlot : U32}
    {id : ssa.ValId} {value : FullVal}
    (bytecode : input.m.code.val[index.val]? = some instruction) (opcode : instruction.opcode = 64#u16)
    (arguments : instruction.args.val = [src.operand, dst.operand])
    (srcRange : src.inRange state) (dstRange : dst.inRange state) (xFits : state.lay.nx.val ≤ 1024)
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
  obtain ⟨after, emitted, blocks, successor⟩ := LiftFrame.frame_move_registers source.frame.regs target.frame.regs
    state input index block entry bytecode opcode arguments srcRange dstRange xFits srcMapped dstMapped
    binding inside sourceRead agree
  refine ⟨after, emitted, blocks, ?_, successor⟩
  rw [LiftGuard.source_fetch_reference runtime program source sourceAt]
  simp [FullBeam.exec, FullBeam.Src.read, sourceRead, Prim.eval, RegFile.writeMany,
    State.advance, State.atPc, State.withRegs]

theorem return_to_caller (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block) (s t : State World)
    {beamCaller ssaCaller : Frame} {beamStack ssaStack : List Continuation}
    {dst : Nat} {operand : FullSsa.Operand} {value : FullVal}
    (sourceAt : source.fetch s.frame.point = some (.reference (.ret (.reg 0))))
    (targetAt : (code t.currentModule)[t.frame.point.pc]? = some (.reference (.control (.retMany [operand]))))
    (sourceRead : s.frame.regs 0 = some value) (targetRead : operand.read t.frame.regs = some value)
    (sourceStack : s.stack = ⟨beamCaller, 0, none⟩ :: beamStack)
    (targetStack : t.stack = ⟨ssaCaller, 0, some [dst]⟩ :: ssaStack) :
    LiftGuard.sourceStep runtime source s =
      .next [] ⟨{ beamCaller with regs := beamCaller.regs.write 0 value }, beamStack, s.process⟩ ∧
    LiftSsaExt.step runtime (.extended tables code) t =
      .next [] ⟨{ ssaCaller with regs := ssaCaller.regs.write dst value }, ssaStack, t.process⟩ := by
  rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
  simp [FullBeam.exec, FullBeam.Src.read, sourceRead, LiftSsaExt.step, targetAt, LiftSsaExt.exec,
    FullSsa.exec, FullSsa.execTerm, targetRead, returnValue, returnValues, sourceStack,
    targetStack, RegFile.writeMany]

theorem top_return (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block) (s t : State World)
    {operand : FullSsa.Operand} {value : FullVal}
    (sourceAt : source.fetch s.frame.point = some (.reference (.ret (.reg 0))))
    (targetAt : (code t.currentModule)[t.frame.point.pc]? = some (.reference (.control (.retMany [operand]))))
    (sourceRead : s.frame.regs 0 = some value) (targetRead : operand.read t.frame.regs = some value)
    (sourceStack : s.stack = []) (targetStack : t.stack = []) :
    LiftGuard.sourceStep runtime source s = .done [.evReturn value] (.returned value) ∧
    LiftSsaExt.step runtime (.extended tables code) t = .done [.evReturn value] (.returned value) := by
  rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
  simp [FullBeam.exec, FullBeam.Src.read, sourceRead, LiftSsaExt.step, targetAt, LiftSsaExt.exec,
    FullSsa.exec, FullSsa.execTerm, targetRead, returnValue, returnValues, sourceStack, targetStack]

/-- A live source point and a live SSA point in the same installed function.
`state` is the compiler's register state for the point in the emitted code.
The target PC is calculated from the actual function and compacted row. -/
structure FrameSite (core : ssa.SsaProgram) (source target : Frame) : Prop where
  placed : ∃ (f : ssa.SsaFunction) (lifted : LinkedLift core f)
      (context : Frontend.Context) (bytecodeIndex : Usize) (state : FnLift)
      (base offset : Nat) (current dense : U32) (orig prefixRow row entry : ssa.SsaBlock)
      (visited : alloc.vec.Vec U32),
    context.module = lifted.input.m ∧
    context.offsets[bytecodeIndex.val]? = some source.point.pc ∧
    lifted.emitsAt bytecodeIndex state ∧
    state.cur = some current ∧ state.blocks.val[current.val]? = some prefixRow ∧
    lifted.emitted.blocks.val[current.val]? = some orig ∧
    LiftReachability.Reachable lifted.emitted.blocks current.val ∧
    visited.val.length = lifted.emitted.blocks.val.length ∧
    (∀ i, BeamcProofs.Ssa.marked visited.val i ↔ LiftReachability.Reachable lifted.emitted.blocks i) ∧
    dense.val = LiftNumbering.reachableRank visited.val current.val ∧
    source.point.modAtom = context.modAtom ∧ context.modAtom = f.mod_atom.val ∧
    (CoreToFullSsa.programLink core).callee f.id = some (f, base) ∧
    f.blocks.val[dense.val]? = some row ∧ f.blocks.val.head? = some entry ∧
    prefixRow.instrs.val <+: orig.instrs.val ∧
    orig.instrs.val.length ≤ row.instrs.val.length ∧ row.instrs.val.length ≤ orig.instrs.val.length + 1 ∧
    offset = prefixRow.instrs.val.length + (row.instrs.val.length - orig.instrs.val.length) ∧
    target.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base dense.val + offset⟩ ∧
    LiftFrame.RegistersAgree state entry.params.val source.regs target.regs

private theorem header_width (header : Bool) (instructions : List ssa.SsaInstr) :
    instructions.length ≤ (LiftCompaction.headerInstructions header instructions).length ∧
      (LiftCompaction.headerInstructions header instructions).length ≤ instructions.length + 1 := by
  cases header
  · simp [LiftCompaction.headerInstructions]
  · cases instructions with
    | nil => simp [LiftCompaction.headerInstructions]
    | cons first rest => cases first <;> simp [LiftCompaction.headerInstructions]

/-- An actual emission prefix and the register relation determine the
successor's dense row and exact target PC by the production compactor.
The caller supplies the source bytecode position and its live names. -/
theorem LinkedLift.frame_site {core : ssa.SsaProgram} {f : ssa.SsaFunction}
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
    (linked : (CoreToFullSsa.programLink core).callee f.id = some (f, base))
    (entryAt : f.blocks.val.head? = some entry)
    (registers : LiftFrame.RegistersAgree state entry.params.val source.regs target.regs) :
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
  exact ⟨point, ⟨f, lifted, context, bytecode, state, base, offset, current, dense, original, before,
    final, entry, visited, sameModule, sourcePc, emission, active, prefixAt, originalAt, reached,
    size, marked, rank, sourceMod, functionMod, linked, atFinal, entryAt, instructions, lower, upper,
    rfl, rfl, registers⟩⟩

/-- A saved caller stores both its resume PCs and the respective result
slots. The register agreement holds after placing any returned value. -/
def SavedFramesAgree (core : ssa.SsaProgram) (source target : Continuation) : Prop :=
  ∃ dst, source.dst = 0 ∧ source.workerDsts = none ∧ target.workerDsts = some [dst] ∧
    ∀ value, FrameSite core
      { source.frame with regs := source.frame.regs.write 0 value }
      { target.frame with regs := target.frame.regs.write dst value }

structure StatesAgree (core : ssa.SsaProgram) (s t : State World) : Prop where
  active : FrameSite core s.frame t.frame
  saved : List.Forall₂ (SavedFramesAgree core) s.stack t.stack
  process : { s.process with reds := 0 } = { t.process with reds := 0 }

inductive CallContinuationsAgree (core : ssa.SsaProgram) (s t : State World) : CallMode → CallMode → Prop
  | tail : CallContinuationsAgree core s t .tail .tail
  | resume (dst : Nat) : SavedFramesAgree core ⟨s.advance.frame, 0, none⟩
      ⟨t.advance.frame, 0, some [dst]⟩ → CallContinuationsAgree core s t (.keep 0) (.keepMany [dst])

theorem call_preserves_agreement {core : ssa.SsaProgram} (runtime : Runtime World)
    (s t : State World) (sourceEntry targetEntry : Point) (values : List FullVal)
    {sourceMode targetMode : CallMode}
    (agreement : StatesAgree core s t)
    (continuations : CallContinuationsAgree core s t sourceMode targetMode)
    (callee : FrameSite core ⟨sourceEntry, fun i => values[i]?, [], none⟩
      ⟨targetEntry, fun i => values[i]?, [], none⟩) :
    StatesAgree core (afterCall (s.charge runtime 1).2 sourceEntry values sourceMode)
      (afterCall (t.charge runtime 1).2 targetEntry values targetMode) := by
  have sourceProcess : { (s.charge runtime 1).2.process with reds := 0 } = { s.process with reds := 0 } := rfl
  have targetProcess : { (t.charge runtime 1).2.process with reds := 0 } = { t.process with reds := 0 } := rfl
  refine ⟨callee, ?_, sourceProcess.trans (agreement.process.trans targetProcess.symm)⟩
  cases continuations with
  | tail => exact agreement.saved
  | resume dst current => exact .cons current agreement.saved

/-- Popping paired continuations restores their frame relation with the
actual return value. The machine budgets need not agree. -/
theorem return_preserves_agreement {core : ssa.SsaProgram} (s t : State World)
    {beamCaller ssaCaller : Frame} {beamStack ssaStack : List Continuation}
    {dst : Nat} (value : FullVal) (agreement : StatesAgree core s t)
    (sourceStack : s.stack = ⟨beamCaller, 0, none⟩ :: beamStack)
    (targetStack : t.stack = ⟨ssaCaller, 0, some [dst]⟩ :: ssaStack) :
    StatesAgree core ⟨{ beamCaller with regs := beamCaller.regs.write 0 value }, beamStack, s.process⟩
      ⟨{ ssaCaller with regs := ssaCaller.regs.write dst value }, ssaStack, t.process⟩ := by
  have saved := agreement.saved
  rw [sourceStack, targetStack] at saved
  obtain ⟨head, rest⟩ := List.forall₂_cons.mp saved
  obtain ⟨dest, _, _, same, resume⟩ := head
  have id : dst = dest := by simpa using same
  subst dest
  exact ⟨resume value, rest, agreement.process⟩

/-- A target trace with its source-facing observations. Only a matched
named-import fallback may omit an application event. Its actual fetch and
paired source instruction retain that provenance for every occurrence. -/
inductive ObservedSteps (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block) :
    State World → Trace → Trace → State World → Prop where
  | refl (s) : ObservedSteps runtime source tables code s [] [] s
  | steps {s t u : State World} {first rest visible : Trace} :
      Steps (LiftSsaExt.step runtime (.extended tables code)) s first t →
      ObservedSteps runtime source tables code t rest visible u →
      ObservedSteps runtime source tables code s (first ++ rest) (eraseRuntimeEvents first ++ visible) u
  | fallback {beam s t u : State World} {m f : Nat} {args : List FullBeam.Src}
      {mode targetMode : CallMode} {modOperand funOperand : FullSsa.Operand}
      {operands : List FullSsa.Operand} {values : List FullVal} {rest visible : Trace} :
      source.fetch beam.frame.point = some (.reference (.callExt m f args mode)) →
      (code s.currentModule)[s.frame.point.pc]? = some (.reference
        (.control (.callApply modOperand funOperand operands targetMode))) →
      args.mapM (FullBeam.Src.read beam.frame.regs) = some values →
      operands.mapM (FullSsa.Operand.read s.frame.regs) = some values →
      modOperand.read s.frame.regs = some (.atom m) →
      funOperand.read s.frame.regs = some (.atom f) →
      LiftSsaExt.step runtime (.extended tables code) s =
        .next ((s.charge runtime 1).1 ++ [.evApply m f values]) t →
      ObservedSteps runtime source tables code t rest visible u →
      ObservedSteps runtime source tables code s
        (((s.charge runtime 1).1 ++ [.evApply m f values]) ++ rest) visible u

theorem ObservedSteps.raw {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {tables : FullSsa.Program} {code : Nat → Array LiftSsaExt.Block}
    {s t : State World} {trace visible : Trace}
    (observed : ObservedSteps runtime source tables code s trace visible t) :
    Steps (LiftSsaExt.step runtime (.extended tables code)) s trace t := by
  induction observed with
  | refl => exact .refl _
  | steps run _ ih => exact run.append ih
  | fallback _ _ _ _ _ _ run _ ih => exact .next run ih

theorem ObservedSteps.append {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {tables : FullSsa.Program} {code : Nat → Array LiftSsaExt.Block}
    {s t u : State World} {first firstVisible rest restVisible : Trace}
    (initial : ObservedSteps runtime source tables code s first firstVisible t)
    (tail : ObservedSteps runtime source tables code t rest restVisible u) :
    ObservedSteps runtime source tables code s (first ++ rest) (firstVisible ++ restVisible) u := by
  induction initial with
  | refl => exact tail
  | steps run _ ih => simpa only [List.append_assoc] using ObservedSteps.steps run (ih tail)
  | fallback beamAt targetAt sourceArgs targetArgs mRead fRead run _ ih =>
    simpa only [List.append_assoc] using
      ObservedSteps.fallback beamAt targetAt sourceArgs targetArgs mRead fRead run (ih tail)

/-- An ordinary linked return realizes a silent target segment and restores
the saved caller's whole-state relation. -/
theorem matched_return (runtime : Runtime World) {core : ssa.SsaProgram} (source : LiftGuard.SourceProgram)
    (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block) (s t : State World)
    {beamCaller ssaCaller : Frame} {beamStack ssaStack : List Continuation}
    {dst : Nat} {operand : FullSsa.Operand} {value : FullVal}
    (sourceAt : source.fetch s.frame.point = some (.reference (.ret (.reg 0))))
    (targetAt : (code t.currentModule)[t.frame.point.pc]? = some (.reference (.control (.retMany [operand]))))
    (sourceRead : s.frame.regs 0 = some value) (targetRead : operand.read t.frame.regs = some value)
    (sourceStack : s.stack = ⟨beamCaller, 0, none⟩ :: beamStack)
    (targetStack : t.stack = ⟨ssaCaller, 0, some [dst]⟩ :: ssaStack)
    (agreement : StatesAgree core s t) :
    let s' := ⟨{ beamCaller with regs := beamCaller.regs.write 0 value }, beamStack, s.process⟩
    let t' := ⟨{ ssaCaller with regs := ssaCaller.regs.write dst value }, ssaStack, t.process⟩
    LiftGuard.sourceStep runtime source s = .next [] s' ∧
      ObservedSteps runtime source tables code t [] [] t' ∧ StatesAgree core s' t' := by
  dsimp only
  obtain ⟨left, right⟩ := return_to_caller runtime source tables code s t sourceAt targetAt
    sourceRead targetRead sourceStack targetStack
  exact ⟨left, .steps (.next right (.refl _)) (.refl _),
    return_preserves_agreement s t value agreement sourceStack targetStack⟩

theorem observed_call (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block)
    (s t : State World) (site : CallSite) {sourcePc targetPc : Nat}
    {args : List FullBeam.Src} {operands : List FullSsa.Operand} {values : List FullVal}
    {sourceMode targetMode : CallMode}
    (sourceAt : source.fetch s.frame.point = some (.reference (site.source sourcePc args sourceMode)))
    (targetAt : (code t.currentModule)[t.frame.point.pc]? =
      some (.reference (.control (site.target targetPc operands targetMode))))
    (sourceArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetArgs : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (resolves : site.resolves source.tables tables t sourcePc targetPc values.length) :
    LiftGuard.sourceStep runtime source s = .next (s.charge runtime 1).1
      (afterCall (s.charge runtime 1).2 ⟨site.module s, sourcePc⟩ values sourceMode) ∧
    ObservedSteps runtime source tables code t ((t.charge runtime 1).1 ++ site.extraEvents values)
      (eraseRuntimeEvents (s.charge runtime 1).1)
      (afterCall (t.charge runtime 1).2 ⟨site.module t, targetPc⟩ values targetMode) := by
  obtain ⟨sourceStep, targetStep⟩ :=
    call_entry_steps runtime source tables code s t site sourceAt targetAt sourceArgs targetArgs resolves
  refine ⟨sourceStep, ?_⟩
  rw [charge_events runtime s]
  cases site with
  | direct =>
    rw [show CallSite.direct.extraEvents values = [] from rfl, List.append_nil] at targetStep ⊢
    have observed := ObservedSteps.steps (source := source) (.next targetStep (.refl _)) (.refl _)
    simpa only [List.append_nil, charge_events runtime t] using observed
  | resolved m f =>
    rw [show (CallSite.resolved m f).extraEvents values = [] from rfl, List.append_nil] at targetStep ⊢
    have observed := ObservedSteps.steps (source := source) (.next targetStep (.refl _)) (.refl _)
    simpa only [List.append_nil, charge_events runtime t] using observed
  | fallback m f modOperand funOperand =>
    obtain ⟨mRead, fRead, _, _⟩ := resolves
    simpa only [List.append_nil, CallSite.extraEvents] using
      ObservedSteps.fallback sourceAt targetAt sourceArgs targetArgs mRead fRead targetStep (.refl _)

/-- The direct, resolved-import and fallback cases enter the same paired
callee relation. An ordinary call adds the corresponding result-bearing
continuations, and a tail call carries the existing stack forward. -/
theorem matched_call (runtime : Runtime World) {core : ssa.SsaProgram} (source : LiftGuard.SourceProgram)
    (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block)
    (s t : State World) (site : CallSite) {sourcePc targetPc : Nat}
    {args : List FullBeam.Src} {operands : List FullSsa.Operand} {values : List FullVal}
    {sourceMode targetMode : CallMode}
    (sourceAt : source.fetch s.frame.point = some (.reference (site.source sourcePc args sourceMode)))
    (targetAt : (code t.currentModule)[t.frame.point.pc]? =
      some (.reference (.control (site.target targetPc operands targetMode))))
    (sourceArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetArgs : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (resolves : site.resolves source.tables tables t sourcePc targetPc values.length)
    (agreement : StatesAgree core s t)
    (continuations : CallContinuationsAgree core s t sourceMode targetMode)
    (callee : FrameSite core ⟨⟨site.module s, sourcePc⟩, fun i => values[i]?, [], none⟩
      ⟨⟨site.module t, targetPc⟩, fun i => values[i]?, [], none⟩) :
    let s' := afterCall (s.charge runtime 1).2 ⟨site.module s, sourcePc⟩ values sourceMode
    let t' := afterCall (t.charge runtime 1).2 ⟨site.module t, targetPc⟩ values targetMode
    LiftGuard.sourceStep runtime source s = .next (s.charge runtime 1).1 s' ∧
      ObservedSteps runtime source tables code t ((t.charge runtime 1).1 ++ site.extraEvents values)
        (eraseRuntimeEvents (s.charge runtime 1).1) t' ∧ StatesAgree core s' t' := by
  dsimp only
  obtain ⟨beamRun, ssaRun⟩ := observed_call runtime source tables code s t site
    sourceAt targetAt sourceArgs targetArgs resolves
  exact ⟨beamRun, ssaRun, call_preserves_agreement runtime s t _ _ values agreement continuations callee⟩

private theorem restore_frame_agreement {core : ssa.SsaProgram} {s t s' t' : State World}
    (agreement : StatesAgree core s t) (active : FrameSite core s'.frame t'.frame)
    (sourceStack : s'.stack = s.stack) (targetStack : t'.stack = t.stack)
    (sourceProcess : s'.process = { s.process with reds := s'.process.reds })
    (targetProcess : t'.process = { t.process with reds := t'.process.reds }) :
    StatesAgree core s' t' := by
  refine ⟨active, ?_, ?_⟩
  · rw [sourceStack, targetStack]
    exact agreement.saved
  · rw [sourceProcess, targetProcess]
    exact agreement.process

/-- Parameter writing and reduction charging in a linked jump preserve the
stack and process relation. Only the destination's frame bindings change. -/
theorem matched_jump (runtime : Runtime World) {core : ssa.SsaProgram} (source : LiftGuard.SourceProgram)
    (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block)
    (s t : State World) (pc : Nat) (edge : FullSsa.Edge) {writes : List (Nat × FullVal)}
    (sourceAt : source.fetch s.frame.point = some (.reference (.jump pc)))
    (targetAt : (code t.currentModule)[t.frame.point.pc]? =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (arguments : edge.arguments.mapM (fun (slot, value) =>
      (value.read t.frame.regs).map (slot, ·)) = some writes)
    (agreement : StatesAgree core s t)
    (destination : FrameSite core (s.atPc pc).frame
      ((t.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) t.frame.regs)).atPc edge.target).frame) :
    ∃ (left right : Trace) (s' t' : State World),
      LiftGuard.sourceStep runtime source s = .next left s' ∧
      ObservedSteps runtime source tables code t right (eraseRuntimeEvents left) t' ∧
      StatesAgree core s' t' := by
  obtain ⟨left, right, s', t', beamRun, ssaRun, observe, sourceFrame, targetFrame,
    sourceStack, targetStack, sourceProcess, targetProcess⟩ :=
    jump_with_arguments runtime source tables code s t pc edge sourceAt targetAt arguments
  have active : FrameSite core s'.frame t'.frame := by rwa [sourceFrame, targetFrame]
  refine ⟨left, right, s', t', beamRun, ?_,
    restore_frame_agreement agreement active sourceStack targetStack sourceProcess targetProcess⟩
  have observed := ObservedSteps.steps (source := source) (.next ssaRun (.refl _)) (.refl _)
  simpa only [List.append_nil, observe] using observed

private theorem jump_state_fields (runtime : Runtime World) {before after : State World}
    {pc : Nat} {trace : Trace} (run : jump runtime before pc = .next trace after) :
    after.frame = (before.atPc pc).frame ∧ after.stack = before.stack ∧
      after.process = { before.process with reds := after.process.reds } := by
  obtain ⟨_, _, actual, _, frame, stack, process⟩ := advance_jump runtime before pc
  rw [run] at actual
  obtain rfl := (TracedStep.next.inj actual).2
  exact ⟨frame, stack, process⟩

/-- The two linked guard steps retain the same saved frames and process world.
The successor agreement is about the registers after the boolean write and
the parallel edge arguments have both been installed. -/
theorem matched_guard (runtime : Runtime World) {core : ssa.SsaProgram}
    (source : LiftGuard.SourceProgram) (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block)
    (s t : State World) {op : LiftSsaExt.Primitive} {inputs : List FullSsa.Operand}
    {terms : List FullVal} {dst failure : Nat} {yes no : FullSsa.Edge} {passes : Bool}
    {values : List (Nat × FullVal)}
    (beamStep : LiftGuard.sourceStep runtime source s =
      if passes then .next [] s.advance else jump runtime s failure)
    (testAt : (code t.currentModule)[t.frame.point.pc]? = some (.primitive op inputs [dst] none))
    (branchAt : (code t.currentModule)[t.frame.point.pc + 1]? =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (readInputs : inputs.mapM (FullSsa.Operand.read t.frame.regs) = some terms)
    (eval : op.eval runtime t.currentModule t.process terms = .values [.bool passes] t.process [])
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (t.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values)
    (agreement : StatesAgree core s t)
    (active : FrameSite core (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame
      ((t.withRegs (values.foldl (fun rs (slot, value) => rs.write slot value)
        (t.frame.regs.write dst (.bool passes)))).atPc (if passes then yes else no).target).frame) :
    ∃ (left right : Trace) (s' t' : State World),
      LiftGuard.sourceStep runtime source s = .next left s' ∧
      ObservedSteps runtime source tables code t right (eraseRuntimeEvents left) t' ∧
      StatesAgree core s' t' := by
  obtain ⟨left, right, s', t', beamRun, targetRun, observe, sourceStep, targetStep⟩ :=
    guard_transfer runtime source tables code s t beamStep testAt branchAt readInputs eval readEdge
  obtain ⟨targetFrame, targetStack, targetProcess⟩ := jump_state_fields runtime targetStep
  have sourceFields :
      s'.frame = (s.atPc (if passes then s.frame.point.pc + 1 else failure)).frame ∧
      s'.stack = s.stack ∧ s'.process = { s.process with reds := s'.process.reds } := by
    cases passes
    · exact jump_state_fields runtime sourceStep
    · subst s'
      exact ⟨rfl, rfl, by cases s; rfl⟩
  obtain ⟨sourceFrame, sourceStack, sourceProcess⟩ := sourceFields
  refine ⟨left, right, s', t', beamRun, ?_, ?_⟩
  · simpa only [List.append_nil, observe] using
      ObservedSteps.steps (source := source) targetRun (.refl _)
  · apply restore_frame_agreement agreement _ sourceStack targetStack sourceProcess targetProcess
    rw [sourceFrame, targetFrame]
    exact active

/-- A physical reduction check at the start of a linked row is fetched
directly from the extended whole program. -/
theorem linked_reduction_header {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {code : Nat → Array LiftSsaExt.Block} {f : ssa.SsaFunction}
    {row : Nat} {block : ssa.SsaBlock} {cost : U32}
    (projection : LiftSsaExt.program core external = some (.extended tables code))
    (installed : f ∈ core.functions.val) (placed : f.blocks.val[row]? = some block)
    (check : block.instrs.val[0]? = some (.RedsCheck cost)) :
    ∃ base, (code f.mod_atom.val)[CoreToFullSsa.blockPc f base row]? =
      some (.reference (.control (.checkReductions cost.val))) := by
  obtain ⟨base, _, body, _, translated, _, fetch, _⟩ :=
    LiftSsaExt.linked_block projection installed placed check
  have same : some (LiftSsaExt.Block.reference (.control (.checkReductions cost.val))) =
      some body := translated
  rw [← Option.some.inj same] at fetch
  exact ⟨base, by simpa only [Nat.add_zero] using fetch⟩

/-- After either an edge or a call transfers control to a reduction check,
executing the check adds only a scheduler event. The successor frame is
the same register file at the following PC. -/
theorem matched_reduction_header {runtime : Runtime World} {core : ssa.SsaProgram}
    {source : LiftGuard.SourceProgram} {tables : FullSsa.Program}
    {code : Nat → Array LiftSsaExt.Block} {t s' arrived : State World} {left right : Trace} {cost : Nat}
    (emitted : ObservedSteps runtime source tables code t right (eraseRuntimeEvents left) arrived)
    (check : (code arrived.currentModule)[arrived.frame.point.pc]? =
      some (.reference (.control (.checkReductions cost))))
    (saved : List.Forall₂ (SavedFramesAgree core) s'.stack arrived.stack)
    (process : { s'.process with reds := 0 } = { arrived.process with reds := 0 })
    (active : FrameSite core s'.frame arrived.advance.frame) :
    let charged := arrived.charge runtime cost
    ObservedSteps runtime source tables code t (right ++ charged.1) (eraseRuntimeEvents left)
      charged.2.advance ∧ StatesAgree core s' charged.2.advance := by
  dsimp only
  have next : LiftSsaExt.step runtime (.extended tables code) arrived =
      .next (arrived.charge runtime cost).1 (arrived.charge runtime cost).2.advance := by
    simp only [LiftSsaExt.step, check, LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm]
  have silent : eraseRuntimeEvents (arrived.charge runtime cost).1 = [] := by
    simp only [State.charge, Spec.charge]
    split <;> rfl
  have step : ObservedSteps runtime source tables code arrived (arrived.charge runtime cost).1 []
      (arrived.charge runtime cost).2.advance := by
    simpa only [List.append_nil, silent] using
      ObservedSteps.steps (source := source) (.next next (.refl _)) (.refl _)
  refine ⟨by simpa only [List.append_nil] using emitted.append step, active, saved, ?_⟩
  exact process

/-- Integer arithmetic is one continuing step under the common relation,
with its result in the source destination and its actual linked SSA slot. -/
theorem matched_integer_arithmetic (runtime : Runtime World) {core : ssa.SsaProgram}
    (source : LiftGuard.SourceProgram) (tables : FullSsa.Program) (code : Nat → Array LiftSsaExt.Block)
    (s t : State World) (kind : ssa.lift.ArithmeticOp)
    (src : List FullBeam.Src) (operands : List FullSsa.Operand) (sourceDst targetDst : Nat)
    (lhs rhs : Int)
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (LiftControl.arithmeticPrim kind) src [sourceDst])))
    (targetAt : (code t.currentModule)[t.frame.point.pc]? = some (.reference
      (.prim ⟨LiftControl.arithmeticPrim kind, operands, [targetDst], none⟩)))
    (sourceRead : src.mapM (FullBeam.Src.read s.frame.regs) = some [.int lhs, .int rhs])
    (targetRead : operands.mapM (FullSsa.Operand.read t.frame.regs) = some [.int lhs, .int rhs])
    (agreement : StatesAgree core s t)
    (active : FrameSite core
      (s.advance.withRegs (s.frame.regs.write sourceDst (LiftControl.arithmeticValue lhs rhs kind))).frame
      (t.advance.withRegs (t.frame.regs.write targetDst (LiftControl.arithmeticValue lhs rhs kind))).frame) :
    let value := LiftControl.arithmeticValue lhs rhs kind
    let s' := s.advance.withRegs (s.frame.regs.write sourceDst value)
    let t' := t.advance.withRegs (t.frame.regs.write targetDst value)
    LiftGuard.sourceStep runtime source s = .next [] s' ∧
      ObservedSteps runtime source tables code t [] [] t' ∧ StatesAgree core s' t' := by
  obtain ⟨beamRun, ssaRun⟩ := arithmetic_steps runtime source tables code s t kind src operands
    sourceDst targetDst (.int lhs) (.int rhs) sourceAt targetAt sourceRead targetRead
  exact ⟨beamRun, .steps (.next ssaRun (.refl _)) (.refl _), active, agreement.saved, agreement.process⟩

/-- Register renaming and frame resets can advance a source PC without
emitting a target instruction. Their effects are witnessed by the exact
new register names in the successor's production frame site. -/
theorem matched_frame_stutter {runtime : Runtime World} {core : ssa.SsaProgram}
    {source : LiftGuard.SourceProgram} {tables : FullSsa.Program} {code : Nat → Array LiftSsaExt.Block}
    {s t : State World} {updated : RegFile}
    (step : LiftGuard.sourceStep runtime source s = .next [] (s.advance.withRegs updated))
    (agreement : StatesAgree core s t)
    (active : FrameSite core (s.advance.withRegs updated).frame t.frame) :
    LiftGuard.sourceStep runtime source s = .next [] (s.advance.withRegs updated) ∧
      ObservedSteps runtime source tables code t [] [] t ∧
      StatesAgree core (s.advance.withRegs updated) t :=
  ⟨step, .refl _, active, agreement.saved, agreement.process⟩

private theorem continuing_observed_steps {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} {tables : FullSsa.Program} {code : Nat → Array LiftSsaExt.Block}
    {s t finish : State World} {events : Trace}
    (agreement : StatesAgree core s t)
    (run : Steps (LiftGuard.sourceStep runtime source) s events finish)
    (localSimulation : ∀ s t s' tr, StatesAgree core s t →
      LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps runtime source tables code t raw (eraseRuntimeEvents tr) t' ∧
        StatesAgree core s' t') :
    ∃ raw targetFinish, ObservedSteps runtime source tables code t raw (eraseRuntimeEvents events)
      targetFinish ∧ StatesAgree core finish targetFinish := by
  induction run generalizing t with
  | refl => exact ⟨[], t, .refl t, agreement⟩
  | next one _ ih =>
    obtain ⟨first, next, matched, nextAgreement⟩ := localSimulation _ _ _ _ agreement one
    obtain ⟨rest, targetFinish, suffix, endAgreement⟩ := ih nextAgreement
    exact ⟨first ++ rest, targetFinish, eraseRuntimeEvents_append _ _ ▸ matched.append suffix, endAgreement⟩

/-- A common trace induction for continuing source executions. The local
obligation is to show one source transition realizes an observed target
segment and restores the active and saved frame relation. -/
theorem continuing_trace {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} {external : Exports} {tables : FullSsa.Program}
    {code : Nat → Array LiftSsaExt.Block} {s t finish : State World} {events : Trace}
    {target : LiftSsaExt.Program} (projected : LiftSsaExt.program core external = some target)
    (extended : LiftSsaExt.program core external = some (.extended tables code))
    (agreement : StatesAgree core s t)
    (run : Steps (LiftGuard.sourceStep runtime source) s events finish)
    (localSimulation : ∀ s t s' tr, StatesAgree core s t →
      LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps runtime source tables code t raw (eraseRuntimeEvents tr) t' ∧
        StatesAgree core s' t') :
    ∃ raw targetFinish,
      Steps (LiftSsaExt.step runtime target) t raw targetFinish ∧
      ObservedSteps runtime source tables code t raw (eraseRuntimeEvents events) targetFinish ∧
      StatesAgree core finish targetFinish := by
  have linkedTarget := Option.some.inj (projected.symm.trans extended)
  subst target
  obtain ⟨raw, targetFinish, observed, agree⟩ := continuing_observed_steps agreement run localSimulation
  exact ⟨raw, targetFinish, observed.raw, observed, agree⟩

private def referenceBlocks (program : FullSsa.Program) (m : Nat) : Array LiftSsaExt.Block :=
  (program.blocks m).map .reference

private theorem reference_blocks_step (runtime : Runtime World) (program : FullSsa.Program) :
    LiftSsaExt.step runtime (.extended program (referenceBlocks program)) = FullSsa.step runtime program := by
  funext state
  simp only [LiftSsaExt.step, referenceBlocks, Array.getElem?_map, FullSsa.step]
  cases (program.blocks state.currentModule)[state.frame.point.pc]? <;> rfl

/-- On the reference support domain, the same trace induction transports
actual FullBEAM steps to the unchanged FullSSA semantics. -/
theorem continuing_reference_trace {runtime : Runtime World} {source : FullBeam.Program}
    {core : ssa.SsaProgram} {external : Exports} {target : LiftSsaExt.Program} {reference : FullSsa.Program}
    {s t finish : State World} {events : Trace}
    (projected : LiftSsaExt.program core external = some target)
    (lowered : CoreToFullSsa.program core external = some reference)
    (agreement : StatesAgree core s t)
    (run : Steps (FullBeam.step runtime source) s events finish)
    (localSimulation : ∀ s t s' tr, StatesAgree core s t →
      FullBeam.step runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps runtime (.reference source) reference (referenceBlocks reference)
        t raw (eraseRuntimeEvents tr) t' ∧ StatesAgree core s' t') :
    ∃ raw targetFinish,
      Steps (LiftSsaExt.step runtime target) t raw targetFinish ∧
      Steps (FullSsa.step runtime reference) t raw targetFinish ∧
      ObservedSteps runtime (.reference source) reference (referenceBlocks reference)
        t raw (eraseRuntimeEvents events) targetFinish ∧
      StatesAgree core finish targetFinish := by
  have linkedTarget := Option.some.inj (projected.symm.trans (LiftSsaExt.program_reference lowered))
  subst target
  obtain ⟨raw, targetFinish, observed, agree⟩ :=
    continuing_observed_steps (runtime := runtime) (source := .reference source) agreement run localSimulation
  have underlying : Steps (FullSsa.step runtime reference) t raw targetFinish :=
    reference_blocks_step runtime reference ▸ observed.raw
  exact ⟨raw, targetFinish, underlying, underlying, observed, agree⟩

end BeamcProofs.Sim.BeamToSsa.LiftMixed
