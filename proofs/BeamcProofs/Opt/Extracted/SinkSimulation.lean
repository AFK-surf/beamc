import BeamcProofs.Opt.Extracted.SinkLayout
import BeamcProofs.Opt.Extracted.SinkPositions
import BeamcProofs.Opt.Extracted.ForwardRewrite
import BeamcProofs.Opt.FullPassSound.Motion

namespace BeamcProofs.Opt.Extracted.SinkSimulation

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa FullPassSound ProgramSimulation
open SinkLayout

/-- A move is linked to the exact original row and exact installed
instruction, with its use-table decision and destination predecessor. -/
structure Placement {before after : ssa.SsaFunction} {moves : U32}
    (sweep : Sweep before after moves) where
  source : Usize
  original : ssa.SsaBlock
  snapshot : Blocks
  target : Nat
  offset : Nat
  installed : ssa.SsaBlock
  instr : ssa.SsaInstr
  destination : ssa.ValId
  origin : Origin { before with blocks := snapshot } sweep.indeg sweep.site source original.instrs target instr
  sourceAt : before.blocks.val[source.val]? = some original
  sourceTerm : (snapshot.val[source.val]?).map ssa.SsaBlock.term = some original.term
  installedAt : after.blocks.val[target]? = some installed
  instructionAt : installed.instrs.val[offset]? = some instr
  eligible : Movable instr destination
  useBlock : ∃ block, sweep.site.val[destination.val]? = some block ∧ origin.destination = UScalar.cast .Usize block
  predecessor : opt.sink.only_pred_is { before with blocks := snapshot } sweep.indeg.deref source origin.destination =
    ok true

/-- A queued instruction really occurs at its prefix index in the installed
row and comes from an original instruction selected by the production pass. -/
theorem placement {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves)
    {target offset : Nat} {prefixRow : Instructions} {instr : ssa.SsaInstr}
    (within : target < before.blocks.val.length)
    (queued : sweep.queued.val[target]? = some prefixRow)
    (atOffset : prefixRow.val[offset]? = some instr) :
    ∃ moved : Placement sweep, moved.target = target ∧ moved.offset = offset ∧ moved.instr = instr := by
  obtain ⟨source, original, snapshot, sourceAt, sourceTerm, ⟨origin⟩⟩ := sweep.inserted_origin queued atOffset
  obtain ⟨seen, dst, useBlock, read, movable, used, targetCast, pred⟩ := chosen origin.placed origin.decision
  have same : seen = instr := Option.some.inj ((by simpa using read :
    original.instrs.val[origin.index.val]? = some seen).symm.trans origin.instruction)
  subst seen
  obtain ⟨_, bucket, installed, _, atBucket, atTarget, installedShape⟩ := sweep.destination target within
  have bucketEq : bucket = prefixRow := Option.some.inj (atBucket.symm.trans queued)
  have prefixIndex := (List.getElem?_eq_some_iff.mp atOffset).1
  have codeAt : installed.instrs.val[offset]? = some instr := by
    rw [installedShape.2, bucketEq, List.getElem?_append_left prefixIndex, atOffset]
  exact ⟨⟨source, original, snapshot, target, offset, installed, instr, dst, origin,
    sourceAt, sourceTerm, atTarget, codeAt, movable, ⟨useBlock, by simpa using used, targetCast⟩, pred⟩, rfl, rfl, rfl⟩

/-- Context reads accepted by the partition also passed the real suffix
classifier. The destination is a proper successor with one incoming edge. -/
theorem Placement.position_condition {before after : ssa.SsaFunction} {moves : U32}
    {sweep : Sweep before after moves} (placement : Placement sweep)
    {dsts args : alloc.vec.Vec ssa.ValId}
    (position : placement.instr = .Prim dsts .BsGetPosition args none) :
    ∀ (j : Nat), placement.origin.index.val < j → j < placement.original.instrs.val.length →
      ∃ instr, placement.original.instrs.val[j]? = some instr ∧ opt.sink.keeps_position instr = ok true := by
  have original := placement.origin.instruction.trans (congrArg some position)
  intro j later bound
  have certified := chosen_position_suffix placement.origin.placed
    (by simpa using original) placement.origin.decision j later (by simpa using bound)
  simpa using certified

theorem Placement.incoming {before after : ssa.SsaFunction} {moves : U32}
    {sweep : Sweep before after moves} (placement : Placement sweep) :
    placement.origin.destination ≠ placement.source ∧ placement.origin.destination ≠ 0#usize ∧
    sweep.indeg.val[placement.target]? = some 1#u32 := by
  obtain ⟨different, nonEntry, single, _⟩ := Sink.only_pred_is_true placement.predecessor
  exact ⟨different, nonEntry, by simpa [placement.origin.targetIndex] using single⟩

/-- The counted predecessor edge is a terminator arm of the original
source row, whose terminator is retained during partitioning. -/
theorem Placement.source_successor {before after : ssa.SsaFunction} {moves : U32}
    {sweep : Sweep before after moves} (placement : Placement sweep) :
    ∃ succs, opt.ir.term_succs placement.original.term (alloc.vec.Vec.new ssa.BlockId) = ok succs ∧
      ∃ id ∈ succs.val, id.val = placement.target := by
  obtain ⟨_, _, _, block, succs, inSnapshot, successors, id, mem, target⟩ :=
    Sink.only_pred_is_true placement.predecessor
  have same : block.term = placement.original.term := by
    apply Option.some.inj
    exact (congrArg (Option.map ssa.SsaBlock.term) inSnapshot).symm.trans placement.sourceTerm
  exact ⟨succs, same ▸ successors, id, mem, target.trans placement.origin.targetIndex⟩

/-- The production suffix guard preserves the reference heap throughout
a linked execution of the instructions that follow a moved position read. -/
theorem Placement.preserves_suffix_heap {before after : ssa.SsaFunction} {moves : U32}
    {sweep : Sweep before after moves} (placement : Placement sweep)
    {dsts args : alloc.vec.Vec ssa.ValId}
    (position : placement.instr = .Prim dsts .BsGetPosition args none)
    {runtime : Runtime World} {program : Program} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {s t : State World}
    (path : SinkPositions.Suffix runtime program before base entry link placement.original.instrs.val
      (placement.origin.index.val + 1) s t) :
    t.process.heap = s.process.heap := by
  apply path.preserves_heap
  intro i instr later atIndex
  obtain ⟨expected, found, keeps⟩ := placement.position_condition position i
    (by omega) (List.getElem?_eq_some_iff.mp atIndex).1
  cases Option.some.inj (found.symm.trans atIndex)
  exact keeps

/-- The existing bridge projects every moved form to the expected
single-result primitive without a side exit. -/
theorem Movable.project {instr : ssa.SsaInstr} {dst : ssa.ValId} (movable : Movable instr dst)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link) :
    ∃ (op : Prim) (operands : List ssa.ValId),
      CoreToFullSsa.instr f base entry instr link =
        some (.prim ⟨op, operands.map (CoreToFullSsa.operand entry), [CoreToFullSsa.slot entry dst], none⟩) := by
  cases movable with
  | box dst src => exact ⟨.boxI64, [src], rfl⟩
  | @float dsts args dst one =>
    refine ⟨.floatBox, args.val, ?_⟩
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim, one]
    rfl
  | @position dsts args dst one =>
    refine ⟨.bsGetPosition, args.val, ?_⟩
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim, one]
    rfl

/-- The source box reads a correctly typed raw value. A position read
also requires that its argument still denotes a live context. -/
inductive ReadValue (process : Process World) : Prim → List FullVal → FullVal → Prop where
  | integer (value : Int64) : ReadValue process .boxI64 [.i64 value] (.int value.toInt)
  | float (bits : UInt64) : ReadValue process .floatBox [.f64 bits] (.floatBits bits)
  | position {address : Nat} {ctx : MatchCtx} (live : process.heap[address]? = some ctx) :
      ReadValue process .bsGetPosition [.matchCtx address] (.int ctx.position)

theorem ReadValue.eval {process : Process World} {op : Prim} {args : List FullVal} {value : FullVal}
    (read : ReadValue process op args value) (runtime : Runtime World) (caller : Nat) :
    op.eval runtime caller process args = .values [value] process [] := by
  cases read with
  | integer => rfl
  | float => rfl
  | @position address ctx live =>
    change (match process.heap[address]?.map (address, ·) with
      | some (_, found) => PrimOutcome.values [.int found.position] process []
      | none => .failed badarg process []) = _
    simp [live]

/-- Relate precisely the referenced positions used by this instruction.
Heap storage elsewhere and scheduler counters need not be equal. -/
def KeepsCursor (before after : Process World) (args : List FullVal) : Prop :=
  ∀ address ctx, FullVal.matchCtx address ∈ args → before.heap[address]? = some ctx →
    ∃ later, after.heap[address]? = some later ∧ later.position = ctx.position

theorem ReadValue.replay {before after : Process World} {op : Prim} {args : List FullVal} {value : FullVal}
    (read : ReadValue before op args value) (stable : KeepsCursor before after args) :
    ReadValue after op args value := by
  cases read with
  | integer value => exact .integer value
  | float bits => exact .float bits
  | @position address ctx live =>
    obtain ⟨later, alive, unchanged⟩ := stable address ctx (by simp) live
    rw [← unchanged]
    exact .position alive

/-- A linked move executes with no external trace and writes its result
at the original or relocated SSA slot. -/
theorem eval_step (runtime : Runtime World) (program : Program) (s : State World)
    {op : Prim} {operands : List Operand} {dst : Nat} {args : List FullVal} {value : FullVal}
    (readArgs : operands.mapM (Operand.read s.frame.regs) = some args)
    (readValue : ReadValue s.process op args value)
    (linked : CoreToFullSsa.codeAt program s = some (.prim ⟨op, operands, [dst], none⟩)) :
    step runtime program s = .next [] (s.advance.withRegs (s.frame.regs.write dst value)) := by
  change (match CoreToFullSsa.codeAt program s with
    | none => TracedStep.stuck
    | some block => exec runtime program s block) = _
  simp [linked, exec, execPrim, readArgs, readValue.eval, bindResults, State.withRegs, State.advance]

/-- Read the same cursor after the approved suffix and the actual
parallel edge, provided that the edge does not overwrite the operand. -/
theorem Placement.cursor_after_suffix_and_edge {before after : ssa.SsaFunction} {moves : U32}
    {sweep : Sweep before after moves} (placement : Placement sweep)
    {dsts args : alloc.vec.Vec ssa.ValId}
    (position : placement.instr = .Prim dsts .BsGetPosition args none)
    {runtime : Runtime World} {program : Program} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {s edgeState t : State World} {edge : Edge} {operand : Operand}
    {address : Nat} {ctx : MatchCtx} {trace : Trace}
    (suffix : SinkPositions.Suffix runtime program before base entry link placement.original.instrs.val
      (placement.origin.index.val + 1) s edgeState)
    (live : s.process.heap[address]? = some ctx)
    (reads : operand.read edgeState.frame.regs = some (.matchCtx address))
    (preserves : ∀ slot ∈ operandSlots operand, slot ∉ edge.arguments.map Prod.fst)
    (takes : execEdge runtime edgeState edge = .next trace t) :
    operand.read t.frame.regs = some (.matchCtx address) ∧
      Prim.eval runtime t.currentModule t.process .bsGetPosition [.matchCtx address] =
        .values [.int ctx.position] t.process [] := by
  have heap := placement.preserves_suffix_heap position suffix
  exact cursor_position_after_edge runtime edgeState edge operand reads (by rw [heap]; exact live)
    preserves takes

/-- Source and destination sites carry the same real placement but may
have different linked PCs and physical register files. -/
structure ProjectedSite {before after : ssa.SsaFunction} {moves : U32}
    (sweep : Sweep before after moves) (model : ssa.SsaFunction) (program : Program) (state : State World) where
  placement : Placement sweep
  base : Nat
  entry : List ssa.ValId
  link : CoreToFullSsa.Link
  op : Prim
  operands : List Operand
  projection : CoreToFullSsa.instr model base entry placement.instr link =
    some (.prim ⟨op, operands, [CoreToFullSsa.slot entry placement.destination], none⟩)
  linked : CoreToFullSsa.codeAt program state = CoreToFullSsa.instr model base entry placement.instr link

def ProjectedSite.advance {before after : ssa.SsaFunction} {moves : U32} {sweep : Sweep before after moves}
    {model : ssa.SsaFunction} {program : Program} {state : State World}
    (site : ProjectedSite sweep model program state) (value : FullVal) : State World :=
  state.advance.withRegs
    (state.frame.regs.write (CoreToFullSsa.slot site.entry site.placement.destination) value)

theorem ProjectedSite.step {before after : ssa.SsaFunction} {moves : U32} {sweep : Sweep before after moves}
    {model : ssa.SsaFunction} {program : Program} {state : State World}
    (site : ProjectedSite sweep model program state) (runtime : Runtime World)
    {args : List FullVal} {value : FullVal}
    (readArgs : site.operands.mapM (Operand.read state.frame.regs) = some args)
    (readValue : ReadValue state.process site.op args value) :
    FullSsa.step runtime program state = .next [] (site.advance value) :=
  eval_step runtime program state readArgs readValue (site.linked.trans site.projection)

inductive Site (runtime : Runtime World) (source target : Program) (layout : Relocation)
    {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves) :
    State World → State World → Prop where
  | aligned {s t} : ProgramSimulation.Site runtime source target layout s t → Site runtime source target layout sweep s t
  | removed {s t args value} (atSource : ProjectedSite sweep before source s)
      (point : s.frame.point.pc = CoreToFullSsa.blockPc before atSource.base atSource.placement.source.val +
        atSource.placement.origin.index.val)
      (readArgs : atSource.operands.mapM (Operand.read s.frame.regs) = some args)
      (readValue : ReadValue s.process atSource.op args value)
      (remaining : Site runtime source target layout sweep (atSource.advance value) t)
      (agrees : StateAgreement layout (atSource.advance value) t) : Site runtime source target layout sweep s t
  | inserted {s t args value} (atDestination : ProjectedSite sweep after target t)
      (point : t.frame.point.pc = CoreToFullSsa.blockPc after atDestination.base atDestination.placement.target +
        atDestination.placement.offset)
      (early : Process World)
      (original : ReadValue early atDestination.op args value)
      (readArgs : atDestination.operands.mapM (Operand.read t.frame.regs) = some args)
      (stable : KeepsCursor early t.process args)
      (agrees : StateAgreement layout s (atDestination.advance value)) :
      Site runtime source target layout sweep s t

theorem Site.match {runtime : Runtime World} {source target : Program} {layout : Relocation}
    {before after : ssa.SsaFunction} {moves : U32} {sweep : Sweep before after moves}
    {s t : State World} (site : Site runtime source target layout sweep s t)
    (agreement : StateAgreement layout s t) :
    MatchStep (step runtime source) (StateAgreement layout) s (step runtime target t) := by
  induction site with
  | aligned site => exact site.match_step agreement
  | removed atSource _ readArgs readValue _ agrees ih =>
    exact MatchStep.prepend_silent (Steps.next (atSource.step runtime readArgs readValue) (.refl _)) (ih agrees)
  | inserted atDestination _ _ original readArgs stable agrees =>
    rw [atDestination.step runtime readArgs (original.replay stable)]
    exact ⟨[], _, .refl _, rfl, agrees⟩

theorem sweep_semantic_refinement {before after : ssa.SsaFunction} {moves : U32}
    (sweep : Sweep before after moves) (runtime : Runtime World) (source target : Program)
    (layout : Relocation) (s₀ t₀ : State World) (start : StateAgreement layout s₀ t₀)
    (cover : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      StateAgreement layout s t → Site runtime source target layout sweep s t) :
    ForwardRewrite.Refines runtime source target s₀ t₀ := by
  have matched (s t) (paired : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (related : StateAgreement layout s t) := (cover s t paired related).match related
  exact ⟨observable_trace_refines_paired runtime source target (StateAgreement layout) s₀ t₀ start matched,
    fun _ _ _ done => NativeTco.matched_final_run matched ⟨[], [], .refl _, .refl _, rfl⟩ start done⟩

/-- Finite observations and terminal results refine across all actual
sweeps of the production fixpoint. The caller supplies linked, reachable
site correspondences at each sweep boundary. -/
theorem semantic_refinement {before after : ssa.SsaFunction} {moves : U32}
    (run : opt.sink.sink_boxes before = ok (moves, after)) (runtime : Runtime World)
    (program : ssa.SsaFunction → Program) (root : ssa.SsaFunction → State World)
    (cover : ∀ {input output : ssa.SsaFunction} {count : U32} (sweep : Sweep input output count),
      ∃ layout, StateAgreement layout (root input) (root output) ∧
        ∀ s t, PairedReachable (step runtime (program input)) (step runtime (program output))
          (root input) (root output) s t → StateAgreement layout s t →
          Site runtime (program input) (program output) layout sweep s t) :
    ForwardRewrite.Refines runtime (program before) (program after) (root before) (root after) := by
  have history := sweeps run
  clear run
  induction history with
  | initial =>
    exact ⟨fun _ observed => observed, fun fuel trace _ done => ⟨fuel, trace, done, rfl⟩⟩
  | next _ sweep _ ih =>
    obtain ⟨layout, start, linked⟩ := cover sweep
    exact ih.trans (sweep_semantic_refinement sweep runtime _ _ layout _ _ start linked)

end BeamcProofs.Opt.Extracted.SinkSimulation
