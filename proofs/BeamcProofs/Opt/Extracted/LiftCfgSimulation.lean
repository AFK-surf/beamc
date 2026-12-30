import BeamcProofs.Opt.Extracted.LiftLayout
import BeamcProofs.Opt.Extracted.ProgramSimulation

namespace BeamcProofs.Opt.Extracted.LiftCfgSimulation

open Aeneas Aeneas.Std BeamcCore.Opt Result Spec FullMachine FullSsa
open BeamcProofs.Ssa (marked marked_in_range slot_of_lt)
open LiftCompaction LiftEdges LiftLayout LiftNumbering LiftReachability

/-- The traversal's reachable blocks account for every output row. -/
theorem compacted_output_origin {source output : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output))
    {j : Nat} {final : ssa.SsaBlock} (read : output.val[j]? = some final) :
    ∃ i original, source.val[i]? = some original ∧ Reachable source i ∧
      final.id.val = j ∧ final.params = original.params := by
  obtain ⟨visited, ids, count, length, outputSize, _, correct, numbered, retained⟩ :=
    compacted_retained_block fits run
  have total : count.val = reachableRank visited.val visited.val.length := by
    simpa using (compact_ids_rank numbered).2.1
  have inside := (List.getElem?_eq_some_iff.mp read).1
  rw [outputSize, total] at inside
  obtain ⟨i, _, inMap, present, rank⟩ :=
    rank_origin visited.val visited.val.length (Nat.le_refl _) j inside
  have inSource : i < source.val.length := length ▸ inMap
  let original := source.val[i]
  have sourceAt : source.val[i]? = some original := List.getElem?_eq_getElem inSource
  have seen : marked visited.val i := by
    simpa [marked, slot_of_lt inMap, List.getElem?_eq_getElem inMap] using present
  have reach := (correct i).mp seen
  obtain ⟨id, moved, result, header, _, idRank, _, atOutput, finalId, params, _⟩ :=
    retained i original sourceAt reach
  have position : id.val = j := idRank.trans rank
  rw [position] at atOutput
  have same : result = final := Option.some.inj (atOutput.symm.trans read)
  subst result
  exact ⟨i, original, sourceAt, reach, (congrArg UScalar.val finalId).trans position, params⟩

/-- Following a retained jump at the two actual terminator PCs takes the
same step, with the same reductions and identical parameter values. The
new PC includes any inserted header check. -/
theorem compacted_jump_step
    {source target : ssa.SsaFunction}
    (fits : source.blocks.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source.blocks = ok (.Ok target.blocks))
    (base : Nat) (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat)
    {i : Nat} {dest : U32} {args : alloc.vec.Vec ssa.ValId} {original destination : ssa.SsaBlock}
    (originalAt : source.blocks.val[i]? = some original)
    (destinationAt : source.blocks.val[dest.val]? = some destination)
    (reachable : Reachable source.blocks i) (targetReachable : Reachable source.blocks dest.val)
    (terminator : original.term = .Jump dest args)
    (arity : destination.params.val.length = args.val.length) :
    ∃ (sourceId targetId : U32) (newSource newDestination : ssa.SsaBlock),
      target.blocks.val[sourceId.val]? = some newSource ∧
      target.blocks.val[targetId.val]? = some newDestination ∧
      newSource.term = .Jump targetId args ∧
      ∀ (runtime : Runtime World) (before after : Program) (state : State World),
        let newPc := CoreToFullSsa.blockPc target base sourceId.val + newSource.instrs.val.length
        state.frame.point.pc = CoreToFullSsa.blockPc source base i + original.instrs.val.length →
        (before.blocks state.currentModule)[state.frame.point.pc]? =
          (CoreToFullSsa.term source base entry localEntry original.term).map Block.control →
        (after.blocks state.currentModule)[newPc]? =
          (CoreToFullSsa.term target base entry localEntry newSource.term).map Block.control →
        step runtime after (state.atPc newPc) =
          match step runtime before state with
          | .next trace next => .next trace (next.atPc (CoreToFullSsa.blockPc target base targetId.val))
          | other => other := by
  obtain ⟨visited, ids, count, _, _, _, correct, _, retained⟩ := compacted_retained_block fits run
  obtain ⟨sourceId, moved, newSource, _, _, sourceRank, remapped, newSourceAt, _, _, finalTerm, _⟩ :=
    retained i original originalAt reachable
  obtain ⟨targetId, _, newDestination, _, idAt, destRank, _, newDestinationAt, _, sameParams, _, _⟩ :=
    retained dest.val destination destinationAt targetReachable
  have rewritten := remapped.2.2.2
  rw [terminator] at rewritten
  obtain ⟨renamed, readId, mapped⟩ := remap_jump rewritten
  have newId : ids.val[dest.val]? = some renamed := by simpa using readId
  have renameEq : renamed = targetId := Option.some.inj (newId.symm.trans idAt)
  subst renamed
  have targetTerm := finalTerm.trans mapped
  refine ⟨sourceId, targetId, newSource, newDestination, newSourceAt, newDestinationAt,
    targetTerm, ?_⟩
  dsimp only
  intro runtime before after state stateAt codeBefore codeAfter
  have seen := (correct i).mpr reachable
  have inMap := marked_in_range seen
  have present : visited.val[i] ≠ ssa.verify.NONE := by
    simpa only [marked, slot_of_lt inMap] using seen
  have direction := compacted_edge_direction base originalAt newSourceAt
    (List.getElem?_eq_some_iff.mp destinationAt).1
    (List.getElem?_eq_some_iff.mp newDestinationAt).1 inMap present sourceRank destRank
  rw [terminator] at codeBefore
  rw [targetTerm] at codeAfter
  rw [mapped] at rewritten
  exact (remapped_jump_steps runtime source target before after state _ base entry localEntry
    rewritten destinationAt newDestinationAt sameParams arity
    (by simpa only [stateAt] using direction)
    codeBefore codeAfter).2

/-- If the production header check was missing, execution charges exactly
one reduction and reaches the first rewritten instruction. -/
theorem inserted_header_step (runtime : Runtime World) (code : Program) (state : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    {original final : List ssa.SsaInstr}
    (markedHeader : final = headerInstructions true original)
    (noCheck : ∀ cost rest, original ≠ .RedsCheck cost :: rest)
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      final.head?.bind (fun i => CoreToFullSsa.instr f base entry i link)) :
    final = .RedsCheck 1#u32 :: original ∧
      let (events, charged) := state.charge runtime 1
      step runtime code state = .next events charged.advance := by
  have inserted : final = .RedsCheck 1#u32 :: original := by
    rw [markedHeader]
    cases original with
    | nil => rfl
    | cons first rest =>
      cases first
      case RedsCheck cost => exact (noCheck cost rest rfl).elim
      all_goals rfl
  refine ⟨inserted, ?_⟩
  rw [inserted] at placed
  have codeAt : (code.blocks state.currentModule)[state.frame.point.pc]? =
      some (.control (.checkReductions 1)) := placed
  simp [step, codeAt, exec, execTerm]

/-- Each retained terminator site has its actual renumbered term and
  marked instructions. For every reachable destination, the same production
  map supplies both the parallel bindings and the direction of the edge.
  This covers each arm independently of how a jump, branch, or switch
  selects it. -/
theorem compacted_control_sites {source target : ssa.SsaFunction}
    (fits : source.blocks.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source.blocks = ok (.Ok target.blocks))
    (base : Nat) (entry : List ssa.ValId) :
    ∃ (ids : alloc.vec.Vec U32), ∀ (i : Nat) (original : ssa.SsaBlock),
      source.blocks.val[i]? = some original → Reachable source.blocks i →
      ∃ (dense : U32) (moved final : ssa.SsaBlock) (header : Bool),
        ids.val[i]? = some dense ∧ target.blocks.val[dense.val]? = some final ∧
        ssa.verify.remap_term original.term (alloc.vec.Vec.deref ids) = ok final.term ∧
        RemappedBlock ids dense original moved ∧ final.instrs.val = headerInstructions header moved.instrs.val ∧
        ∀ (dest : U32) (block : ssa.SsaBlock) (args : List ssa.ValId),
          source.blocks.val[dest.val]? = some block → Reachable source.blocks dest.val →
          block.params.val.length = args.length →
          ∃ (newDest : U32) (left right : Edge),
            ids.val[dest.val]? = some newDest ∧
            CoreToFullSsa.edge source base entry dest args = some left ∧
            CoreToFullSsa.edge target base entry newDest args = some right ∧
            right.arguments = left.arguments ∧
            (right.target ≤ CoreToFullSsa.blockPc target base dense.val + final.instrs.val.length ↔
              left.target ≤ CoreToFullSsa.blockPc source base i + original.instrs.val.length) := by
  obtain ⟨visited, ids, _, _, _, _, correct, _, retained⟩ := compacted_retained_block fits run
  refine ⟨ids, ?_⟩
  intro i original originalAt reaches
  obtain ⟨dense, moved, final, header, fromAt, fromRank, remapped, finalAt, _, _, term, instructions⟩ :=
    retained i original originalAt reaches
  refine ⟨dense, moved, final, header, fromAt, finalAt, term.symm ▸ remapped.2.2.2,
    remapped, instructions, ?_⟩
  intro dest block args blockAt reachesDest arity
  obtain ⟨newDest, _, newBlock, _, destAt, destRank, _, newAt, _, params, _, _⟩ :=
    retained dest.val block blockAt reachesDest
  obtain ⟨left, right, leftEdge, rightEdge, bindings, sourcePc, targetPc⟩ :=
    remapped_edge_projection source target base entry args blockAt newAt params arity
  have seen := (correct i).mpr reaches
  have inside := marked_in_range seen
  have present : visited.val[i] ≠ ssa.verify.NONE := by
    simpa only [marked, slot_of_lt inside] using seen
  refine ⟨newDest, left, right, destAt, leftEdge, rightEdge, bindings, ?_⟩
  rw [sourcePc, targetPc]
  exact compacted_edge_direction base originalAt finalAt
    (List.getElem?_eq_some_iff.mp blockAt).1 (List.getElem?_eq_some_iff.mp newAt).1
    inside present fromRank destRank

/-- Exact switches compare small integers and atoms. Tuple-arity switches
  compare a tuple's arity with a small integer key. -/
def switchMatches (kind : ssa.SwitchKind) (value : FullVal) (key : ssa.SwitchKey) : Bool :=
  match kind, value, key with
  | .Exact, .int value, .Small key => decide (value = key.val)
  | .Exact, .atom value, .Atom key => decide (value = key.val)
  | .TupleArity, .tuple fields, .Small key => decide ((fields.length : Int) = key.val)
  | _, _, _ => false

/-- The original case order determines the selected edge, including when
  more than one row has the same key. -/
def switchChoice (kind : ssa.SwitchKind) (value : FullVal)
    (cases : alloc.vec.Vec ssa.SwitchCase) (fallback : U32)
    (args : alloc.vec.Vec ssa.ValId) : Option (U32 × List ssa.ValId) :=
  match (cases.val.map ssa.SwitchCase.key).findIdx? (switchMatches kind value) with
  | some i => cases.val[i]?.map fun row => (row.target, row.args.val)
  | none => some (fallback, args.val)

/-- The selected row, or the default, retains its arguments and is
  redirected by the exact map used by the production switch rewrite. -/
theorem remapped_switch_choice {ids : Slice U32} {input : ssa.ValId} {kind : ssa.SwitchKind}
    {cases : alloc.vec.Vec ssa.SwitchCase} {fallback : U32} {args : alloc.vec.Vec ssa.ValId}
    {output : ssa.SsaTerm}
    (run : ssa.verify.remap_term (.Switch input kind cases fallback args) ids = ok output)
    (value : FullVal) {old : U32} {values : List ssa.ValId}
    (selected : switchChoice kind value cases fallback args = some (old, values)) :
    ∃ updated newFallback new,
      output = .Switch input kind updated newFallback args ∧
      switchChoice kind value updated newFallback args = some (new, values) ∧
      ids.val[old.val]? = some new := by
  obtain ⟨updated, newFallback, rfl, fallbackAt, sameSize, rows⟩ := remap_switch run
  have sameKeys : updated.val.map ssa.SwitchCase.key = cases.val.map ssa.SwitchCase.key := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map]
    cases read : cases.val[i]? with
    | none =>
      have noRow := List.getElem?_eq_none_iff.mp read
      rw [List.getElem?_eq_none (by simpa only [sameSize] using noRow)]
    | some row =>
      obtain ⟨row', read', shape, _⟩ := rows i row read
      rw [read']
      have keys := congrArg ssa.SwitchCase.key shape
      exact congrArg some keys
  refine ⟨updated, newFallback, ?_⟩
  unfold switchChoice at selected ⊢
  rw [sameKeys]
  split at selected
  · rename_i i _
    cases read : cases.val[i]? with
    | none => simp [read] at selected
    | some row =>
      obtain ⟨row', read', shape, rename⟩ := rows i row read
      have chosen : (row.target, row.args.val) = (old, values) := by
        simpa only [read, Option.map_some, Option.some.injEq] using selected
      cases chosen
      refine ⟨row'.target, rfl, ?_, rename⟩
      rw [read']
      have sameArgs := congrArg ssa.SwitchCase.args shape
      exact congrArg (fun a : alloc.vec.Vec ssa.ValId => some (row'.target, a.val)) sameArgs
  · cases Option.some.inj selected
    exact ⟨newFallback, rfl, rfl, fallbackAt⟩

/-- FullSsa represents the selected switch arm as a conditional with a
  known true test. Its branch executes the ordinary parallel edge binding. -/
def selectedEdge (edge : Edge) : FullSsa.Block :=
  .control (.condBr (.constant (.bool true)) edge edge)

/-- The remapped switch selects the same case and performs the same
  FullSsa transfer at the two selected-arm sites, including any backedge charge. -/
theorem remapped_switch_steps {ids : Slice U32} {input : ssa.ValId} {kind : ssa.SwitchKind}
    {cases afterCases : alloc.vec.Vec ssa.SwitchCase} {fallback afterFallback : U32}
    {args : alloc.vec.Vec ssa.ValId} (value : FullVal)
    (rewrite : ssa.verify.remap_term (.Switch input kind cases fallback args) ids =
      ok (.Switch input kind afterCases afterFallback args))
    {old new : U32} {values : List ssa.ValId}
    (oldChoice : switchChoice kind value cases fallback args = some (old, values))
    (newChoice : ids.val[old.val]? = some new)
    (runtime : Runtime World) (before after : Program) (state : State World) (newPc : Nat)
    (source target : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    {oldBlock newBlock : ssa.SsaBlock}
    (oldAt : source.blocks.val[old.val]? = some oldBlock)
    (newAt : target.blocks.val[new.val]? = some newBlock)
    (params : newBlock.params = oldBlock.params) (arity : oldBlock.params.val.length = values.length)
    (direction : CoreToFullSsa.blockPc target base new.val ≤ newPc ↔
      CoreToFullSsa.blockPc source base old.val ≤ state.frame.point.pc) :
    switchChoice kind value afterCases afterFallback args = some (new, values) ∧
    ∃ left right, CoreToFullSsa.edge source base entry old values = some left ∧
      CoreToFullSsa.edge target base entry new values = some right ∧
      ((before.blocks state.currentModule)[state.frame.point.pc]? = some (selectedEdge left) →
       (after.blocks state.currentModule)[newPc]? = some (selectedEdge right) →
      step runtime after (state.atPc newPc) =
        match step runtime before state with
        | .next trace next => .next trace (next.atPc right.target)
        | other => other) := by
  obtain ⟨changed, default, dest, inject, selected, idAt⟩ :=
    remapped_switch_choice rewrite value oldChoice
  cases inject
  cases Option.some.inj (idAt.symm.trans newChoice)
  obtain ⟨left, right, leftAt, rightAt, bindings, sourcePc, targetPc⟩ :=
    remapped_edge_projection source target base entry values oldAt newAt params arity
  refine ⟨selected, left, right, leftAt, rightAt, ?_⟩
  intro placedBefore placedAfter
  have placed : (after.blocks (state.atPc newPc).currentModule)[(state.atPc newPc).frame.point.pc]? =
      some (selectedEdge right) := placedAfter
  simp only [step, placedBefore, placed, selectedEdge, exec, execTerm, Operand.read, ↓reduceIte]
  exact exec_remapped_edge runtime state newPc left right bindings
    (by simpa only [sourcePc, targetPc] using direction)

open ProgramSimulation (Steps)

private def atBudget (state : State World) (budget : Nat) : State World :=
  { state with process := { state.process with reds := budget } }

/-- The retained computation agrees on its active frame, stack, and process.
  Compaction can change the active PC and the remaining reductions. -/
def Aligned (source target : State World) : Prop :=
  atBudget (source.atPc target.frame.point.pc) target.process.reds = target

private theorem charge_zero (slice budget : Nat) : Spec.charge slice budget 0 = ([], budget) := by
  simp [Spec.charge]

/-- An actual continuing FullSsa transition whose only emitted events
  come from charging the stated reductions. -/
structure ControlStep (runtime : Runtime World) (code : Program) (start : State World)
    (cost : Nat) (finish : State World) : Prop where
  step_eq : FullSsa.step runtime code start =
    .next (Spec.charge runtime.sliceReds start.process.reds cost).1 finish
  remaining : finish.process.reds = (Spec.charge runtime.sliceReds start.process.reds cost).2

/-- Jump, branch and a selected switch arm use this transition. Parameter
  reads are simultaneous and a backward edge charges one reduction. -/
theorem control_edge_step (runtime : Runtime World) (code : Program) (state : State World)
    {condition : Operand} {yes no : Edge} {choose : Bool} {bindings : List (Nat × FullVal)}
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      some (.control (.condBr condition yes no)))
    (read : condition.read state.frame.regs = some (.bool choose))
    (operands : (if choose then yes else no).arguments.mapM (fun (dst, operand) =>
      (operand.read state.frame.regs).map (dst, ·)) = some bindings) :
    let edge := if choose then yes else no
    let cost := if edge.target ≤ state.frame.point.pc then 1 else 0
    let regs := bindings.foldl (fun regs (dst, val) => regs.write dst val) state.frame.regs
    ControlStep runtime code state cost
      (atBudget ((state.withRegs regs).atPc edge.target)
        (Spec.charge runtime.sliceReds state.process.reds cost).2) := by
  dsimp only
  generalize pick : (if choose then yes else no) = edge at operands ⊢
  have fires : step runtime code state = execEdge runtime state edge := by
    simp only [step, placed, exec, execTerm, read, pick]
  constructor
  · rw [fires]
    unfold execEdge
    rw [operands]
    by_cases back : edge.target ≤ state.frame.point.pc
    · simp [jump, back, State.withRegs, State.atPc, State.charge, atBudget]
    · simp [jump, back, State.withRegs, State.atPc, atBudget, charge_zero]
  · rfl

/-- A return into a caller writes the values to the continuation, without
  charging reductions. The caller's saved PC supplies the continuation site. -/
theorem control_return_step (runtime : Runtime World) (code : Program) (state : State World)
    {operands : List Operand} {values : List FullVal} {caller : Continuation}
    {stack : List Continuation} {regs : RegFile}
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      some (.control (.retMany operands)))
    (read : operands.mapM (Operand.read state.frame.regs) = some values)
    (callers : state.stack = caller :: stack)
    (written : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) values = some regs) :
    ControlStep runtime code state 0 ⟨{ caller.frame with regs }, stack, state.process⟩ := by
  constructor <;> simp [step, placed, exec, execTerm, read, returnValues, callers, written, charge_zero]

/-- A tail call to a local entry preserves the stack and charges one
  reduction while installing the new register file and entry PC. -/
theorem control_tail_step (runtime : Runtime World) (code : Program) (state : State World)
    {entry : Nat} {operands : List Operand} {values : List FullVal}
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      some (.control (.callDirect entry operands .tail)))
    (read : operands.mapM (Operand.read state.frame.regs) = some values) :
    ControlStep runtime code state 1
      (atBudget ⟨⟨⟨state.currentModule, entry⟩, fun n => values[n]?, [], none⟩,
        state.stack, state.process⟩ (Spec.charge runtime.sliceReds state.process.reds 1).2) := by
  constructor
  · simp only [step, placed, exec, execTerm, read]
    simp [callLocal, enterCall, State.charge, TracedStep.prepend, State.currentModule, atBudget]
  · rfl

/-- The unmatched step at a new loop header is a genuine FullSsa step
  with a cost of one. The original path can stay at its entry. -/
theorem control_inserted_header (runtime : Runtime World) (code : Program) (state : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    {original final : List ssa.SsaInstr}
    (marked : final = headerInstructions true original)
    (noCheck : ∀ cost rest, original ≠ .RedsCheck cost :: rest)
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      final.head?.bind (fun i => CoreToFullSsa.instr f base entry i link)) :
    ControlStep runtime code state 1 (state.charge runtime 1).2.advance := by
  exact ⟨(inserted_header_step runtime code state f base entry link marked noCheck placed).2, rfl⟩

/-- A pre-existing check also participates in the paired path, with its
  original cost and the events emitted at the current budget. -/
theorem control_reds_step (runtime : Runtime World) (code : Program) (state : State World) (cost : Nat)
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      some (.control (.checkReductions cost))) :
    ControlStep runtime code state cost (state.charge runtime cost).2.advance := by
  exact ⟨by simp only [step, placed, exec, execTerm, State.charge], rfl⟩

private theorem aligned_transfer {s t : State World} (aligned : Aligned s t)
    (regs : RegFile) (sourcePc targetPc sourceBudget targetBudget : Nat) :
    Aligned (atBudget ((s.withRegs regs).atPc sourcePc) sourceBudget)
      (atBudget ((t.withRegs regs).atPc targetPc) targetBudget) := by
  have same := congrArg (fun state : State World =>
    atBudget ((state.withRegs regs).atPc targetPc) targetBudget) aligned
  exact same

/-- Related active frames select the same arm and install the same
  parameter values, even after earlier inserted checks have changed
  the target's budget. The two target addresses keep their direction. -/
theorem paired_edge_steps (runtime : Runtime World) (before after : Program)
    {s t : State World} (aligned : Aligned s t)
    {condition : Operand} {yes no yes' no' : Edge} {choose : Bool}
    {bindings : List (Nat × FullVal)}
    (placed : (before.blocks s.currentModule)[s.frame.point.pc]? =
      some (.control (.condBr condition yes no)))
    (placed' : (after.blocks t.currentModule)[t.frame.point.pc]? =
      some (.control (.condBr condition yes' no')))
    (read : condition.read s.frame.regs = some (.bool choose))
    (sameArgs : (if choose then yes' else no').arguments = (if choose then yes else no).arguments)
    (direction : (if choose then yes' else no').target ≤ t.frame.point.pc ↔
      (if choose then yes else no).target ≤ s.frame.point.pc)
    (operands : (if choose then yes else no).arguments.mapM (fun (dst, operand) =>
      (operand.read s.frame.regs).map (dst, ·)) = some bindings) :
    ∃ s' t', let cost := if (if choose then yes else no).target ≤ s.frame.point.pc then 1 else 0
      ControlStep runtime before s cost s' ∧ ControlStep runtime after t cost t' ∧ Aligned s' t' := by
  have registers : s.frame.regs = t.frame.regs := congrArg (fun state => state.frame.regs) aligned
  have read' : condition.read t.frame.regs = some (.bool choose) := by rwa [← registers]
  have operands' : (if choose then yes' else no').arguments.mapM (fun (dst, operand) =>
      (operand.read t.frame.regs).map (dst, ·)) = some bindings := by
    rwa [sameArgs, ← registers]
  have stepBefore := control_edge_step runtime before s placed read operands
  have stepAfter := control_edge_step runtime after t placed' read' operands'
  dsimp only at stepBefore stepAfter
  have cost : (if (if choose then yes' else no').target ≤ t.frame.point.pc then 1 else 0) =
      (if (if choose then yes else no).target ≤ s.frame.point.pc then 1 else 0) :=
    if_congr direction rfl rfl
  rw [cost] at stepAfter
  refine ⟨_, _, stepBefore, stepAfter, ?_⟩
  rw [← registers]
  exact aligned_transfer aligned _ _ _ _ _

/-- Single-arm transfers use the same paired semantics for a jump or a
  projected switch arm. -/
theorem paired_selected_edge_steps (runtime : Runtime World) (before after : Program)
    {s t : State World} (aligned : Aligned s t) {left right : Edge}
    (placed : (before.blocks s.currentModule)[s.frame.point.pc]? = some (selectedEdge left))
    (placed' : (after.blocks t.currentModule)[t.frame.point.pc]? = some (selectedEdge right))
    (sameArgs : right.arguments = left.arguments)
    (direction : right.target ≤ t.frame.point.pc ↔ left.target ≤ s.frame.point.pc)
    {bindings : List (Nat × FullVal)}
    (operands : left.arguments.mapM (fun (dst, operand) =>
      (operand.read s.frame.regs).map (dst, ·)) = some bindings) :
    ∃ s' t', let cost := if left.target ≤ s.frame.point.pc then 1 else 0
      ControlStep runtime before s cost s' ∧ ControlStep runtime after t cost t' ∧ Aligned s' t' :=
  paired_edge_steps runtime before after aligned (choose := true) placed placed' rfl
    sameArgs direction operands

/-- Production jump renumbering preserves its reference edge and fits the
  multi-step path relation with the current budget on each side. -/
theorem remapped_jump_control_steps (runtime : Runtime World) (before after : Program)
    {s t : State World} (aligned : Aligned s t) (source target : ssa.SsaFunction)
    (base : Nat) (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat)
    {ids : Slice U32} {old new : U32} {args : alloc.vec.Vec ssa.ValId}
    (rename : ssa.verify.remap_term (.Jump old args) ids = ok (.Jump new args))
    {left right : Edge}
    (leftEdge : CoreToFullSsa.edge source base entry old args.val = some left)
    (rightEdge : CoreToFullSsa.edge target base entry new args.val = some right)
    (oldCode : (before.blocks s.currentModule)[s.frame.point.pc]? =
      (CoreToFullSsa.term source base entry localEntry (.Jump old args)).map Block.control)
    (newCode : (after.blocks t.currentModule)[t.frame.point.pc]? =
      (CoreToFullSsa.term target base entry localEntry (.Jump new args)).map Block.control)
    (sameArgs : right.arguments = left.arguments)
    (direction : right.target ≤ t.frame.point.pc ↔ left.target ≤ s.frame.point.pc)
    {bindings : List (Nat × FullVal)}
    (operands : left.arguments.mapM (fun (dst, operand) =>
      (operand.read s.frame.regs).map (dst, ·)) = some bindings) :
    ids.val[old.val]? = some new ∧
    ∃ s' t', let cost := if left.target ≤ s.frame.point.pc then 1 else 0
      ControlStep runtime before s cost s' ∧ ControlStep runtime after t cost t' ∧ Aligned s' t' := by
  obtain ⟨dest, mapped, same⟩ := remap_jump rename
  cases same
  exact ⟨mapped, paired_selected_edge_steps runtime before after aligned
    (by simpa [CoreToFullSsa.term, leftEdge, selectedEdge] using oldCode)
    (by simpa [CoreToFullSsa.term, rightEdge, selectedEdge] using newCode)
    sameArgs direction operands⟩

/-- A branch whose production rewrite moves both destinations can extend
  a paired path when its translated operands and selected arm are defined. -/
theorem remapped_branch_control_steps (runtime : Runtime World) (before after : Program)
    {s t : State World} (aligned : Aligned s t) (source target : ssa.SsaFunction)
    (base : Nat) (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat)
    {ids : Slice U32} {cond : ssa.ValId} {oldYes oldNo : U32}
    {yesArgs noArgs : alloc.vec.Vec ssa.ValId} {out : ssa.SsaTerm}
    (rename : ssa.verify.remap_term (.Branch cond oldYes yesArgs oldNo noArgs) ids = ok out)
    {leftYes leftNo rightYes rightNo : Edge} {choose : Bool}
    (yesBefore : CoreToFullSsa.edge source base entry oldYes yesArgs.val = some leftYes)
    (noBefore : CoreToFullSsa.edge source base entry oldNo noArgs.val = some leftNo)
    (compiled : ∀ y n, ids.val[oldYes.val]? = some y → ids.val[oldNo.val]? = some n →
      CoreToFullSsa.edge target base entry y yesArgs.val = some rightYes ∧
      CoreToFullSsa.edge target base entry n noArgs.val = some rightNo)
    (oldCode : (before.blocks s.currentModule)[s.frame.point.pc]? =
      (CoreToFullSsa.term source base entry localEntry (.Branch cond oldYes yesArgs oldNo noArgs)).map
        Block.control)
    (newCode : (after.blocks t.currentModule)[t.frame.point.pc]? =
      (CoreToFullSsa.term target base entry localEntry out).map Block.control)
    (selected : (CoreToFullSsa.operand entry cond).read s.frame.regs = some (.bool choose))
    (sameArgs : (if choose then rightYes else rightNo).arguments =
      (if choose then leftYes else leftNo).arguments)
    (direction : (if choose then rightYes else rightNo).target ≤ t.frame.point.pc ↔
      (if choose then leftYes else leftNo).target ≤ s.frame.point.pc)
    {bindings : List (Nat × FullVal)}
    (operands : (if choose then leftYes else leftNo).arguments.mapM (fun (dst, operand) =>
      (operand.read s.frame.regs).map (dst, ·)) = some bindings) :
    ∃ s' t', let cost := if (if choose then leftYes else leftNo).target ≤ s.frame.point.pc then 1 else 0
      ControlStep runtime before s cost s' ∧ ControlStep runtime after t cost t' ∧ Aligned s' t' := by
  obtain ⟨y, n, yesAt, noAt, rfl⟩ := remap_branch rename
  obtain ⟨yesAfter, noAfter⟩ := compiled y n yesAt noAt
  exact paired_edge_steps runtime before after aligned
    (by simpa [CoreToFullSsa.term, yesBefore, noBefore] using oldCode)
    (by simpa [CoreToFullSsa.term, yesAfter, noAfter] using newCode)
    selected sameArgs direction operands

/-- Selection under the current register value is preserved by the
  production switch rewrite. When those arms are projected to FullSsa,
  their steps fit the same path relation even with different budgets. -/
theorem remapped_switch_control_steps (runtime : Runtime World) (before after : Program)
    {s t : State World} (aligned : Aligned s t)
    {ids : Slice U32} {input : ssa.ValId} {kind : ssa.SwitchKind}
    {cases afterCases : alloc.vec.Vec ssa.SwitchCase} {fallback afterFallback : U32}
    {args : alloc.vec.Vec ssa.ValId}
    (rename : ssa.verify.remap_term (.Switch input kind cases fallback args) ids =
      ok (.Switch input kind afterCases afterFallback args))
    (source target : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    {value : FullVal} {old new : U32} {values : List ssa.ValId}
    (read : (CoreToFullSsa.operand entry input).read s.frame.regs = some value)
    (chosen : switchChoice kind value cases fallback args = some (old, values))
    (newId : ids.val[old.val]? = some new)
    {left right : Edge}
    (leftEdge : CoreToFullSsa.edge source base entry old values = some left)
    (rightEdge : CoreToFullSsa.edge target base entry new values = some right)
    (placed : (before.blocks s.currentModule)[s.frame.point.pc]? = some (selectedEdge left))
    (placed' : (after.blocks t.currentModule)[t.frame.point.pc]? = some (selectedEdge right))
    (sameArgs : right.arguments = left.arguments)
    (direction : right.target ≤ t.frame.point.pc ↔ left.target ≤ s.frame.point.pc)
    {bindings : List (Nat × FullVal)}
    (operands : left.arguments.mapM (fun (dst, operand) =>
      (operand.read s.frame.regs).map (dst, ·)) = some bindings) :
    (CoreToFullSsa.operand entry input).read t.frame.regs = some value ∧
    switchChoice kind value afterCases afterFallback args = some (new, values) ∧
    CoreToFullSsa.edge source base entry old values = some left ∧
    CoreToFullSsa.edge target base entry new values = some right ∧
    ∃ s' t', let cost := if left.target ≤ s.frame.point.pc then 1 else 0
      ControlStep runtime before s cost s' ∧ ControlStep runtime after t cost t' ∧ Aligned s' t' := by
  obtain ⟨updated, default, dest, output, choice, remapped⟩ := remapped_switch_choice rename value chosen
  cases output
  cases Option.some.inj (remapped.symm.trans newId)
  have regs : s.frame.regs = t.frame.regs := congrArg (fun state => state.frame.regs) aligned
  exact ⟨by rwa [← regs], choice, leftEdge, rightEdge,
    paired_selected_edge_steps runtime before after aligned placed placed' sameArgs direction operands⟩

/-- The direct tail-call rewrite leaves the callee id and arguments intact.
  An entry address can move independently of the caller's active PC. -/
theorem remapped_direct_tail_steps (runtime : Runtime World) (before after : Program)
    {s t : State World} (aligned : Aligned s t) (source target : ssa.SsaFunction)
    (base : Nat) (entry : List ssa.ValId)
    (sourceEntry targetEntry : ssa.FuncId → Option Nat)
    (sourceLink targetLink : CoreToFullSsa.Link)
    {ids : Slice U32} {callee : ssa.FuncId} {args : alloc.vec.Vec ssa.ValId} {rewritten : ssa.SsaTerm}
    (rename : ssa.verify.remap_term (.TailCallDirect callee args) ids = ok rewritten)
    {oldPc newPc : Nat}
    (oldEntry : CoreToFullSsa.term source base entry sourceEntry (.TailCallDirect callee args)
      sourceLink = some (.callDirect oldPc (args.val.map (CoreToFullSsa.operand entry)) .tail))
    (newEntry : CoreToFullSsa.term target base entry targetEntry (.TailCallDirect callee args)
      targetLink = some (.callDirect newPc (args.val.map (CoreToFullSsa.operand entry)) .tail))
    (oldCode : (before.blocks s.currentModule)[s.frame.point.pc]? =
      (CoreToFullSsa.term source base entry sourceEntry (.TailCallDirect callee args) sourceLink).map
        Block.control)
    (newCode : (after.blocks t.currentModule)[t.frame.point.pc]? =
      (CoreToFullSsa.term target base entry targetEntry rewritten targetLink).map Block.control)
    {values : List FullVal}
    (read : (args.val.map (CoreToFullSsa.operand entry)).mapM (Operand.read s.frame.regs) =
      some values) :
    ∃ s' t', ControlStep runtime before s 1 s' ∧ ControlStep runtime after t 1 t' ∧ Aligned s' t' := by
  have unchanged : rewritten = .TailCallDirect callee args := (Result.ok_injective rename).symm
  subst rewritten
  have registers : s.frame.regs = t.frame.regs := congrArg (fun state => state.frame.regs) aligned
  have read' : (args.val.map (CoreToFullSsa.operand entry)).mapM (Operand.read t.frame.regs) =
      some values := by rwa [← registers]
  have first := control_tail_step runtime before s
    (by simpa only [oldEntry, Option.map_some] using oldCode) read
  have second := control_tail_step runtime after t
    (by simpa only [newEntry, Option.map_some] using newCode) read'
  refine ⟨_, _, first, second, ?_⟩
  exact congrArg (fun state => atBudget
    ⟨⟨⟨state.currentModule, newPc⟩, fun n => values[n]?, [], none⟩, state.stack, state.process⟩
    (Spec.charge runtime.sliceReds t.process.reds 1).2) aligned

/-- A returning frame with a saved continuation resumes the same
  continuation and writes the same return values at both addresses. -/
theorem remapped_return_steps (runtime : Runtime World) (before after : Program)
    {s t : State World} (aligned : Aligned s t) (source target : ssa.SsaFunction)
    (base : Nat) (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat)
    {ids : Slice U32} {results : alloc.vec.Vec ssa.ValId} {rewritten : ssa.SsaTerm}
    (rename : ssa.verify.remap_term (.Return results) ids = ok rewritten)
    (oldCode : (before.blocks s.currentModule)[s.frame.point.pc]? =
      (CoreToFullSsa.term source base entry localEntry (.Return results)).map Block.control)
    (newCode : (after.blocks t.currentModule)[t.frame.point.pc]? =
      (CoreToFullSsa.term target base entry localEntry rewritten).map Block.control)
    {values : List FullVal} {caller : Continuation} {stack : List Continuation} {regs : RegFile}
    (read : (results.val.map (CoreToFullSsa.operand entry)).mapM (Operand.read s.frame.regs) =
      some values)
    (callers : s.stack = caller :: stack)
    (written : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) values = some regs) :
    ∃ s' t', ControlStep runtime before s 0 s' ∧ ControlStep runtime after t 0 t' ∧ Aligned s' t' := by
  have unchanged : rewritten = .Return results := (Result.ok_injective rename).symm
  subst rewritten
  have registers : s.frame.regs = t.frame.regs := congrArg (fun state => state.frame.regs) aligned
  have sameStack := congrArg (State.stack (World := World)) aligned
  have read' : (results.val.map (CoreToFullSsa.operand entry)).mapM (Operand.read t.frame.regs) =
      some values := by rwa [← registers]
  have first := control_return_step runtime before s (by simpa [CoreToFullSsa.term] using oldCode)
    read callers written
  have second := control_return_step runtime after t (by simpa [CoreToFullSsa.term] using newCode)
    read' (sameStack.symm.trans callers) written
  have resumed := congrArg
    (fun state : State World => (⟨{ caller.frame with regs }, stack, state.process⟩ : State World))
    aligned
  exact ⟨_, _, first, second, resumed⟩

/-- Run the same budget transition used by FullSsa on each edge, call,
  return, or inserted check along the path. -/
def chargePath (slice budget : Nat) : List Nat → Trace × Nat
  | [] => ([], budget)
  | cost :: rest =>
    let first := Spec.charge slice budget cost
    let suffix := chargePath slice first.2 rest
    (first.1 ++ suffix.1, suffix.2)

/-- A path aligns retained transfers and allows a new loop header to run
  on the target side alone. The cost sequences retain the exact position
  of every extra reduction check, even when its execution yields. -/
inductive CompactedControlPath (runtime : Runtime World) (before after : Program) :
    State World → State World → List Nat → List Nat → State World → State World → Prop where
  | refl {s t} : Aligned s t → CompactedControlPath runtime before after s t [] [] s t
  | retained {s t s' t' sf tf cost left right} :
      Aligned s t → ControlStep runtime before s cost s' → ControlStep runtime after t cost t' →
      CompactedControlPath runtime before after s' t' left right sf tf →
      CompactedControlPath runtime before after s t (cost :: left) (cost :: right) sf tf
  | inserted {s t t' sf tf left right} :
      Aligned s t →
      (after.blocks t.currentModule)[t.frame.point.pc]? = some (.control (.checkReductions 1)) →
      ControlStep runtime after t 1 t' →
      CompactedControlPath runtime before after s t' left right sf tf →
      CompactedControlPath runtime before after s t left (1 :: right) sf tf

/-- Both sides of a compacted path are genuine FullSsa runs. The endpoints
  retain the same computation, and each run's budget and yield events are
  calculated from its own starting budget and sequence of charges. -/
theorem compacted_control_path {runtime : Runtime World} {before after : Program}
    {s t sf tf : State World} {left right : List Nat}
    (path : CompactedControlPath runtime before after s t left right sf tf) :
    let source := chargePath runtime.sliceReds s.process.reds left
    let target := chargePath runtime.sliceReds t.process.reds right
    Steps (step runtime before) s source.1 sf ∧ Steps (step runtime after) t target.1 tf ∧
      sf.process.reds = source.2 ∧ tf.process.reds = target.2 ∧ Aligned sf tf := by
  induction path with
  | refl aligned => exact ⟨.refl _, .refl _, rfl, rfl, aligned⟩
  | retained _ left right _ ih =>
    obtain ⟨stepsLeft, stepsRight, budgetLeft, budgetRight, aligned⟩ := ih
    simp only [chargePath]
    rw [← left.remaining, ← right.remaining]
    exact ⟨.next left.step_eq stepsLeft, .next right.step_eq stepsRight, budgetLeft, budgetRight,
      aligned⟩
  | inserted _ _ right _ ih =>
    obtain ⟨stepsLeft, stepsRight, budgetLeft, budgetRight, aligned⟩ := ih
    simp only [chargePath]
    rw [← right.remaining]
    exact ⟨stepsLeft, .next right.step_eq stepsRight, budgetLeft, budgetRight, aligned⟩

/-- The charges on retained transfers are unchanged. Each extra target
  step contributes exactly one to the total requested reductions. -/
theorem compacted_control_path_cost {runtime : Runtime World} {before after : Program}
    {s t sf tf : State World} {left right : List Nat}
    (path : CompactedControlPath runtime before after s t left right sf tf) :
    ∃ inserted, right.length = left.length + inserted ∧ right.sum = left.sum + inserted := by
  induction path with
  | refl => exact ⟨0, rfl, rfl⟩
  | retained _ _ _ _ ih =>
    obtain ⟨inserted, length, sum⟩ := ih
    refine ⟨inserted, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.sum_cons]; omega
  | inserted _ _ _ _ ih =>
    obtain ⟨inserted, length, sum⟩ := ih
    refine ⟨inserted + 1, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.sum_cons]; omega

/-- Prepend the extra step when the production header marking has really
  inserted a check before the original instructions. -/
theorem compacted_control_path_header {runtime : Runtime World} {before after : Program}
    {s t sf tf : State World} {left right : List Nat} (aligned : Aligned s t)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    {original final : List ssa.SsaInstr}
    (marked : final = headerInstructions true original)
    (noCheck : ∀ cost rest, original ≠ .RedsCheck cost :: rest)
    (placed : (after.blocks t.currentModule)[t.frame.point.pc]? =
      final.head?.bind (fun i => CoreToFullSsa.instr f base entry i link))
    (rest : CompactedControlPath runtime before after s (t.charge runtime 1).2.advance left right sf tf) :
    CompactedControlPath runtime before after s t left (1 :: right) sf tf := by
  obtain ⟨inserted, fires⟩ := inserted_header_step runtime after t f base entry link marked noCheck placed
  refine .inserted aligned ?_ ⟨fires, rfl⟩ rest
  rwa [inserted] at placed

private theorem run_return_after {transition : State World → TracedStep (State World)}
    {initial final : State World} {events : Trace} {value : FullVal}
    (path : Steps transition initial events final)
    (returned : transition final = .done [.evReturn value] (.returned value)) :
    ∃ fuel, TracedStep.run transition fuel initial =
      (events ++ [.evReturn value], some (.inl (.returned value))) := by
  induction path with
  | refl => exact ⟨1, by simp [TracedStep.run, returned]⟩
  | next step _ ih =>
    obtain ⟨fuel, result⟩ := ih returned
    exact ⟨fuel + 1, by simp only [TracedStep.run, step, result, List.append_assoc]⟩

/-- A paired path ending with a top-level return produces the same value.
  Its two complete traces include their respective scheduler events. -/
theorem compacted_control_path_return {runtime : Runtime World} {before after : Program}
    {s t sf tf : State World} {left right : List Nat}
    (path : CompactedControlPath runtime before after s t left right sf tf)
    {operands : List Operand} {value : FullVal}
    (placed : (before.blocks sf.currentModule)[sf.frame.point.pc]? = some (.control (.retMany operands)))
    (placed' : (after.blocks tf.currentModule)[tf.frame.point.pc]? = some (.control (.retMany operands)))
    (read : operands.mapM (Operand.read sf.frame.regs) = some [value])
    (stackEmpty : sf.stack = []) :
    ∃ leftFuel rightFuel,
      TracedStep.run (step runtime before) leftFuel s =
        ((chargePath runtime.sliceReds s.process.reds left).1 ++ [.evReturn value],
          some (.inl (.returned value))) ∧
      TracedStep.run (step runtime after) rightFuel t =
        ((chargePath runtime.sliceReds t.process.reds right).1 ++ [.evReturn value],
          some (.inl (.returned value))) := by
  obtain ⟨leftPath, rightPath, _, _, aligned⟩ := compacted_control_path path
  have registers := congrArg (fun state : State World => state.frame.regs) aligned
  change sf.frame.regs = tf.frame.regs at registers
  have stack := congrArg (State.stack (World := World)) aligned
  have read' : operands.mapM (Operand.read tf.frame.regs) = some [value] := by rwa [← registers]
  have stackEmpty' : tf.stack = [] := stack.symm.trans stackEmpty
  obtain ⟨leftFuel, beforeRun⟩ := run_return_after (value := value) leftPath
    (by simp [step, placed, exec, execTerm, read, returnValues, stackEmpty])
  obtain ⟨rightFuel, afterRun⟩ := run_return_after (value := value) rightPath
    (by simp [step, placed', exec, execTerm, read', returnValues, stackEmpty'])
  exact ⟨leftFuel, rightFuel, beforeRun, afterRun⟩

end BeamcProofs.Opt.Extracted.LiftCfgSimulation
