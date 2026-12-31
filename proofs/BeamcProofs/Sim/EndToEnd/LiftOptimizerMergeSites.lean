import BeamcProofs.Opt.Extracted.RewriteSubst
import BeamcProofs.Sim.BeamToSsa.LiftSsaExt
import BeamcProofs.Opt.FullPassSound.Trace

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {World : Type}

/-- Each paired write must update both sides of every tracked value, or
neither side. Other registers may differ through the resolved aliases. -/
def MergeWriteSlots (aliases : Slice ssa.ValId) (entry : List ssa.ValId) (slots : List Nat) : Prop :=
  ∀ id dst, dst ∈ slots →
    (CoreToFullSsa.slot entry id = dst ↔ CoreToFullSsa.slot entry (aliases.val[id.val]?.getD id) = dst)

private theorem merge_write_values {aliases : Slice ssa.ValId} {entry : List ssa.ValId}
    {before after : RegFile} (agree : RewriteSubst.Values aliases entry entry before after)
    {bindings : List (Nat × FullVal)} (paired : MergeWriteSlots aliases entry (bindings.map Prod.fst)) :
    RewriteSubst.Values aliases entry entry
      (bindings.foldl (fun regs (dst, value) => regs.write dst value) before)
      (bindings.foldl (fun regs (dst, value) => regs.write dst value) after) := by
  induction bindings generalizing before after with
  | nil => exact agree
  | cons write bindings ih =>
    obtain ⟨dst, value⟩ := write
    simp only [List.foldl_cons]
    apply ih
    · intro id
      have hit := paired id dst (List.mem_cons_self ..)
      by_cases left : CoreToFullSsa.slot entry id = dst
      · simp [CoreToFullSsa.operand, FullSsa.Operand.read, RegFile.write, left, hit.mp left]
      · have right := mt hit.mpr left
        simpa [CoreToFullSsa.operand, FullSsa.Operand.read, RegFile.write, Ne.symm left, Ne.symm right] using agree id
    · intro id slot member
      exact paired id slot (List.mem_cons_of_mem _ member)

/-- Result registers may differ before and after a landing. Both sides
still bind the same result values and preserve the resolved value relation
when the paired writes respect that relation. -/
theorem merge_bind_results {aliases : Slice ssa.ValId} {entry : List ssa.ValId} {before after : RegFile}
    {slots : List Nat} {values : List FullVal}
    (agree : RewriteSubst.Values aliases entry entry before after)
    (paired : MergeWriteSlots aliases entry slots) (arity : slots.length = values.length) :
    ∃ beforeRegs afterRegs, FullSsa.bindResults before slots values = some beforeRegs ∧
      FullSsa.bindResults after slots values = some afterRegs ∧
      RewriteSubst.Values aliases entry entry beforeRegs afterRegs := by
  unfold FullSsa.bindResults
  simp only [arity, ↓reduceIte, Option.some.injEq]
  refine ⟨_, _, rfl, rfl, merge_write_values agree ?_⟩
  intro id dst member
  apply paired id dst
  obtain ⟨⟨slot, value⟩, zipped, rfl⟩ := List.mem_map.mp member
  exact (List.of_mem_zip zipped).1

/-- A pair of continuing runs with the same visible events. Block motion
can change the number of steps or the locations of reduction charges. -/
structure MergeSegment (runtime : Runtime World) (before after : Program)
    (leftEvents rightEvents : Trace) (s t s' t' : State World) : Prop where
  source : Steps (step runtime before) s leftEvents s'
  target : Steps (step runtime after) t rightEvents t'
  visible : eraseInternalEvents leftEvents = eraseInternalEvents rightEvents

theorem MergeSegment.single {runtime : Runtime World} {before after : Program}
    {leftEvents rightEvents : Trace} {s t s' t' : State World}
    (left : step runtime before s = .next leftEvents s')
    (right : step runtime after t = .next rightEvents t')
    (visible : eraseInternalEvents leftEvents = eraseInternalEvents rightEvents) :
    MergeSegment runtime before after leftEvents rightEvents s t s' t' :=
  ⟨by simpa only [List.append_nil] using Steps.next left (.refl s'),
   by simpa only [List.append_nil] using Steps.next right (.refl t'), visible⟩

/-- The two linked readers consume the same exception from distinct frames.
The post-landing frames still agree through the actual alias table. -/
theorem MergeSegment.landing (runtime : Runtime World) {before after : Program}
    {s t : State World} {aliases : Slice ssa.ValId} {entry : List ssa.ValId}
    {kind : HandlerKind} {slots : List Nat} {oldHandler newHandler : Handler} {exception : Exception}
    (left : before.fetch s.frame.point = some (.landing kind slots))
    (right : after.fetch t.frame.point = some (.landing kind slots))
    (oldPending : s.frame.caught = some (oldHandler, exception))
    (newPending : t.frame.caught = some (newHandler, exception))
    (oldKind : oldHandler.kind = kind) (newKind : newHandler.kind = kind)
    (agree : RewriteSubst.Values aliases entry entry s.frame.regs t.frame.regs)
    (paired : MergeWriteSlots aliases entry slots)
    (arity : slots.length = (landingValues runtime kind exception).length) :
    ∃ (s' t' : State World), MergeSegment runtime before after [] [] s t s' t' ∧
      RewriteSubst.Values aliases entry entry s'.frame.regs t'.frame.regs ∧
      s'.frame.caught = none ∧ t'.frame.caught = none := by
  obtain ⟨rs, rt, boundS, boundT, related⟩ := merge_bind_results agree paired arity
  exact ⟨_, _, MergeSegment.single
    (landing_step runtime before s left oldPending oldKind boundS)
    (landing_step runtime after t right newPending newKind boundT) rfl, related, rfl, rfl⟩

/-- A successful ordinary primitive may read differently numbered slots.
Once both reads and evaluations agree, the paired writes preserve the
same register relation as the handler reader. -/
theorem MergeSegment.primitive (runtime : Runtime World) {before after : Program}
    {s t : State World} {aliases : Slice ssa.ValId} {entry : List ssa.ValId}
    {leftBody rightBody : Block} {op : Primitive} {leftArgs rightArgs : List FullSsa.Operand}
    {slots : List Nat} {args values : List FullVal}
    (left : before.fetch s.frame.point = some leftBody) (right : after.fetch t.frame.point = some rightBody)
    (leftShape : PrimitiveBlock op leftArgs slots none leftBody)
    (rightShape : PrimitiveBlock op rightArgs slots none rightBody)
    (leftRead : leftArgs.mapM (FullSsa.Operand.read s.frame.regs) = some args)
    (rightRead : rightArgs.mapM (FullSsa.Operand.read t.frame.regs) = some args)
    (leftEval : op.eval runtime s.currentModule s.process args = .values values s.process [])
    (rightEval : op.eval runtime t.currentModule t.process args = .values values t.process [])
    (agree : RewriteSubst.Values aliases entry entry s.frame.regs t.frame.regs)
    (paired : MergeWriteSlots aliases entry slots) (arity : slots.length = values.length) :
    ∃ s' t', MergeSegment runtime before after [] [] s t s' t' ∧
      RewriteSubst.Values aliases entry entry s'.frame.regs t'.frame.regs := by
  obtain ⟨rs, rt, boundS, boundT, related⟩ := merge_bind_results agree paired arity
  exact ⟨_, _, MergeSegment.single
    (primitive_success_step left leftShape leftRead leftEval boundS)
    (primitive_success_step right rightShape rightRead rightEval boundT) rfl, related⟩

private theorem merge_jump (runtime : Runtime World) (state : State World) (destination : Nat) :
    ∃ events next, jump runtime state destination = .next events next ∧
      eraseInternalEvents events = [] ∧ next.frame.regs = state.frame.regs ∧
      next.frame.caught = state.frame.caught ∧ next.frame.point = ⟨state.currentModule, destination⟩ := by
  unfold jump
  split
  · refine ⟨(state.charge runtime 1).1, (state.charge runtime 1).2.atPc destination, rfl, ?_, rfl, rfl, rfl⟩
    change eraseInternalEvents (Spec.charge runtime.sliceReds state.process.reds 1).1 = []
    unfold Spec.charge
    split <;> rfl
  · exact ⟨[], _, rfl, rfl, rfl, rfl, rfl⟩

/-- A removed TRY trampoline can be a source-only step. It installs
the source edge parameters before the double-state reader comparison. -/
theorem MergeSegment.hidden_jump (runtime : Runtime World) {before after : Program}
    {s t : State World} {edge : FullSsa.Edge} {bindings : List (Nat × FullVal)}
    (fetched : before.fetch s.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (read : edge.arguments.mapM (fun (dst, operand) => (operand.read s.frame.regs).map (dst, ·)) = some bindings) :
    ∃ events s', MergeSegment runtime before after events [] s t s' t ∧
      s'.frame.regs = bindings.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs ∧
      s'.frame.caught = s.frame.caught ∧ s'.frame.point = ⟨s.currentModule, edge.target⟩ := by
  let bound := s.withRegs (bindings.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs)
  have took : step runtime before s = jump runtime bound edge.target := by
    rw [step_of_fetch runtime before s fetched]
    simp only [exec, FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, ↓reduceIte]
    rw [FullSsa.execEdge, read]
  obtain ⟨events, next, went, quiet, sameRegs, sameCaught, point⟩ := merge_jump runtime bound edge.target
  refine ⟨events, next, ⟨?_, Steps.refl t, quiet⟩, sameRegs, sameCaught, point⟩
  simpa only [List.append_nil] using Steps.next (took.trans went) (Steps.refl next)

/-- Adapt the selected edges of `merge_blocks_linked_switch` to a paired
segment. A newly forward/backward jump can change yields but both sides
consume the same ordered bindings. -/
theorem MergeSegment.select (runtime : Runtime World) {before after : Program}
    {s t : State World} {aliases : Slice ssa.ValId} {entry : List ssa.ValId}
    {bindings : List (Nat × FullVal)} {leftPc rightPc : Nat}
    (left : step runtime before s = jump runtime
      (s.withRegs (bindings.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs)) leftPc)
    (right : step runtime after t = jump runtime
      (t.withRegs (bindings.foldl (fun regs (dst, value) => regs.write dst value) t.frame.regs)) rightPc)
    (agree : RewriteSubst.Values aliases entry entry s.frame.regs t.frame.regs)
    (paired : MergeWriteSlots aliases entry (bindings.map Prod.fst)) :
    ∃ leftEvents rightEvents s' t', MergeSegment runtime before after leftEvents rightEvents s t s' t' ∧
      RewriteSubst.Values aliases entry entry s'.frame.regs t'.frame.regs := by
  let leftBound := s.withRegs (bindings.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs)
  let rightBound := t.withRegs (bindings.foldl (fun regs (dst, value) => regs.write dst value) t.frame.regs)
  have related : RewriteSubst.Values aliases entry entry leftBound.frame.regs rightBound.frame.regs :=
    merge_write_values agree paired
  obtain ⟨oldEvents, s', oldJump, oldQuiet, oldRegs, _, _⟩ := merge_jump runtime leftBound leftPc
  obtain ⟨newEvents, t', newJump, newQuiet, newRegs, _, _⟩ := merge_jump runtime rightBound rightPc
  refine ⟨oldEvents, newEvents, s', t',
    MergeSegment.single (left.trans oldJump) (right.trans newJump) (oldQuiet.trans newQuiet.symm), ?_⟩
  rwa [oldRegs, newRegs]

end BeamcProofs.Sim.EndToEnd
