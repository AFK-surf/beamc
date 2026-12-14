import BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftCloseFields

/-! The analysed entry stack at an edge's destination.

At an emission cursor, the stack is the block's analysed entry stack followed
by the effects of the instructions dispatched before it, none of which ends
the block. The analysis walked the block from the same entry stack over the
same effects, so it recorded the cursor's stack at every block the cursor's
effect names. `edge_label_analysed` uses this to discharge the
entry-stack premise of `FramePlacement.edge_label`. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftHandlerEntry

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open LiftHandlerAnalysis (Stack Recorded LabelBlock AnalysisWalk BlockDone EdgesRecorded)

/-- An instruction whose effect sets no handler and does not end the block. -/
def Plain (s : FnLift) (j : Usize) : Prop :=
  ∃ e : BeamcCore.Lift.ssa.lift.Eff, FnLift.eff s j = ok e ∧
    LiftEffectFields.fieldsOf e = LiftEffectFields.defaultFields ∧ e.terminator = false

theorem walk_index_le {base : FnLift} {start finish : Stack × Usize}
    (walk : LiftHandlerStack.StackWalk base start finish) : start.2.val ≤ finish.2.val := by
  induction walk with
  | refl => exact le_refl _
  | @step _ i next _ width ih =>
    change start.2.val ≤ i.val at ih
    change start.2.val ≤ next.val
    omega

/-- The stack transition reads only the three handler fields. -/
theorem apply_stack_fields {st : Stack} {e e' : BeamcCore.Lift.ssa.lift.Eff}
    (push : e'.push = e.push) (pop : e'.pop = e.pop) (trim : e'.trim = e.trim) :
    FnLift.apply_stack st e' = FnLift.apply_stack st e := by
  unfold FnLift.apply_stack
  rw [push, pop, trim]

/-- A fitting analysed effect is the emission step's effect. -/
theorem stepStack_of_fit {base fin : FnLift}
    (same : LiftLiteral.HandlerEffects fin = LiftLiteral.HandlerEffects base) {stack st' : Stack} {j : Usize}
    {e : BeamcCore.Lift.ssa.lift.Eff} (read : FnLift.eff fin j = ok e)
    (fits : FnLift.apply_stack stack e = ok (true, st')) : LiftHandlerStack.stepStack base stack j = st' := by
  obtain ⟨prior, readPrior, push, pop, trim⟩ := LiftLiteral.handler_effect_read_before same read
  exact LiftStackFields.appliedStack_of (self := { base with hstack := stack }) readPrior
    ((apply_stack_fields push pop trim).trans fits)

/-- Over instructions that do not end the block, the emission walk is the
analysis walk. -/
theorem walk_to_analysis {base fin : FnLift}
    (sameHandlers : LiftLiteral.HandlerEffects fin = LiftLiteral.HandlerEffects base)
    {stop : Usize} {st0 : Stack} {first : Usize} {start : Stack × Usize} {h : Stack} {index : Usize}
    (init : AnalysisWalk fin stop (st0, first) start)
    (walk : LiftHandlerStack.StackWalk base start (h, index))
    (fits : ∀ (stj : Stack) (j : Usize), AnalysisWalk fin stop (st0, first) (stj, j) → j.val < stop.val →
      ∃ (e : BeamcCore.Lift.ssa.lift.Eff) (st' : Stack), FnLift.eff fin j = ok e ∧
        FnLift.apply_stack stj e = ok (true, st'))
    (continues : ∀ (j : Usize) (e : BeamcCore.Lift.ssa.lift.Eff), start.2.val ≤ j.val → j.val < index.val →
      FnLift.eff fin j = ok e → e.terminator = false)
    (inside : index.val ≤ stop.val) :
    AnalysisWalk fin stop (st0, first) (h, index) := by
  revert continues inside
  generalize hc : (h, index) = c at walk
  induction walk generalizing h index with
  | refl =>
    intro _ _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    exact init
  | @step st i next prior width ih =>
    intro continues inside
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    have low : start.2.val ≤ i.val := walk_index_le prior
    have walked := ih rfl (fun j e lo hi read => continues j e lo (by omega) read) (by omega)
    have lt : i < stop := by scalar_tac
    obtain ⟨e, st', read, apply⟩ := fits st i walked (by scalar_tac)
    rw [stepStack_of_fit sameHandlers read apply]
    exact .step walked lt read apply (continues i e low (by omega) read) width

private theorem instruction_of_dispatch {state : FnLift} {input : LiftInput} {idx block : Usize} {out}
    (run : FnLift.lift_instr state input idx block = ok out) :
    ∃ ins, input.m.code.val[idx.val]? = some ins := by
  unfold FnLift.lift_instr at run
  obtain ⟨ins, read, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  exact ⟨_, List.getElem?_eq_getElem inside⟩

private theorem body_active {input : LiftInput} {block : Usize} {before after : FnLift × Usize}
    (run : LiftCfgSim.blockBody input block before = ok (cont after)) : before.1.cur ≠ none := by
  rcases before with ⟨state, index⟩
  intro closed
  change state.cur = none at closed
  unfold LiftCfgSim.blockBody FnLift.lift_block_loop2.body at run
  obtain ⟨stop, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  split at run <;> simp [closed, core.option.Option.is_some] at run

/-- While a block's emission is open, none of the instructions it dispatched
ends the block. -/
theorem open_dispatches {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) (open' : finish.1.cur ≠ none) :
    ∀ j : Usize, start.2.val ≤ j.val → j.val < finish.2.val →
      ∃ ins, input.m.code.val[j.val]? = some ins ∧ LiftCloseFields.terminatorOpcode ins.opcode = false := by
  induction steps with
  | refl => intro j lo hi; omega
  | @next before after skip prior body dispatch width ih =>
    intro j lo hi
    have single : skip.val = 0 := by
      rcases LiftSkipFields.skip_closes dispatch with zero | closed
      · exact zero
      · exact (open' closed).elim
    by_cases here : j.val = before.2.val
    · obtain rfl : j = before.2 := UScalar.eq_of_val_eq here
      obtain ⟨ins, atIndex⟩ := instruction_of_dispatch dispatch
      refine ⟨ins, atIndex, ?_⟩
      cases term : LiftCloseFields.terminatorOpcode ins.opcode
      · rfl
      · exact (open' (LiftCloseFields.terminator_closes atIndex term dispatch)).elim
    · exact ih (body_active body) j lo (by omega)

/-- At an emission cursor of an open block, the analysis walked the block up
to the cursor with the cursor's stack, and records the edges and handler labels
of every instruction it visited. The analysis
walked the block from the same entry stack over the same handler columns; the
block's label instruction sets no handler, and no instruction before the
cursor ends the block. The analysed state `fin` has the schedule start's
handler columns, block starts and entry table. -/
theorem site_walked {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LiftMixed.LinkedLift core f) {block index : Usize} {state : FnLift}
    (emission : lifted.emitsIn block index state) (open' : state.cur ≠ none)
    {fin : FnLift} (analysed : ∀ b st0, Recorded fin b st0 → BlockDone fin b)
    (sameHandlers : LiftLiteral.HandlerEffects fin = LiftLiteral.HandlerEffects lifted.start)
    (sameEntries : lifted.start.entry_state = fin.entry_state)
    (sameStarts : lifted.start.bstart = fin.bstart)
    {st0 : Stack} {label stop : Usize}
    (recorded : Recorded fin block.val st0)
    (finStart : fin.bstart.val[block.val]? = some label)
    (finStop : fin.bend.val[block.val]? = some stop)
    (labelPlain : Plain fin label)
    (continues : ∀ (j : Usize) (e : BeamcCore.Lift.ssa.lift.Eff) (ins : beam.BeamInstr),
      label.val < j.val → j.val < index.val → FnLift.eff fin j = ok e →
      lifted.input.m.code.val[j.val]? = some ins → LiftCloseFields.terminatorOpcode ins.opcode = false →
      e.terminator = false)
    (inside : index.val < stop.val) :
    AnalysisWalk fin stop (st0, label) (state.hstack, index) ∧
      ∀ (stj : Stack) (j : Usize), AnalysisWalk fin stop (st0, label) (stj, j) → j.val < stop.val →
        EdgesRecorded fin fin stj j := by
  have entered : lifted.start.entry_state.val[block.val]? = some (some st0) := by
    rw [sameEntries]; exact recorded
  have labelAt : lifted.start.bstart.val[block.val]? = some label := by rw [sameStarts]; exact finStart
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, steps, _, _⟩ := emission
  obtain ⟨_, label2, _, hstack, _, labelAt', startIndex, shape, entry⟩ := LiftMixed.block_start_shape started
  have frame := LiftEmissionEffects.function_emission_frame path
  rw [frame.starts, labelAt] at labelAt'
  obtain rfl := Option.some.inj labelAt'
  have startI : start.2.val = label.val + 1 := startIndex
  have startH : start.1.hstack = st0 := by
    rw [shape]
    exact entry st0 (by rw [frame.entries]; exact entered)
  have walk := LiftHandlerStack.block_walk_stack lifted path started steps open'
  rw [startH] at walk
  have dispatched := open_dispatches steps open'
  obtain ⟨_, done⟩ := analysed _ _ recorded
  have blockDone := (done st0 label stop recorded finStart finStop).1
  obtain ⟨eLabel, readLabel, fieldsLabel, termLabel⟩ := labelPlain
  have labelLt : label < stop := by
    have := walk_index_le walk
    change start.2.val ≤ index.val at this
    scalar_tac
  have first : AnalysisWalk fin stop (st0, label) (st0, start.2) :=
    .step (.refl _) labelLt readLabel (LiftHandlerStack.apply_stack_default fieldsLabel) termLabel startI
  have walked := walk_to_analysis (sameHandlers.trans (by rfl)) first walk
    (fun stj j walkJ high => (blockDone stj j walkJ high).1)
    (fun j e' lo hi read' => by
      obtain ⟨ins, atIndex, term⟩ := dispatched j lo hi
      exact continues j e' ins (by change start.2.val ≤ j.val at lo; omega) hi read' atIndex term)
    inside.le
  exact ⟨walked, blockDone⟩

/-- At an emission cursor of an open block, the analysis walked the block up
to the cursor with the cursor's stack, so the cursor's effect fits that stack
and its edges and handler label are recorded at their blocks. The analysis
walked the block from the same entry stack over the same handler columns; the
block's label instruction sets no handler, and no instruction before the
cursor ends the block. The analysed state `fin` has the schedule start's
handler columns, block starts and entry table. -/
theorem site_recorded {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LiftMixed.LinkedLift core f) {block index : Usize} {state : FnLift}
    (emission : lifted.emitsIn block index state) (open' : state.cur ≠ none)
    {fin : FnLift} (analysed : ∀ b st0, Recorded fin b st0 → BlockDone fin b)
    (sameHandlers : LiftLiteral.HandlerEffects fin = LiftLiteral.HandlerEffects lifted.start)
    (sameEntries : lifted.start.entry_state = fin.entry_state)
    (sameStarts : lifted.start.bstart = fin.bstart)
    {st0 : Stack} {label stop : Usize}
    (recorded : Recorded fin block.val st0)
    (finStart : fin.bstart.val[block.val]? = some label)
    (finStop : fin.bend.val[block.val]? = some stop)
    (labelPlain : Plain fin label)
    (continues : ∀ (j : Usize) (e : BeamcCore.Lift.ssa.lift.Eff) (ins : beam.BeamInstr),
      label.val < j.val → j.val < index.val → FnLift.eff fin j = ok e →
      lifted.input.m.code.val[j.val]? = some ins → LiftCloseFields.terminatorOpcode ins.opcode = false →
      e.terminator = false)
    (inside : index.val < stop.val) :
    EdgesRecorded fin fin state.hstack index := by
  obtain ⟨walked, blockDone⟩ := site_walked lifted emission open' analysed sameHandlers sameEntries sameStarts recorded finStart finStop labelPlain continues inside
  exact blockDone state.hstack index walked inside

/-- At an emission cursor of an open block, the analysis records the cursor's
stack at every block the cursor's effect names (see `site_recorded`). -/
theorem entry_stack_of_edge {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LiftMixed.LinkedLift core f) {block index : Usize} {state : FnLift}
    (emission : lifted.emitsIn block index state) (open' : state.cur ≠ none)
    {fin : FnLift} (analysed : ∀ b st0, Recorded fin b st0 → BlockDone fin b)
    (sameHandlers : LiftLiteral.HandlerEffects fin = LiftLiteral.HandlerEffects lifted.start)
    (sameEntries : lifted.start.entry_state = fin.entry_state)
    (sameStarts : lifted.start.bstart = fin.bstart)
    {st0 : Stack} {label stop : Usize}
    (recorded : Recorded fin block.val st0)
    (finStart : fin.bstart.val[block.val]? = some label)
    (finStop : fin.bend.val[block.val]? = some stop)
    (labelPlain : Plain fin label)
    (continues : ∀ (j : Usize) (e : BeamcCore.Lift.ssa.lift.Eff) (ins : beam.BeamInstr),
      label.val < j.val → j.val < index.val → FnLift.eff fin j = ok e →
      lifted.input.m.code.val[j.val]? = some ins → LiftCloseFields.terminatorOpcode ins.opcode = false →
      e.terminator = false)
    (inside : index.val < stop.val)
    {label' : U32} {target : Usize}
    (siteEdge : ∀ e, FnLift.eff fin index = ok e →
      LiftEffectFields.fieldsOf e = LiftEffectFields.defaultFields ∧ ∃ k : Nat, e.edges.val[k]? = some label')
    (named : LabelBlock fin label' target) :
    lifted.start.entry_state.val[target.val]? = some (some state.hstack) := by
  have recordedEdges := site_recorded lifted emission open' analysed sameHandlers sameEntries sameStarts
    recorded finStart finStop labelPlain continues inside
  obtain ⟨e, _, read, _⟩ := recordedEdges.1
  obtain ⟨fields, k, edgeAt⟩ := siteEdge e read
  have target' := (recordedEdges.2 e state.hstack read
    (LiftHandlerStack.apply_stack_default fields)).1 k label' target edgeAt named
  unfold Recorded at target'
  rw [← sameEntries] at target'
  exact target'

/-- At an emission cursor whose effect pushes a handler, the analysis records
the stack after the push at the handler label's block (see `site_recorded`). -/
theorem entry_stack_of_push {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LiftMixed.LinkedLift core f) {block index : Usize} {state : FnLift}
    (emission : lifted.emitsIn block index state) (open' : state.cur ≠ none)
    {fin : FnLift} (analysed : ∀ b st0, Recorded fin b st0 → BlockDone fin b)
    (sameHandlers : LiftLiteral.HandlerEffects fin = LiftLiteral.HandlerEffects lifted.start)
    (sameEntries : lifted.start.entry_state = fin.entry_state)
    (sameStarts : lifted.start.bstart = fin.bstart)
    {st0 : Stack} {label stop : Usize}
    (recorded : Recorded fin block.val st0)
    (finStart : fin.bstart.val[block.val]? = some label)
    (finStop : fin.bend.val[block.val]? = some stop)
    (labelPlain : Plain fin label)
    (continues : ∀ (j : Usize) (e : BeamcCore.Lift.ssa.lift.Eff) (ins : beam.BeamInstr),
      label.val < j.val → j.val < index.val → FnLift.eff fin j = ok e →
      lifted.input.m.code.val[j.val]? = some ins → LiftCloseFields.terminatorOpcode ins.opcode = false →
      e.terminator = false)
    (inside : index.val < stop.val)
    {handler : U32} {target : Usize}
    (sitePush : ∀ e, FnLift.eff fin index = ok e → ∃ y isCatch, e.push = some (y, handler, isCatch))
    (named : LabelBlock fin handler target) :
    ∃ (e : BeamcCore.Lift.ssa.lift.Eff) (st' : Stack), FnLift.eff fin index = ok e ∧
      FnLift.apply_stack state.hstack e = ok (true, st') ∧
      lifted.start.entry_state.val[target.val]? = some (some st') := by
  have recordedEdges := site_recorded lifted emission open' analysed sameHandlers sameEntries sameStarts
    recorded finStart finStop labelPlain continues inside
  obtain ⟨e, st', read, apply⟩ := recordedEdges.1
  obtain ⟨y, isCatch, pushed⟩ := sitePush e read
  have target' := (recordedEdges.2 e st' read apply).2 y handler isCatch target pushed named
  unfold Recorded at target'
  rw [← sameEntries] at target'
  exact ⟨e, st', read, apply, target'⟩

/-- At the end of an open block, the analysis records the cursor's stack at
the next block, where the block falls through. -/
theorem entry_stack_of_fallthrough {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LiftMixed.LinkedLift core f) {block index : Usize} {state : FnLift}
    (emission : lifted.emitsIn block index state) (open' : state.cur ≠ none)
    {fin : FnLift} (analysed : ∀ b st0, Recorded fin b st0 → BlockDone fin b)
    (sameHandlers : LiftLiteral.HandlerEffects fin = LiftLiteral.HandlerEffects lifted.start)
    (sameEntries : lifted.start.entry_state = fin.entry_state)
    (sameStarts : lifted.start.bstart = fin.bstart)
    {st0 : Stack} {label stop : Usize}
    (recorded : Recorded fin block.val st0)
    (finStart : fin.bstart.val[block.val]? = some label)
    (finStop : fin.bend.val[block.val]? = some stop)
    (labelPlain : Plain fin label)
    (continues : ∀ (j : Usize) (e : BeamcCore.Lift.ssa.lift.Eff) (ins : beam.BeamInstr),
      label.val < j.val → j.val < index.val → FnLift.eff fin j = ok e →
      lifted.input.m.code.val[j.val]? = some ins → LiftCloseFields.terminatorOpcode ins.opcode = false →
      e.terminator = false)
    (atEnd : index.val = stop.val) (room : block.val + 1 < fin.bstart.val.length) :
    lifted.start.entry_state.val[block.val + 1]? = some (some state.hstack) := by
  have entered : lifted.start.entry_state.val[block.val]? = some (some st0) := by
    rw [sameEntries]; exact recorded
  have labelAt : lifted.start.bstart.val[block.val]? = some label := by rw [sameStarts]; exact finStart
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, steps, _, _⟩ := emission
  obtain ⟨_, label2, _, hstack, _, labelAt', startIndex, shape, entry⟩ := LiftMixed.block_start_shape started
  have frame := LiftEmissionEffects.function_emission_frame path
  rw [frame.starts, labelAt] at labelAt'
  obtain rfl := Option.some.inj labelAt'
  have startI : start.2.val = label.val + 1 := startIndex
  have startH : start.1.hstack = st0 := by
    rw [shape]
    exact entry st0 (by rw [frame.entries]; exact entered)
  have walk := LiftHandlerStack.block_walk_stack lifted path started steps open'
  rw [startH] at walk
  have dispatched := open_dispatches steps open'
  obtain ⟨_, done⟩ := analysed _ _ recorded
  have blockDone := (done st0 label stop recorded finStart finStop).1
  obtain ⟨eLabel, readLabel, fieldsLabel, termLabel⟩ := labelPlain
  have labelLt : label < stop := by
    have := walk_index_le walk
    change start.2.val ≤ index.val at this
    scalar_tac
  have first : AnalysisWalk fin stop (st0, label) (st0, start.2) :=
    .step (.refl _) labelLt readLabel (LiftHandlerStack.apply_stack_default fieldsLabel) termLabel startI
  have walked := walk_to_analysis (sameHandlers.trans (by rfl)) first walk
    (fun stj j walkJ high => (blockDone stj j walkJ high).1)
    (fun j e' lo hi read' => by
      obtain ⟨ins, atIndex, term⟩ := dispatched j lo hi
      exact continues j e' ins (by change start.2.val ≤ j.val at lo; omega) hi read' atIndex term)
    atEnd.le
  have next := (done st0 label stop recorded finStart finStop).2 state.hstack index walked atEnd.ge room
  unfold Recorded at next
  rw [← sameEntries] at next
  exact next


open Spec FullMachine BeamcProofs.Opt.Extracted LiftMixed in
/-- `FramePlacement.edge_label` with the destination's entry stack taken from
the handler analysis. The source block's label instruction sets no handler,
the analysed effects before the site do not end the block exactly when their
opcodes do not, the site's effect names the destination's label, and the
analysed state `fin` has the site's handler columns, block starts and entry
table. -/
theorem edge_label_analysed {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Spec.FullMachine.Frame} (site : FramePlacement core s t)
    {dest index bytecode label : Usize} {arguments : alloc.vec.Vec ssa.ValId} {id : U32}
    {destState : FnLift} {before original : ssa.SsaBlock} {instruction : beam.BeamInstr}
    {writes : List (Nat × FullVal)} {sLabel tLanding : Spec.FullMachine.Frame}
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (edge : FnLift.edge_args site.state site.lifted.input dest none index = ok (.Ok arguments))
    (destEmission : site.lifted.emitsIn dest bytecode destState)
    (labelAt : destState.bstart.val[dest.val]? = some label) (atLabel : bytecode.val = label.val + 1)
    (numbered : destState.ssa_of.val[dest.val]? = some id)
    (fresh : destState.blocks.val[id.val]? = some before) (empty : before.instrs.val = [])
    (originalAt : site.lifted.emitted.blocks.val[id.val]? = some original)
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks id.val)
    {fin : FnLift} (analysed : ∀ b st0, Recorded fin b st0 → BlockDone fin b)
    (sameHandlers : LiftLiteral.HandlerEffects fin = LiftLiteral.HandlerEffects site.state)
    (sameEntries : site.state.entry_state = fin.entry_state) (sameStarts : site.state.bstart = fin.bstart)
    {st0 : Stack} {sourceLabel stop : Usize} (recorded : Recorded fin site.block.val st0)
    (sourceStart : fin.bstart.val[site.block.val]? = some sourceLabel)
    (sourceStop : fin.bend.val[site.block.val]? = some stop)
    (labelPlain : Plain fin sourceLabel)
    (continues : ∀ (j : Usize) (e : BeamcCore.Lift.ssa.lift.Eff) (ins : beam.BeamInstr),
      sourceLabel.val < j.val → j.val < site.bytecode.val → FnLift.eff fin j = ok e →
      site.lifted.input.m.code.val[j.val]? = some ins → LiftCloseFields.terminatorOpcode ins.opcode = false →
      e.terminator = false)
    (inside : site.bytecode.val < stop.val)
    {destLabel : U32}
    (siteEdge : ∀ e, FnLift.eff fin site.bytecode = ok e →
      LiftEffectFields.fieldsOf e = LiftEffectFields.defaultFields ∧ ∃ k : Nat, e.edges.val[k]? = some destLabel)
    (named : LabelBlock fin destLabel dest)
    (destSized : LiftFrame.RegistersSized destState)
    (distinctParams : before.params.val.Nodup) (arity : before.params.val.length = arguments.val.length)
    (read : ((before.params.val.zip arguments.val).map fun (d, a) =>
        (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a)).mapM
        (fun (slot, value) => (value.read t.regs).map (slot, ·)) = some writes)
    (labelPc : site.context.offsets[label.val]? = some sLabel.point.pc)
    (nextPc : site.context.offsets[label.val + 1]? = some (sLabel.point.pc + 1))
    (labelCode : site.lifted.input.m.code.val[label.val]? = some instruction) (labelOp : instruction.opcode = 1#u16)
    (sourceFrame : sLabel = { s with point := sLabel.point }) (sourceMod : sLabel.point.modAtom = s.point.modAtom)
    (landing : ∀ (dense : U32) (final : ssa.SsaBlock),
      dense.val = LiftNumbering.reachableRank site.visited.val id.val → site.fn.blocks.val[dense.val]? = some final →
      tLanding.point = ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
        (final.instrs.val.length - original.instrs.val.length)⟩)
    (landingFrame : tLanding = { t with point := tLanding.point, regs := tLanding.regs })
    (landingRegs : tLanding.regs = writes.foldl (fun rs (slot, value) => rs.write slot value) t.regs) :
    PendingBlockLabel core sLabel tLanding := by
  have open' : site.state.cur ≠ none := by rw [site.active]; exact Option.some_ne_none _
  obtain ⟨_, _, _, _, _, sitePath, _, _, _, siteStarted, siteWalked, _, _⟩ := _root_.id site.emission
  have siteEntries : site.state.entry_state = site.lifted.start.entry_state :=
    (LiftEmissionEffects.emission_frame siteWalked).entries.trans
      ((LiftEmissionEffects.block_start_frame siteStarted).entries.trans
        (LiftEmissionEffects.function_emission_frame sitePath).entries)
  have siteStarts : site.state.bstart = site.lifted.start.bstart :=
    (LiftEmissionEffects.emission_frame siteWalked).starts.trans
      ((LiftEmissionEffects.block_start_frame siteStarted).starts.trans
        (LiftEmissionEffects.function_emission_frame sitePath).starts)
  have stack := entry_stack_of_edge site.lifted site.emission open' analysed
    (sameHandlers.trans (site.lifted.emitsIn_handler_effects site.emission)) (siteEntries.symm.trans sameEntries)
    (siteStarts.symm.trans sameStarts) recorded sourceStart sourceStop labelPlain continues inside siteEdge named
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, walked, _, _⟩ := _root_.id destEmission
  have entries : destState.entry_state = site.lifted.start.entry_state :=
    (LiftEmissionEffects.emission_frame walked).entries.trans
      ((LiftEmissionEffects.block_start_frame started).entries.trans
        (LiftEmissionEffects.function_emission_frame path).entries)
  have entryStack : destState.entry_state.val[dest.val]? = some (some site.state.hstack) := by
    rw [entries]; exact stack
  exact FramePlacement.edge_label site fits edge destEmission labelAt atLabel numbered fresh empty originalAt
    reached entryStack destSized distinctParams arity read labelPc nextPc labelCode labelOp sourceFrame sourceMod
    landing landingFrame landingRegs

end BeamcProofs.Sim.BeamToSsa.LiftHandlerEntry
