import BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis

/-! The analysed entry stack at an edge's destination.

Within a block whose instructions before a site set no handler, the site's
emission stack is the block's analysed entry stack. The analysis walked the
block from that stack, so it recorded the same stack at every block the
site's effect names. `edge_label_analysed` uses this to discharge the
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

/-- An instruction that sets no handler in one state sets none in a state
with the same handler columns. -/
theorem stepStack_handlers {base fin : FnLift}
    (same : LiftLiteral.HandlerEffects fin = LiftLiteral.HandlerEffects base) {stack : Stack} {j : Usize}
    (plain : Plain fin j) : LiftHandlerStack.stepStack base stack j = stack := by
  obtain ⟨e, read, fields, _⟩ := plain
  obtain ⟨prior, readPrior, push, pop, trim⟩ := LiftLiteral.handler_effect_read_before same read
  have priorFields : LiftEffectFields.fieldsOf prior = LiftEffectFields.defaultFields := by
    unfold LiftEffectFields.fieldsOf at fields ⊢
    rw [push, pop, trim]
    exact fields
  exact LiftStackFields.appliedStack_of readPrior (LiftHandlerStack.apply_stack_default priorFields)

/-- Over instructions that set no handler, the emission walk is the analysis
walk, and both keep the stack. -/
theorem walk_to_analysis {base fin : FnLift}
    (sameHandlers : LiftLiteral.HandlerEffects fin = LiftLiteral.HandlerEffects base)
    {stop : Usize} {st0 : Stack} {first : Usize} {start : Stack × Usize} {h : Stack} {index : Usize}
    (init : AnalysisWalk fin stop (st0, first) start)
    (walk : LiftHandlerStack.StackWalk base start (h, index))
    (plain : ∀ j : Usize, start.2.val ≤ j.val → j.val < index.val → Plain fin j)
    (inside : index.val ≤ stop.val) :
    AnalysisWalk fin stop (st0, first) (h, index) ∧ h = start.1 := by
  revert plain inside
  generalize hc : (h, index) = c at walk
  induction walk generalizing h index with
  | refl =>
    intro _ _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    exact ⟨init, rfl⟩
  | @step st i next prior width ih =>
    intro plain inside
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    have low : start.2.val ≤ i.val := walk_index_le prior
    obtain ⟨walked, rfl⟩ := ih rfl (fun j lo hi => plain j lo (by omega)) (by omega)
    have plainI := plain i low (by omega)
    obtain ⟨e, read, fields, term⟩ := plainI
    rw [stepStack_handlers sameHandlers ⟨e, read, fields, term⟩]
    have lt : i < stop := by scalar_tac
    exact ⟨.step walked lt read (LiftHandlerStack.apply_stack_default fields) term width, rfl⟩

/-- At an emission cursor whose block sets no handler before it, the stack
recorded by the analysis at every block the cursor's effect names is the
cursor's stack. The analysed state `fin` has the schedule start's handler
columns, block starts and entry table. -/
theorem entry_stack_of_edge {core : ssa.SsaProgram} {f : ssa.SsaFunction}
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
    (plain : ∀ j : Usize, label.val ≤ j.val → j.val < index.val → Plain fin j)
    (inside : index.val < stop.val)
    {e : BeamcCore.Lift.ssa.lift.Eff} (read : FnLift.eff fin index = ok e)
    (fields : LiftEffectFields.fieldsOf e = LiftEffectFields.defaultFields)
    {k : Nat} {label' : U32} {target : Usize} (edgeAt : e.edges.val[k]? = some label')
    (named : LabelBlock fin label' target) :
    lifted.start.entry_state.val[target.val]? = some (some state.hstack) := by
  have entered : lifted.start.entry_state.val[block.val]? = some (some st0) := by
    rw [sameEntries]; exact recorded
  have labelAt : lifted.start.bstart.val[block.val]? = some label := by rw [sameStarts]; exact finStart
  obtain ⟨blockIn, start, _, _, startIdx, entry, walk⟩ := LiftHandlerStack.emission_stack lifted emission open'
  have startH : start.1.hstack = st0 := entry st0 entered
  have startI : start.2.val = label.val + 1 := startIdx label labelAt
  rw [startH] at walk
  obtain ⟨_, done⟩ := analysed _ _ recorded
  have reach := walk_index_le walk
  change start.2.val ≤ index.val at reach
  obtain ⟨eLabel, readLabel, fieldsLabel, termLabel⟩ := plain label (le_refl _) (by omega)
  have labelLt : label < stop := by scalar_tac
  have first : AnalysisWalk fin stop (st0, label) (st0, start.2) :=
    .step (.refl _) labelLt readLabel (LiftHandlerStack.apply_stack_default fieldsLabel) termLabel startI
  obtain ⟨walked, same⟩ := walk_to_analysis sameHandlers first walk
    (fun j lo hi => plain j (by change start.2.val ≤ j.val at lo; omega) hi) inside.le
  change state.hstack = st0 at same
  have edges := done st0 label stop recorded finStart finStop state.hstack index walked inside
  rw [same] at edges
  have target' := edges e st0 read (LiftHandlerStack.apply_stack_default fields) k label' target edgeAt named
  unfold Recorded at target'
  rw [← sameEntries] at target'
  rw [same]
  exact target'

open Spec FullMachine BeamcProofs.Opt.Extracted LiftMixed in
/-- `FramePlacement.edge_label` with the destination's entry stack taken from
the handler analysis. The site's block sets no handler before the site, the
site's effect names the destination's label, and the analysed state `fin`
has the site's handler columns, block starts and entry table. -/
theorem edge_label_analysed {core : ssa.SsaProgram} {s t : Spec.FullMachine.Frame} (site : FramePlacement core s t)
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
    (plain : ∀ j : Usize, sourceLabel.val ≤ j.val → j.val < site.bytecode.val → Plain fin j)
    (inside : site.bytecode.val < stop.val)
    {e : BeamcCore.Lift.ssa.lift.Eff} (effectAt : FnLift.eff fin site.bytecode = ok e)
    (fields : LiftEffectFields.fieldsOf e = LiftEffectFields.defaultFields)
    {k : Nat} {destLabel : U32} (edgeAt : e.edges.val[k]? = some destLabel)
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
    (siteStarts.symm.trans sameStarts) recorded sourceStart sourceStop plain inside effectAt fields edgeAt named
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
