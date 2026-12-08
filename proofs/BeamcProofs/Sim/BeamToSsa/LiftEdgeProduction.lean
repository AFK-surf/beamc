import BeamcProofs.Sim.BeamToSsa.LiftHandlerEntry
import BeamcProofs.Sim.BeamToSsa.LiftBoundsFields
import BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames
import BeamcProofs.Sim.BeamToSsa.LiftAnalysisGrowth

/-! Edge landings with the production handler analysis.

`edge_label_analysed` takes an analysed state with the site's tables. Here it
is the output of the production `handler_analysis` recorded in the linked
lift: the phases before it leave the entry table empty, liveness and the
`lift_all` prefix keep its tables up to the schedule start
(`LinkedLift.startTables`), and emission keeps them up to the site. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftEdgeProduction

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open LiftHandlerAnalysis (Stack Recorded LabelBlock BlockDone)
open LiftHandlerEntry (Plain)
open LiftMixed (analysisTables)

theorem eff_tables {s t : FnLift} (same : analysisTables s = analysisTables t) (j : Usize) :
    FnLift.eff s j = FnLift.eff t j := by
  have start : s.fi.start = t.fi.start := congrArg (fun x => x.1) same
  have effs : s.effs = t.effs := congrArg (fun x => x.2.1) same
  unfold FnLift.eff
  rw [start, effs]

theorem handlers_tables {s t : FnLift} (same : analysisTables s = analysisTables t) :
    LiftLiteral.HandlerEffects s = LiftLiteral.HandlerEffects t := by
  have start : s.fi.start = t.fi.start := congrArg (fun x => x.1) same
  have effs : s.effs = t.effs := congrArg (fun x => x.2.1) same
  unfold LiftLiteral.HandlerEffects
  rw [start, effs]

/-- The production analysis behind a linked lift: it walked every block with a
recorded entry stack, and its tables are the schedule start's. -/
theorem prepared_analysis {core : ssa.SsaProgram} {f : ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    (width : lifted.start.bstart.val.length ≤ U32.max) :
    ∃ fin : FnLift, (∀ b st0, Recorded fin b st0 → BlockDone fin b) ∧
      analysisTables fin = analysisTables lifted.start := by
  obtain ⟨info, labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, effectsRun, pruneRun,
    handlerRun, liveRun⟩ := lifted.prepared
  have splitEntries : split.entry_state = (alloc.vec.Vec.new _ : alloc.vec.Vec (Option Stack)) := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutShape := LiftEmissionGrowth.Worker.compute_layout_shape split lifted.input _ layoutRun
  have effectsShape : effects = { layout with effs := effects.effs } := by
    unfold FnLift.compute_effects at effectsRun
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp effectsRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have pruneShape := LiftPreparedFrames.guard_pruning_frame pruneRun
  have fresh : pruned.entry_state.val = [] := by
    rw [pruneShape, effectsShape, layoutShape, splitEntries]
    rfl
  have liveShape : lifted.ready = { handlers with live := lifted.ready.live } := by
    unfold FnLift.liveness at liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← Result.ok_injective run]
  have readyTables : analysisTables lifted.ready = analysisTables handlers := by
    rw [liveShape]
    rfl
  have startTables := lifted.startTables.trans readyTables
  have bounds := LiftBoundsFields.analysis_bounds handlerRun
  have starts : lifted.start.bstart = pruned.bstart :=
    (congrArg (fun x => x.2.2.1) startTables).trans (congrArg (fun x => x.1) bounds)
  obtain ⟨_, analysed⟩ := LiftHandlerAnalysis.analysis_facts fresh (by rw [← starts]; exact width) handlerRun
  exact ⟨handlers, analysed, startTables.symm⟩

/-- An emission cursor has the schedule start's analysis tables. -/
theorem site_tables {core : ssa.SsaProgram} {f : ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    {block index : Usize} {state : FnLift} (emission : lifted.emitsIn block index state) :
    analysisTables state = analysisTables lifted.start := by
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, steps, _, _⟩ := emission
  have stepsEff := LiftEmissionEffects.emission_steps_effect_table steps
  have startEff := LiftLiteral.block_start_effect_table started
  have pathEff := LiftEmissionEffects.function_emission_effect_table path
  have bounds := (LiftBoundsFields.emission_bounds steps).trans
    ((LiftBoundsFields.block_start_bounds started).trans (LiftBoundsFields.function_bounds path))
  have entries := (LiftEmissionEffects.emission_frame steps).entries.trans
    ((LiftEmissionEffects.block_start_frame started).entries.trans
      (LiftEmissionEffects.function_emission_frame path).entries)
  change state.fi.start = start.1.fi.start ∧ state.effs = start.1.effs at stepsEff
  change (state.bstart, state.bend, state.label_block) =
    (lifted.start.bstart, lifted.start.bend, lifted.start.label_block) at bounds
  change state.entry_state = lifted.start.entry_state at entries
  obtain ⟨starts, ends, labels⟩ : state.bstart = lifted.start.bstart ∧ state.bend = lifted.start.bend ∧
      state.label_block = lifted.start.label_block := by
    simp only [Prod.mk.injEq] at bounds
    exact bounds
  unfold analysisTables
  rw [stepsEff.1.trans (startEff.1.trans pathEff.1), stepsEff.2.trans (startEff.2.trans pathEff.2),
    starts, ends, labels, entries]

theorem plain_tables {s t : FnLift} (same : analysisTables s = analysisTables t) {j : Usize} (plain : Plain s j) :
    Plain t j := by
  obtain ⟨e, read, fields, term⟩ := plain
  exact ⟨e, (eff_tables same j).symm.trans read, fields, term⟩

theorem label_tables {s t : FnLift} (same : analysisTables s = analysisTables t) {label : U32} {target : Usize}
    (named : LabelBlock s label target) : LabelBlock t label target := by
  have labels : s.label_block = t.label_block := congrArg (fun x => x.2.2.2.2.1) same
  obtain ⟨number, at', valid, eq⟩ := named
  exact ⟨number, by rw [← labels]; exact at', valid, eq⟩

open Spec FullMachine BeamcProofs.Opt.Extracted LiftMixed in
/-- `FramePlacement.edge_label` with the destination's entry stack taken from
the production handler analysis of the site's linked lift. The remaining
premises are read at the site's cursor: the block table fits the worklist
indices, the source block was reached by the analysis, its label instruction
sets no handler, the analysed effects before the site end the block exactly
when their opcodes do, and the site's effect names the destination's label. -/
theorem edge_label_production {core : ssa.SsaProgram} {s t : Spec.FullMachine.Frame}
    (site : FramePlacement core s t)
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
    (width : site.state.bstart.val.length ≤ U32.max)
    {st0 : Stack} {sourceLabel stop : Usize} (entered : Recorded site.state site.block.val st0)
    (sourceStart : site.state.bstart.val[site.block.val]? = some sourceLabel)
    (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (labelPlain : Plain site.state sourceLabel)
    (continues : ∀ (j : Usize) (e : BeamcCore.Lift.ssa.lift.Eff) (ins : beam.BeamInstr),
      sourceLabel.val < j.val → j.val < site.bytecode.val → FnLift.eff site.state j = ok e →
      site.lifted.input.m.code.val[j.val]? = some ins → LiftCloseFields.terminatorOpcode ins.opcode = false →
      e.terminator = false)
    (inside : site.bytecode.val < stop.val)
    {e : BeamcCore.Lift.ssa.lift.Eff} (effectAt : FnLift.eff site.state site.bytecode = ok e)
    (fields : LiftEffectFields.fieldsOf e = LiftEffectFields.defaultFields)
    {k : Nat} {destLabel : U32} (edgeAt : e.edges.val[k]? = some destLabel)
    (named : LabelBlock site.state destLabel dest)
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
  have atSite := site_tables site.lifted site.emission
  have siteStarts : site.state.bstart = site.lifted.start.bstart := congrArg (fun x => x.2.2.1) atSite
  obtain ⟨fin, analysed, finTables⟩ := prepared_analysis site.lifted (by rw [← siteStarts]; exact width)
  have same : analysisTables site.state = analysisTables fin := atSite.trans finTables.symm
  have entries : site.state.entry_state = fin.entry_state := congrArg (fun x => x.2.2.2.2.2) same
  have starts : site.state.bstart = fin.bstart := congrArg (fun x => x.2.2.1) same
  have ends : site.state.bend = fin.bend := congrArg (fun x => x.2.2.2.1) same
  refine LiftHandlerEntry.edge_label_analysed site fits edge destEmission labelAt atLabel numbered fresh empty
    originalAt reached analysed (handlers_tables same).symm entries starts
    (by unfold Recorded; rw [← entries]; exact entered) (by rw [← starts]; exact sourceStart)
    (by rw [← ends]; exact sourceStop) (plain_tables same labelPlain)
    (fun j e' ins lo hi read' => continues j e' ins lo hi ((eff_tables same j).trans read')) inside
    ((eff_tables same _).symm.trans effectAt) fields edgeAt (label_tables same named) destSized distinctParams
    arity read labelPc nextPc labelCode labelOp sourceFrame sourceMod landing landingFrame landingRegs

end BeamcProofs.Sim.BeamToSsa.LiftEdgeProduction
