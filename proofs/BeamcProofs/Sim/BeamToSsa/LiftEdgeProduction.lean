import BeamcProofs.Sim.BeamToSsa.LiftHandlerEntry
import BeamcProofs.Sim.BeamToSsa.LiftHandlerTops
import BeamcProofs.Sim.BeamToSsa.LiftBoundsFields
import BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames
import BeamcProofs.Sim.BeamToSsa.LiftAnalysisGrowth
import BeamcProofs.Sim.BeamToSsa.LiftPruneTerms
import BeamcProofs.Sim.BeamToSsa.LiftPruneEdges
import BeamcProofs.Sim.BeamToSsa.LiftPruneGood
import BeamcProofs.Sim.BeamToSsa.LiftBifFields
import BeamcProofs.Sim.BeamToSsa.LiftSplitLabels
import BeamcProofs.Sim.BeamToSsa.LiftEffectTable
import BeamcProofs.Sim.BeamToSsa.LiftTerminatorFields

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

theorem eff_mem {s : FnLift} {j : Usize} {e : BeamcCore.Lift.ssa.lift.Eff} (read : FnLift.eff s j = ok e) :
    e ∈ s.effs.val := by
  unfold FnLift.eff at read
  obtain ⟨_, _, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨inside, found⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  rw [found]
  exact List.getElem_mem inside

theorem handlers_tables {s t : FnLift} (same : analysisTables s = analysisTables t) :
    LiftLiteral.HandlerEffects s = LiftLiteral.HandlerEffects t := by
  have start : s.fi.start = t.fi.start := congrArg (fun x => x.1) same
  have effs : s.effs = t.effs := congrArg (fun x => x.2.1) same
  unfold LiftLiteral.HandlerEffects
  rw [start, effs]

/-- How an analysed effect row relates to `effect_of`: pruning and the
analysis keep its terminator flag, handler fields and operand type, and its
edges unless pruning marked it `bif_total`, which it does only to rows with
an operand type. -/
def RowOf (layout : FnLift) (input : LiftInput) (j : Usize) (e : BeamcCore.Lift.ssa.lift.Eff) : Prop :=
  ∃ e0 : BeamcCore.Lift.ssa.lift.Eff, FnLift.effect_of layout input j = ok (.Ok e0) ∧
    e.terminator = e0.terminator ∧ e.push = e0.push ∧ e.pop = e0.pop ∧ e.trim = e0.trim ∧
    (e.bif_total = false → e.edges = e0.edges) ∧ e.bif_type = e0.bif_type ∧
    (e.bif_type = none → e.bif_total = false)

/-- The production analysis behind a linked lift: it walked every block with a
recorded entry stack, its tables are the schedule start's, and each of its
effect rows has the terminator flag and handler fields of `effect_of` on the
state effects were computed from. -/
theorem prepared_analysis {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    (width : lifted.start.bstart.val.length ≤ U32.max) :
    ∃ (fin layout : FnLift), (∀ b st0, Recorded fin b st0 → BlockDone fin b) ∧
      LiftHandlerAnalysis.TopsSound fin ∧
      analysisTables fin = analysisTables lifted.start ∧
      LiftSplitLabels.AtLabels lifted.input.m.code fin.bstart ∧
      ∀ j e, FnLift.eff fin j = ok e → RowOf layout lifted.input j e := by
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
  obtain ⟨handlersShape, analysed⟩ :=
    LiftHandlerAnalysis.analysis_facts fresh (by rw [← starts]; exact width) handlerRun
  have splitEffs : split.effs.val = [] := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutEffs : layout.effs.val = [] := by rw [layoutShape]; exact splitEffs
  have labels : LiftSplitLabels.AtLabels lifted.input.m.code handlers.bstart := by
    have analysedStarts : handlers.bstart = pruned.bstart := congrArg (fun x => x.1) bounds
    have finStarts : handlers.bstart = split.bstart := by
      rw [analysedStarts, pruneShape, effectsShape, layoutShape]
    rw [finStarts]
    exact LiftSplitLabels.split_labels rfl splitRun
  refine ⟨handlers, layout, analysed,
    LiftHandlerAnalysis.analysis_tops LiftHandlerAnalysis.trimHandlerFree fresh (by rw [← starts]; exact width) handlerRun,
    startTables.symm, labels, fun j e read => ?_⟩
  have prunedRead : FnLift.eff pruned j = ok e := by
    rw [handlersShape] at read
    exact read
  obtain ⟨e1, read1, column⟩ := LiftPreparedFrames.term_read_before
    (LiftPreparedFrames.guard_pruning_terms pruneRun) prunedRead
  have term : e1.terminator = e.terminator := congrArg Prod.fst column
  obtain ⟨e2, read2, push, pop, trim⟩ := LiftLiteral.handler_effect_read_before
    (LiftLiteral.guard_pruning_handler_effects pruneRun) prunedRead
  obtain rfl := Result.ok_injective (read1.symm.trans read2)
  refine ⟨e1, LiftEffectTable.computed_row layoutEffs effectsRun read1, term.symm, push.symm, pop.symm, trim.symm,
    fun unmarked => ?_, ?_, ?_⟩
  obtain ⟨e3, read3, edges⟩ := LiftPreparedFrames.guard_pruning_edges pruneRun prunedRead unmarked
  obtain rfl := Result.ok_injective (read1.symm.trans read3)
  exact edges.symm
  · exact (congrArg Prod.snd column).symm
  · exact LiftPreparedFrames.guard_pruning_good pruneRun
      (fun r member _ => LiftEffectTable.computed_unmarked layoutEffs effectsRun r member) e (eff_mem prunedRead)

/-- An emission cursor has the schedule start's analysis tables. -/
theorem site_tables {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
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
  change (state.bstart, state.bend, state.label_block, state.lit_base) =
    (lifted.start.bstart, lifted.start.bend, lifted.start.label_block, lifted.start.lit_base) at bounds
  change state.entry_state = lifted.start.entry_state at entries
  have lays : state.lay = lifted.start.lay := (LiftEmissionEffects.emission_frame steps).lay.trans
    ((LiftEmissionEffects.block_start_frame started).lay.trans (LiftEmissionEffects.function_emission_frame path).lay)
  obtain ⟨starts, ends, labels⟩ : state.bstart = lifted.start.bstart ∧ state.bend = lifted.start.bend ∧
      state.label_block = lifted.start.label_block := by
    simp only [Prod.mk.injEq] at bounds
    exact ⟨bounds.1, bounds.2.1, bounds.2.2.1⟩
  unfold analysisTables
  rw [stepsEff.1.trans (startEff.1.trans pathEff.1), stepsEff.2.trans (startEff.2.trans pathEff.2),
    starts, ends, labels, entries, lays]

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
/-- What the production analysis gives at a site of an open block: the
analysed state and its rows, the source block's recorded entry and bounds, a
label instruction with a plain effect at the block start, and no analysed
terminator before the site. -/
theorem site_analysis {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Spec.FullMachine.Frame} (site : FramePlacement core s t)
    (width : site.state.bstart.val.length ≤ U32.max)
    {st0 : Stack} {stop : Usize} (entered : Recorded site.state site.block.val st0)
    (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val ≤ stop.val) :
    ∃ (fin layout : FnLift) (sourceLabel : Usize),
      (∀ b st0, Recorded fin b st0 → BlockDone fin b) ∧ analysisTables site.state = analysisTables fin ∧
      (∀ j e, FnLift.eff fin j = ok e → RowOf layout site.lifted.input j e) ∧
      Recorded fin site.block.val st0 ∧ fin.bstart.val[site.block.val]? = some sourceLabel ∧
      fin.bend.val[site.block.val]? = some stop ∧ Plain fin sourceLabel ∧
      ∀ (j : Usize) (e' : BeamcCore.Lift.ssa.lift.Eff) (ins : beam.BeamInstr),
        sourceLabel.val < j.val → j.val < site.bytecode.val → FnLift.eff fin j = ok e' →
        site.lifted.input.m.code.val[j.val]? = some ins → LiftCloseFields.terminatorOpcode ins.opcode = false →
        e'.terminator = false := by
  have atSite := site_tables site.lifted site.emission
  have siteStarts : site.state.bstart = site.lifted.start.bstart := congrArg (fun x => x.2.2.1) atSite
  obtain ⟨fin, layout, analysed, _, finTables, labels, rows⟩ :=
    prepared_analysis site.lifted (by rw [← siteStarts]; exact width)
  have same : analysisTables site.state = analysisTables fin := atSite.trans finTables.symm
  have entries : site.state.entry_state = fin.entry_state := congrArg (fun x => x.2.2.2.2.2.1) same
  have starts : site.state.bstart = fin.bstart := congrArg (fun x => x.2.2.1) same
  have ends : site.state.bend = fin.bend := congrArg (fun x => x.2.2.2.1) same
  have recorded : Recorded fin site.block.val st0 := by unfold Recorded; rw [← entries]; exact entered
  -- The site's block starts at its label, a label instruction.
  obtain ⟨_, blockIn, _, blockStart, _, path, _, _, _, started, steps, _, _⟩ := _root_.id site.emission
  obtain ⟨_, sourceLabel, _, _, _, labelAt', _, _, _⟩ := LiftMixed.block_start_shape started
  have siteBlockStarts : site.state.bstart = blockIn.bstart :=
    (LiftEmissionEffects.emission_frame steps).starts.trans (LiftEmissionEffects.block_start_frame started).starts
  have sourceStart : site.state.bstart.val[site.block.val]? = some sourceLabel := by
    rw [siteBlockStarts]; exact labelAt'
  have finStart : fin.bstart.val[site.block.val]? = some sourceLabel := by rw [← starts]; exact sourceStart
  obtain ⟨labelIns, labelRead, isLabel⟩ := labels sourceLabel (List.mem_of_getElem? finStart)
  have labelOther : LiftEffectFields.handlerOpcode labelIns.opcode = false := by
    rw [isLabel]; unfold beam.opcodes.OP_LABEL; decide
  have labelGoes : LiftCloseFields.terminatorOpcode labelIns.opcode = false := by
    rw [isLabel]; unfold beam.opcodes.OP_LABEL; decide
  have finStop : fin.bend.val[site.block.val]? = some stop := by rw [← ends]; exact sourceStop
  -- The emission walk starts after the label, so the label is inside the block.
  have open' : site.state.cur ≠ none := by rw [site.active]; exact Option.some_ne_none _
  obtain ⟨_, start, _, _, startIdx, _, walk⟩ := LiftHandlerStack.emission_stack site.lifted site.emission open'
  have startI : start.2.val = sourceLabel.val + 1 :=
    startIdx sourceLabel (by rw [← siteStarts]; exact sourceStart)
  have reach := LiftHandlerEntry.walk_index_le walk
  change start.2.val ≤ site.bytecode.val at reach
  -- The analysis read the label's effect: it is `effect_of` of a label.
  obtain ⟨_, done⟩ := analysed _ _ recorded
  obtain ⟨eLabel, _, readLabel, _⟩ := ((done st0 sourceLabel stop recorded finStart finStop).1 st0 sourceLabel (.refl _)
    (by scalar_tac)).1
  obtain ⟨e0, effectRun, term, push, pop, trim, _⟩ := rows sourceLabel eLabel readLabel
  have labelIndexed := LiftRegisters.indexed_of_getElem? _ _ _ labelRead
  have handlerDefault := LiftEffectFields.Worker.effect_of layout site.lifted.input sourceLabel labelIndexed
    labelOther _ effectRun
  have termDefault := LiftTerminatorFields.Worker.effect_of layout site.lifted.input sourceLabel labelIndexed
    labelGoes _ effectRun
  have labelPlain : Plain fin sourceLabel := by
    refine ⟨eLabel, readLabel, ?_, ?_⟩
    · simp only [LiftEffectFields.resultFields, LiftEffectFields.fieldsOf, LiftEffectFields.defaultFields] at handlerDefault
      unfold LiftEffectFields.fieldsOf LiftEffectFields.defaultFields
      rw [push, pop, trim]
      exact handlerDefault
    · simp only [LiftTerminatorFields.resultFields, LiftTerminatorFields.fieldsOf,
        LiftTerminatorFields.defaultFields] at termDefault
      rw [term]
      exact termDefault
  -- Each instruction before the site that does not end the block has an
  -- analysed effect that does not either.
  have continues : ∀ (j : Usize) (e' : BeamcCore.Lift.ssa.lift.Eff) (ins : beam.BeamInstr),
      sourceLabel.val < j.val → j.val < site.bytecode.val → FnLift.eff fin j = ok e' →
      site.lifted.input.m.code.val[j.val]? = some ins → LiftCloseFields.terminatorOpcode ins.opcode = false →
      e'.terminator = false := by
    intro j e' ins _ _ read' atIndex goes
    obtain ⟨e1, run1, term1, _, _, _, _⟩ := rows j e' read'
    have flag := LiftTerminatorFields.Worker.effect_of layout site.lifted.input j
      (LiftRegisters.indexed_of_getElem? _ _ _ atIndex) goes _ run1
    simp only [LiftTerminatorFields.resultFields, LiftTerminatorFields.fieldsOf,
      LiftTerminatorFields.defaultFields] at flag
    rw [term1]
    exact flag
  exact ⟨fin, layout, sourceLabel, analysed, same, rows, recorded, finStart, finStop, labelPlain, continues⟩

open Spec FullMachine BeamcProofs.Opt.Extracted LiftMixed in
/-- At a placement, every row of every recorded entry stack names a label whose block records the
stack up to that row (`LiftHandlerAnalysis.analysis_tops`, under `TRIM-HANDLER-FREE`). -/
theorem site_tops {core : ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Spec.FullMachine.Frame} (site : FramePlacement core s t)
    (width : site.state.bstart.val.length ≤ U32.max) : LiftHandlerAnalysis.TopsSound site.state := by
  have atSite := site_tables site.lifted site.emission
  have siteStarts : site.state.bstart = site.lifted.start.bstart := congrArg (fun x => x.2.2.1) atSite
  obtain ⟨fin, _, _, tops, finTables, _⟩ := prepared_analysis site.lifted (by rw [← siteStarts]; exact width)
  have same : analysisTables site.state = analysisTables fin := atSite.trans finTables.symm
  exact tops.tables (congrArg (fun x => x.2.2.2.2.2.1) same) (congrArg (fun x => x.2.2.2.2.1) same)


open Spec FullMachine BeamcProofs.Opt.Extracted LiftMixed in
/-- **The top handler row's label block records the placement's whole stack** (under
`TRIM-HANDLER-FREE`): the analysis recorded it at the row's push, and the walk to the placement
only pushed and popped rows above it. -/
theorem handler_top_entry {core : ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Spec.FullMachine.Frame} (site : FramePlacement core s t)
    (width : site.state.bstart.val.length ≤ U32.max)
    {st0 : Stack} (entered : Recorded site.state site.block.val st0)
    {stop : Usize} (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {row : U32 × U32 × Bool} (top : site.state.hstack.val.getLast? = some row)
    {dest : Usize} (named : LabelBlock site.state row.2.1 dest) :
    site.lifted.start.entry_state.val[dest.val]? = some (some site.state.hstack) := by
  obtain ⟨fin, _, _, analysed, same, _, recorded, finStart, finStop, labelPlain, continues⟩ :=
    site_analysis site width entered sourceStop inside.le
  have entries : site.state.entry_state = fin.entry_state := congrArg (fun x => x.2.2.2.2.2.1) same
  have starts : site.state.bstart = fin.bstart := congrArg (fun x => x.2.2.1) same
  have labels : site.state.label_block = fin.label_block := congrArg (fun x => x.2.2.2.2.1) same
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
  obtain ⟨walked, done⟩ := LiftHandlerEntry.site_walked site.lifted site.emission open' analysed
    ((handlers_tables same).symm.trans (site.lifted.emitsIn_handler_effects site.emission))
    (siteEntries.symm.trans entries) (siteStarts.symm.trans starts) recorded finStart finStop labelPlain continues
    inside
  have finTops : LiftHandlerAnalysis.TopsSound fin := (site_tops site width).tables entries.symm labels.symm
  have walkTops := LiftHandlerAnalysis.walk_tops LiftHandlerAnalysis.trimHandlerFree (finTops _ _ recorded) done walked
  have atDest := walkTops.top top (label_tables same named)
  unfold Recorded at atDest
  rw [← siteEntries, entries]
  exact atDest

open Spec FullMachine BeamcProofs.Opt.Extracted LiftMixed in
/-- `FramePlacement.edge_label` with the destination's entry stack taken from
the production handler analysis of the site's linked lift. The remaining
premises are read at the site's cursor: the block table fits the worklist
indices, the source block was reached by the analysis, its label instruction
has an opcode that sets no handler and does not end the block, the site's
opcode sets no handler and records no operand type, and every `effect_of` at
the site names the destination's label. -/
theorem edge_label_production {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Spec.FullMachine.Frame}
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
    {st0 : Stack} {stop : Usize} (entered : Recorded site.state site.block.val st0)
    (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {siteIns : beam.BeamInstr} (siteRead : site.lifted.input.m.code.val[site.bytecode.val]? = some siteIns)
    (siteOther : LiftEffectFields.handlerOpcode siteIns.opcode = false)
    {destLabel : U32}
    (listed : ∀ (s : FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      FnLift.effect_of s site.lifted.input site.bytecode = ok (.Ok e0) → destLabel ∈ e0.edges.val)
    (siteBif : LiftBifFields.bifOpcode siteIns.opcode = false)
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
  obtain ⟨fin, layout, sourceLabel, analysed, same, rows, recorded, finStart, finStop, labelPlain, continues⟩ :=
    site_analysis site width entered sourceStop inside.le
  have entries : site.state.entry_state = fin.entry_state := congrArg (fun x => x.2.2.2.2.2.1) same
  have starts : site.state.bstart = fin.bstart := congrArg (fun x => x.2.2.1) same
  -- The site's analysed effect is `effect_of`'s, which names the destination.
  have siteEdge : ∀ e', FnLift.eff fin site.bytecode = ok e' →
      LiftEffectFields.fieldsOf e' = LiftEffectFields.defaultFields ∧ ∃ k : Nat, e'.edges.val[k]? = some destLabel := by
    intro e' read'
    obtain ⟨e0, run0, _, push0, pop0, trim0, kept, bifType, good⟩ := rows site.bytecode e' read'
    have siteIndexed := LiftRegisters.indexed_of_getElem? _ _ _ siteRead
    have defaults := LiftEffectFields.Worker.effect_of layout site.lifted.input site.bytecode
      siteIndexed siteOther _ run0
    have bifFields := LiftBifFields.Worker.effect_of layout site.lifted.input site.bytecode siteIndexed siteBif _ run0
    simp only [LiftBifFields.resultFields, LiftBifFields.fieldsOf, LiftBifFields.defaultFields,
      Prod.mk.injEq] at bifFields
    simp only [LiftEffectFields.resultFields, LiftEffectFields.fieldsOf, LiftEffectFields.defaultFields] at defaults
    refine ⟨?_, ?_⟩
    · unfold LiftEffectFields.fieldsOf LiftEffectFields.defaultFields
      rw [push0, pop0, trim0]
      exact defaults
    · have edges := kept (good (bifType.trans bifFields.1))
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (listed layout e0 run0)
      exact ⟨k, by rw [edges]; exact hk⟩
  exact LiftHandlerEntry.edge_label_analysed site fits edge destEmission labelAt atLabel numbered fresh empty
    originalAt reached analysed (handlers_tables same).symm entries starts recorded finStart finStop labelPlain
    continues inside siteEdge (label_tables same named) destSized
    distinctParams arity read labelPc nextPc labelCode labelOp sourceFrame sourceMod landing landingFrame landingRegs

end BeamcProofs.Sim.BeamToSsa.LiftEdgeProduction
