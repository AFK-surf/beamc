import BeamcProofs.Sim.BeamToSsa.LiftEdgeProduction
import BeamcProofs.Sim.BeamToSsa.LiftJumpEdges

/-! Landings of the two other production edges into a block label: a source
`jump`, and the fall-through jump `lift_block` emits at the end of an open
block. Both take the destination's entry stack from the production handler
analysis. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftEdgeLandings

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open LiftHandlerAnalysis (Stack Recorded LabelBlock BlockDone)
open LiftEdgeProduction (edge_label_production)
open Spec FullMachine BeamcProofs.Opt.Extracted LiftMixed

/-- A source `jump` lands on its target's label. -/
theorem jump_label_production {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Spec.FullMachine.Frame}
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
    (isJump : siteIns.opcode = 61#u16) {a : beam.BeamArg} (targetArg : siteIns.args.val[0]? = some a)
    {destLabel : U32} (labelOf : ssa.lift.label_of a = ok destLabel)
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
    PendingBlockLabel core sLabel tLanding :=
  edge_label_production site fits edge destEmission labelAt atLabel numbered fresh empty originalAt reached width
    entered sourceStop inside siteRead (by rw [isJump]; decide)
    (fun _ _ run => LiftJumpEdges.jump_edges siteRead isJump run targetArg labelOf) (by rw [isJump]; decide)
    named destSized
    distinctParams arity read labelPc nextPc labelCode labelOp sourceFrame sourceMod landing landingFrame landingRegs

/-- At the end of an open block, the fall-through jump lands on the next
block's label. -/
theorem fallthrough_label_production {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Spec.FullMachine.Frame}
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
    (atEnd : site.bytecode.val = stop.val) (next : dest.val = site.block.val + 1)
    (room : site.block.val + 1 < site.state.bstart.val.length)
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
    LiftEdgeProduction.site_analysis site width entered sourceStop atEnd.le
  have atSite := LiftEdgeProduction.site_tables site.lifted site.emission
  have startSame : LiftMixed.analysisTables site.lifted.start = LiftMixed.analysisTables fin := atSite.symm.trans same
  have open' : site.state.cur ≠ none := by rw [site.active]; exact Option.some_ne_none _
  have starts : site.state.bstart = fin.bstart := congrArg (fun x => x.2.2.1) same
  have stack := LiftHandlerEntry.entry_stack_of_fallthrough site.lifted site.emission open' analysed
    (LiftEdgeProduction.handlers_tables startSame).symm (congrArg (fun x => x.2.2.2.2.2.1) startSame)
    (congrArg (fun x => x.2.2.1) startSame) recorded finStart finStop labelPlain continues atEnd
    (by rw [← starts]; exact room)
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, walked, _, _⟩ := _root_.id destEmission
  have entries : destState.entry_state = site.lifted.start.entry_state :=
    (LiftEmissionEffects.emission_frame walked).entries.trans
      ((LiftEmissionEffects.block_start_frame started).entries.trans
        (LiftEmissionEffects.function_emission_frame path).entries)
  have entryStack : destState.entry_state.val[dest.val]? = some (some site.state.hstack) := by
    rw [entries, next]; exact stack
  exact FramePlacement.edge_label site fits edge destEmission labelAt atLabel numbered fresh empty originalAt
    reached entryStack destSized distinctParams arity read labelPc nextPc labelCode labelOp sourceFrame sourceMod
    landing landingFrame landingRegs

end BeamcProofs.Sim.BeamToSsa.LiftEdgeLandings
