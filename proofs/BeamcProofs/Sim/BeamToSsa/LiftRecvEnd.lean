import BeamcProofs.Sim.BeamToSsa.LiftRecvSites
import BeamcProofs.Sim.BeamToSsa.LiftLinkedSites
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows

/-! G4 `receive`: the second piece of `loop_rec_end` (24). After its `recvNext` row the lifter
closes the block with `Jump L`, so the linked program has the `goto` right after that row. -/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.BeamToSsa.LiftRecv

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open LiftMixed

variable {World : Type}

open private message_dispatch_parts from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg

/-- A lowered `Jump` is the unconditional `goto`. -/
theorem termBlock_jump {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {dst : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {link : CoreToFullSsa.Link} {tail : LiftSsaExt.Block}
    (lowered : LiftSsaExt.termBlock f base entry (.Jump dst args) link = some tail) :
    ∃ edge, tail = .reference (.control (.condBr (.constant (.bool true)) edge edge)) := by
  cases h : CoreToFullSsa.edge f base entry dst args.val with
  | none => simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, h] at lowered
  | some edge =>
    simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, h] at lowered
    first | exact ⟨edge, lowered.symm⟩ | exact ⟨edge, lowered⟩

open private lowerReceiveJump jumpToLabel from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg in
open private terminate_fields from BeamcProofs.Sim.BeamToSsa.LiftLiteral in
/-- **The `goto` of `loop_rec_end` (24).** At a placed `loop_rec_end`, the linked program has the
lifter's `goto` one instruction after the target position (the `recvNext` row). -/
theorem recv_end_goto {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 24#u16)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    ∃ edge, program.fetch { t.point with pc := t.point.pc + 1 } =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) := by
  have dispatch0 := dispatch
  obtain ⟨body, rfl⟩ := message_dispatch_parts (kind := .receiveJump false) bytecode opcode dispatch
  replace body : lowerReceiveJump site.state site.lifted.input ins.args.deref site.bytecode false =
    ok (.Ok (), after) := body
  unfold lowerReceiveJump at body
  simp only [Bool.false_eq_true, ite_false] at body
  obtain ⟨ready, primRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨arg0, idx0, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨lab, labRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  replace body : jumpToLabel ready site.lifted.input lab site.bytecode none = ok (.Ok (), after) := body
  unfold jumpToLabel at body
  obtain ⟨⟨tgt, targs⟩, ready2, targeted, body⟩ := LiftLiteral.lift_continue_success body
  unfold LiftLiteral.checkedStep at targeted
  obtain ⟨st, _, targeted⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp targeted
  obtain ⟨-, hready2⟩ := Prod.mk.inj (Result.ok_injective targeted)
  obtain ⟨closed, closeRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  simp only at body
  obtain ⟨-, hclosed⟩ := Prod.mk.inj (Result.ok_injective body)
  rw [hclosed, ← hready2] at closeRun
  simp only [FnLift.prim0, ssa.lift.effect_primitive, bind_ok] at primRun
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields primRun
  rw [site.active] at emittedBlocks
  obtain ⟨original, instrs, found, updated, appended⟩ := emittedBlocks
  rw [site.prefixAt] at found
  obtain rfl := Option.some.inj found
  have readyActive : ready.cur = some site.current := by rw [emittedShape]; exact site.active
  have inside : site.current.val < ready.blocks.val.length := by
    rw [updated, List.length_set]; exact (List.getElem?_eq_some_iff.mp site.prefixAt).1
  obtain ⟨closedShape, closedBlocks⟩ := terminate_fields readyActive inside closeRun
  have nextAt : after.blocks.val[site.current.val]? =
      some { { site.prefixRow with instrs } with term := .Jump tgt targs } := by
    rw [closedBlocks, List.getElem?_set_self inside]
    have elem : ready.blocks.val[site.current.val]'inside = { site.prefixRow with instrs } := by
      have h : ready.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
        rw [updated]; simp [(List.getElem?_eq_some_iff.mp site.prefixAt).1]
      rw [List.getElem?_eq_getElem inside] at h
      exact Option.some.inj h
    rw [elem]
  have finished : after.cur = none := by rw [closedShape]
  -- the closed row is final
  obtain ⟨next, following, suffix⟩ :=
    site.lifted.emitsIn_terminator site.emission site.active stopAt within dispatch0 finished
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have afterInside : site.current.val < after.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp nextAt).1
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active dispatch0 finished
    afterInside following suffix bounded
  rw [nextAt, site.originalAt] at final
  have originalEq := Option.some.inj final
  -- the compacted row and its terminator
  obtain ⟨visited, _, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, row, header, _, rank, remapped, rowAt, _, _, rowTerm, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside0 := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have rowEq : row = site.row := by
    rw [denseEq, site.rowAt] at rowAt
    exact (Option.some.inj rowAt).symm
  subst rowEq
  have movedTerm := remapped.2.2.2
  rw [originalEq] at movedTerm
  obtain ⟨newId, _, newTerm⟩ := LiftEdges.remap_jump movedTerm
  obtain ⟨entry, tail, _, translated, fetched, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed
      (LiftSsaExt.module_function_at_of_callee unique site.linked) site.dense.val _ site.rowAt
  rw [rowTerm, newTerm] at translated
  obtain ⟨edge, rfl⟩ := termBlock_jump translated
  refine ⟨edge, ?_⟩
  -- the terminator sits one past the `recvNext` row
  have originalWidth : site.original.instrs.val.length = site.prefixRow.instrs.val.length + 1 := by
    rw [originalEq]
    simp [appended]
  have position : t.point.pc + 1 = CoreToFullSsa.blockPc site.fn site.base site.dense.val +
      site.row.instrs.val.length := by
    have lower := site.widthLower
    rw [site.targetPc, site.offsetEq]
    simp only
    omega
  rw [show ({ t.point with pc := t.point.pc + 1 } : Point) =
    ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base site.dense.val + site.row.instrs.val.length⟩ by
      rw [← position, site.targetPc]]
  exact fetched

/-- **The second piece of `loop_rec_end` (24): `jump L` against the lifter's `goto`.** Both sides
stand one piece into a placed `loop_rec_end` (`PendingPieces.recvEnd`). The `goto` comes from the
production emission (`recv_end_goto`); its landing at the label is the named edge premise
(`landing`), the single-edge form the edge-placement lemma will discharge. -/
theorem recv_end_jump_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} {s t : State World} {s0 t0 : Frame} (site : FramePlacement core s0 t0)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 24#u16) {label : beam.BeamArg} (arguments : ins.args.val = [label])
    {jumpTo : Nat} (jumpTarget : site.context.jumpTarget label = some jumpTo)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (sourceFrame : s.frame = { s0 with point := { s0.point with pc := s0.point.pc + 1 } })
    (targetFrame : t.frame = { t0 with point := { t0.point with pc := t0.point.pc + 1 } })
    (sourceAt : source.fetch s.frame.point = some (.reference (.jump jumpTo)))
    (landing : ∀ edge, program.fetch t.frame.point =
        some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) →
      ∃ writes landing count,
        edge.arguments.mapM (fun (slot, value) => (value.read t.frame.regs).map (slot, ·)) = some writes ∧
        LandingPrefixAt program ((t.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value)
          t.frame.regs)).atPc edge.target).frame landing count ∧
        (FrameSite core (s.atPc jumpTo).frame landing ∨ PendingBlockLabel core (s.atPc jumpTo).frame landing))
    (agreement : StatesAgree core program s t) :
    ContinuingSite runtime source program core s t := by
  obtain ⟨edge, fetched⟩ := recv_end_goto site projected unique fits bytecode opcode dispatch stopAt within
  have targetAt : program.fetch t.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) := by
    rw [targetFrame]
    exact fetched
  obtain ⟨writes, finish, count, read, path, destination⟩ := landing edge targetAt
  have pending : PendingPieces core s.frame t.frame :=
    .recvEnd site bytecode opcode arguments jumpTarget sourceFrame targetFrame
  refine .piece pending fun trace s' step => ?_
  obtain ⟨_, raw, _, next, ran, observed, span, agrees, _⟩ :=
    matched_jump_landing sourceAt targetAt read path destination agreement
  rw [ran] at step
  cases step
  exact ⟨raw, next, observed, .emitted span, agrees, trivial⟩

end BeamcProofs.Sim.BeamToSsa.LiftRecv
