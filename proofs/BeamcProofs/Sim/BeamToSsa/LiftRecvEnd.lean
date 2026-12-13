import BeamcProofs.Sim.BeamToSsa.LiftRecvSites
import BeamcProofs.Sim.BeamToSsa.LiftLinkedSites
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows
import BeamcProofs.Sim.BeamToSsa.LiftMixed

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

/-- A lowered `Branch` is the conditional `goto` on its operand. -/
theorem termBlock_branch {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {cond : ssa.ValId}
    {yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId} {link : CoreToFullSsa.Link} {tail : LiftSsaExt.Block}
    (lowered : LiftSsaExt.termBlock f base entry (.Branch cond yes ys no ns) link = some tail) :
    ∃ y n, tail = .reference (.control (.condBr (CoreToFullSsa.operand entry cond) y n)) := by
  cases hy : CoreToFullSsa.edge f base entry yes ys.val with
  | none => simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, hy] at lowered
  | some y =>
    cases hn : CoreToFullSsa.edge f base entry no ns.val with
    | none => simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, hy, hn] at lowered
    | some n =>
      simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, hy, hn] at lowered
      first | exact ⟨y, n, lowered.symm⟩ | exact ⟨y, n, lowered⟩

open private lowerReceiveJump jumpToLabel from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg in
open private terminate_fields from BeamcProofs.Sim.BeamToSsa.LiftLiteral in
/-- **The `goto` of `loop_rec_end` (24).** At a placed `loop_rec_end`, the linked program has the
lifter's `goto` one instruction after the target position (the `recvNext` row). -/
theorem recv_end_goto {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (site : FramePlacement core s t)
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
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have afterInside : site.current.val < after.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp nextAt).1
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch0
    (by rw [finished]; nofun) afterInside bounded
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

open private lowerReceiveJump jumpToLabel from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg in
open private terminate_fields from BeamcProofs.Sim.BeamToSsa.LiftLiteral in
/-- **The target of `wait` (25).** The lifter appends `RecvWait none none` (the fused
`recvWaitForever` row) and closes the block with `Jump L`. -/
theorem wait_target {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 25#u16)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    ∃ edge, program.fetch t.point = some .recvWaitForever ∧ program.fetch { t.point with pc := t.point.pc + 1 } =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) := by
  have dispatch0 := dispatch
  obtain ⟨body, rfl⟩ := message_dispatch_parts (kind := .receiveJump true) bytecode opcode dispatch
  replace body : lowerReceiveJump site.state site.lifted.input ins.args.deref site.bytecode true =
    ok (.Ok (), after) := body
  unfold lowerReceiveJump at body
  simp only [ite_true, ssa.lift.receive_wait_instr, bind_ok] at body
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
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have afterInside : site.current.val < after.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp nextAt).1
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch0
    (by rw [finished]; nofun) afterInside bounded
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
  have waitAt : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.RecvWait none none) := by
    rw [originalEq]
    simp [appended]
  obtain ⟨waitRow, lowered, waitFetched⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits waitAt rfl
  refine ⟨edge, ?_, ?_⟩
  · cases program with
    | reference tables =>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr] at lowered
    | extended tables blocks =>
      simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.callEdge, CoreToFullSsa.instr] at lowered
      rw [lowered]
      simpa using waitFetched
  · -- the terminator sits one past the wait row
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
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} {s0 t0 : Frame} (site : FramePlacement core s0 t0)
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

/-- `FnLift.write` only rebinds registers. -/
theorem write_keeps_rows {state after : FnLift} {input : LiftInput} {a : beam.BeamArg} {v : ssa.ValId}
    {index : Usize} {r : core.result.Result Unit CompileError}
    (run : FnLift.write state input a v index = ok (r, after)) :
    after.blocks = state.blocks ∧ after.cur = state.cur ∧ after.val_types = state.val_types := by
  unfold FnLift.write at run
  obtain ⟨slot, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases slot with
  | none =>
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, rfl⟩
  | some slot =>
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, rfl⟩

open BeamcProofs.Sim.BeamToSsa.LiftLiteral (MessageOpcode messageOpcode)
open private new_block_row from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites in
open private lowerPeek from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg in
open private finish_branch_parts terminate_fields from BeamcProofs.Sim.BeamToSsa.LiftLiteral in
/-- **The target of `loop_rec` (23).** At a placed `loop_rec`, the linked program has the
`recvPeek` row at the target position and the `condBr` on its flag right after it: the lifter's
`branch_on` closes the row mid-block (`closed_row_final` with the cursor on the fresh
continuation block). -/
theorem loop_rec_target {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = messageOpcode .peek)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (typesFit : site.state.val_types.val.length + 1 < 2 ^ 32)
    (types : ∀ (id : ssa.ValId) (ty : ssa.ValType), after.val_types.val[id.val]? = some ty →
      site.fn.val_types.val[id.val]? = some ty) :
    ∃ message flag yes no, program.fetch t.point = some (.recvPeek message flag) ∧
      program.fetch { t.point with pc := t.point.pc + 1 } =
        some (.reference (.control (.condBr (.param (flag + 1)) yes no))) := by
  have dispatch0 := dispatch
  obtain ⟨body, rfl⟩ := message_dispatch_parts (kind := .peek) bytecode opcode dispatch
  replace body : lowerPeek site.state site.lifted.input ins.args.deref site.bytecode = ok (.Ok (), after) := body
  unfold lowerPeek at body
  obtain ⟨⟨msg, r1⟩, a1, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨⟨flag, r2⟩, a2, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  simp only [ssa.lift.receive_peek_instr, bind_ok] at body
  obtain ⟨emitted, emitRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨_, _, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨label, _, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨_, branched, branchRun, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨_, _, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨_, written, writeRun, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective body)
  obtain ⟨writtenBlocks, writtenCur, writtenTypes⟩ := write_keeps_rows writeRun
  -- the two fresh values and the appended peek row
  obtain ⟨r1Shape, r1Types, msgVal⟩ := BeamcProofs.Top.LiftReadPrefix.new_val_shape a1 (by omega)
  obtain ⟨r2Shape, r2Types, flagVal⟩ := BeamcProofs.Top.LiftReadPrefix.new_val_shape a2 (by
    rw [r1Types, List.length_append, List.length_singleton]
    exact typesFit)
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields emitRun
  have r2Cur : r2.cur = site.state.cur := by rw [r2Shape, r1Shape]
  have r2Blocks : r2.blocks = site.state.blocks := by rw [r2Shape, r1Shape]
  rw [r2Cur, site.active] at emittedBlocks
  obtain ⟨original, instrs, found, updated, appended⟩ := emittedBlocks
  rw [r2Blocks, site.prefixAt] at found
  obtain rfl := Option.some.inj found
  have emittedActive : emitted.cur = some site.current := by rw [emittedShape, r2Cur]; exact site.active
  have emittedTypes : emitted.val_types = r2.val_types := by rw [emittedShape]
  have inside : site.current.val < emitted.blocks.val.length := by
    rw [updated, List.length_set, r2Blocks]; exact (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have emittedRow : emitted.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [updated]
    simp [List.getElem?_set_self, (List.getElem?_eq_some_iff.mp (r2Blocks ▸ site.prefixAt)).1]
  -- branch_on: a fresh continuation row, then the current row closed with `Branch`
  unfold FnLift.branch_on at branchRun
  obtain ⟨result, _, branchRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp branchRun
  cases result with
  | Err err => simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
      Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at branchRun
  | Ok edge =>
  obtain ⟨failure, args⟩ := edge
  simp only [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at branchRun
  obtain ⟨⟨pass, added⟩, allocated, branchRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp branchRun
  obtain ⟨closed, terminated, rfl⟩ := finish_branch_parts branchRun
  have emittedFits : emitted.blocks.val.length < 2 ^ 32 := by
    have grown := (site.lifted.emitsIn_retained site.emission).length_le
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    rw [updated, List.length_set, r2Blocks]
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  obtain ⟨addedShape, passVal, fresh, addedBlocks⟩ := new_block_row allocated emittedFits
  have addedCur : added.cur = emitted.cur := by rw [addedShape]
  have addedActive : added.cur = some site.current := by rw [addedCur]; exact emittedActive
  have addedInside : site.current.val < added.blocks.val.length := by
    rw [addedBlocks, List.length_append]; omega
  obtain ⟨closedShape, closedBlocks⟩ := terminate_fields addedActive addedInside terminated
  have addedRow : added.blocks.val[site.current.val]'addedInside = { site.prefixRow with instrs } := by
    have h : added.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
      rw [addedBlocks, List.getElem?_append_left inside]; exact emittedRow
    rw [List.getElem?_eq_getElem addedInside] at h
    exact Option.some.inj h
  have afterRow : written.blocks.val[site.current.val]? =
      some { { site.prefixRow with instrs } with
        term := .Branch flag pass (alloc.vec.Vec.new ssa.ValId) failure args } := by
    rw [writtenBlocks]
    show ({ closed with cur := some pass } : FnLift).blocks.val[site.current.val]? = _
    simp only
    rw [closedBlocks, List.getElem?_set_self addedInside, addedRow]
  -- the closed row is final: the cursor moved to the fresh continuation row
  have movedOff : written.cur ≠ some site.current := by
    rw [writtenCur]
    show some pass ≠ some site.current
    intro same
    have := congrArg (fun x : Option U32 => x.map (·.val)) same
    simp only [Option.map_some] at this
    have eq := Option.some.inj this
    omega
  have writtenInside : site.current.val < written.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp afterRow).1
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch0
    movedOff writtenInside bounded
  rw [afterRow, site.originalAt] at final
  have originalEq := Option.some.inj final
  -- the compacted row: the peek instruction and the branch terminator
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
  obtain ⟨newYes, newNo, _, _, newTerm⟩ := LiftEdges.remap_branch movedTerm
  obtain ⟨entry, tail, entryAt, translated, fetchedTerm, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed
      (LiftSsaExt.module_function_at_of_callee unique site.linked) site.dense.val _ site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  rw [rowTerm, newTerm] at translated
  -- the peek row
  have peekAt : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? = some (.RecvPeek msg flag) := by
    rw [originalEq]
    simp [appended]
  obtain ⟨peek, lowered, peekFetched⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits peekAt rfl
  have closedTypes : closed.val_types = added.val_types := by rw [closedShape]
  have addedTypes : added.val_types = emitted.val_types := by rw [addedShape]
  have afterTypes : written.val_types.val = site.state.val_types.val ++ [.Term] ++ [.Bool] := by
    rw [writtenTypes]
    show closed.val_types.val = _
    rw [closedTypes, addedTypes, emittedTypes, r2Types, r1Types]
  have msgType : site.fn.val_types.val[msg.val]? = some .Term := by
    apply types
    rw [afterTypes, msgVal]
    simp
  have flagType : site.fn.val_types.val[flag.val]? = some .Bool := by
    apply types
    rw [afterTypes, flagVal, r1Types]
    simp
  cases program with
  | reference tables =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr] at lowered
  | extended tables blocks =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.callEdge, CoreToFullSsa.instr,
      msgType, flagType] at lowered
    obtain ⟨y, n, rfl⟩ := termBlock_branch translated
    have originalWidth : site.original.instrs.val.length = site.prefixRow.instrs.val.length + 1 := by
      rw [originalEq]
      simp [appended]
    have position : t.point.pc + 1 = CoreToFullSsa.blockPc site.fn site.base site.dense.val +
        site.row.instrs.val.length := by
      have lower := site.widthLower
      rw [site.targetPc, site.offsetEq]
      simp only
      omega
    refine ⟨CoreToFullSsa.slot site.entry.params.val msg, CoreToFullSsa.slot site.entry.params.val flag, y, n, ?_, ?_⟩
    · rw [lowered]
      simpa using peekFetched
    · rw [show ({ t.point with pc := t.point.pc + 1 } : Point) =
        ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base site.dense.val + site.row.instrs.val.length⟩ by
          rw [← position, site.targetPc]]
      exact fetchedTerm

/-- **`loop_rec` (23) at a placed pair.** The target rows come from the production emission
(`loop_rec_target`); the landing of the taken edge (the continuation block with `dst := msg`, or
the fail label) is the named single-edge premise `edges`. -/
theorem loop_rec_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' : State World} {tr : Trace} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = messageOpcode .peek)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (typesFit : site.state.val_types.val.length + 1 < 2 ^ 32)
    (types : ∀ (id : ssa.ValId) (ty : ssa.ValType), after.val_types.val[id.val]? = some ty →
      site.fn.val_types.val[id.val]? = some ty)
    {dst fail : Nat}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .loopRec [] [dst] (some fail))))
    (edges : ∀ message flag (yes no : FullSsa.Edge), program.fetch t.frame.point = some (.recvPeek message flag) →
      program.fetch t.advance.frame.point = some (.reference (.control (.condBr (.param (flag + 1)) yes no))) →
      ∃ (values : List (Nat × FullVal)) (landing : Frame) (count : Nat),
        (if s.process.mailbox.peek.isSome then yes else no).arguments.mapM (fun (slot, v) =>
          (v.read (peekRegs t.frame.regs message flag s.process.mailbox.peek)).map (slot, ·)) = some values ∧
        LandingPrefixAt program ((t.withRegs (values.foldl (fun rs (slot, v) => rs.write slot v)
          (peekRegs t.frame.regs message flag s.process.mailbox.peek))).atPc
          (if s.process.mailbox.peek.isSome then yes else no).target).frame landing count ∧
        (match s.process.mailbox.peek with
          | some msg => FrameSite core (s.advance.withRegs (s.frame.regs.write dst msg.value)).frame landing
          | none => FrameSite core (s.atPc fail).frame landing ∨ PendingBlockLabel core (s.atPc fail).frame landing))
    (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next tr s') :
    ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
      LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' := by
  obtain ⟨message, flag, yes, no, peekAt, branchAt⟩ :=
    loop_rec_target site projected unique fits bytecode opcode dispatch stopAt within typesFit types
  have branchAt' : program.fetch t.advance.frame.point =
      some (.reference (.control (.condBr (.param (flag + 1)) yes no))) := branchAt
  obtain ⟨values, landing, count, arguments, path, destination⟩ := edges message flag yes no peekAt branchAt'
  exact peek_step_simulate sourceAt (LiftBranchTrace.Prefix.refl runtime program t) peekAt branchAt'
    arguments path destination agreement step

/-- **`wait` (25) at a placed pair.** The fused `recvWaitForever` row and its `goto` come from the
production emission (`wait_target`); the resume landing at the label is the named single-edge
premise `landing`. -/
theorem wait_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' : State World} {tr : Trace} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 25#u16)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {resume : Nat} (sourceAt : source.fetch s.frame.point = some (.reference (.wait resume)))
    (landing : ∀ edge, program.fetch t.advance.frame.point =
        some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) →
      ∃ writes landing count,
        edge.arguments.mapM (fun (slot, v) => (v.read t.frame.regs).map (slot, ·)) = some writes ∧
        LandingPrefixAt program ((t.withRegs (writes.foldl (fun rs (slot, v) => rs.write slot v)
          t.frame.regs)).atPc edge.target).frame landing count ∧
        (FrameSite core (s.atPc resume).frame landing ∨ PendingBlockLabel core (s.atPc resume).frame landing))
    (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next tr s') :
    ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
      LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' := by
  obtain ⟨edge, waitAt, gotoAt⟩ := wait_target site projected unique fits bytecode opcode dispatch stopAt within
  have goto : program.fetch t.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) := gotoAt
  obtain ⟨writes, finish, count, arguments, path, destination⟩ := landing edge goto
  exact wait_step_simulate (timedOut := none) (.inl ⟨sourceAt, rfl⟩) (by simp [timeoutValue])
    (LiftBranchTrace.Prefix.refl runtime program t) waitAt (.inr ⟨rfl, rfl, rfl⟩) goto arguments path
    destination (fun _ none => by cases none) agreement step

end BeamcProofs.Sim.BeamToSsa.LiftRecv
