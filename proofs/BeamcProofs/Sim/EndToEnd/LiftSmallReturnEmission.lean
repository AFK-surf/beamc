import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
import BeamcProofs.Sim.BeamToSsa.LiftLinkedSites
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows
import BeamcProofs.Sim.EndToEnd.LiftCompactedExactSelect

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamToSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Ssa (bind_eq_ok deref_val)
open private move_lift_parts return_lift_parts from BeamcProofs.Sim.BeamToSsa.LiftLiteral

private theorem emit_keeps_end {before after : FnLift} {op : ssa.SsaInstr}
    (run : FnLift.emit before op = ok after) : after.bend = before.bend := by
  unfold FnLift.emit at run
  split at run
  · obtain rfl := ok_injective run
    rfl
  · simp only [lift, bind_ok] at run
    obtain ⟨⟨row, put⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ops, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := ok_injective run
    rfl

/-- An integer MOVE materializes one term in the active block and gives
its new SSA name to X0, using the actual operand reader and writer. -/
private theorem literal_move_row {input : LiftInput} {before after : FnLift}
    {block index skip : Usize} {current : U32} {initial : ssa.SsaBlock} {ins : beam.BeamInstr}
    {result : I64} {word : U64}
    (bytecode : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 64#u16)
    (args : ins.args.val = [.LiteralInt result, .XReg 0#u32])
    (run : FnLift.lift_instr before input index block = ok (.Ok skip, after))
    (active : before.cur = some current) (found : before.blocks.val[current.val]? = some initial)
    (empty : initial.instrs.val = []) (hasX0 : 0 < before.regs.val.length)
    (small : beamc_core.abi.encode_small result = ok (some word)) :
    ∃ (dst : ssa.ValId) (row : ssa.SsaBlock),
      skip = 0#usize ∧ after.cur = some current ∧ after.bend = before.bend ∧
      after.regs.val[0]? = some (some dst) ∧ after.blocks.val[current.val]? = some row ∧
      row.instrs.val = [.ConstSmall dst result] := by
  obtain ⟨src, dest, readState, dst, srcAt, destAt, read, write, skipEq⟩ :=
    move_lift_parts bytecode opcode run
  simp [args] at srcAt destAt
  subst src dest
  have fits : BeamcCore.Lift.ssa.program.small_fits result = ok true := by
    simp [BeamcCore.Lift.ssa.program.small_fits, small]
  simp only [FnLift.read, FnLift.rid, bind_ok, FnLift.const_small, fits, ite_true,
    FnLift.emit_constant] at read
  obtain ⟨⟨emittedId, emitted⟩, materialized, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨⟨allocatedId, allocated⟩, alloc, materialized⟩ := (bind_eq_ok _ _ _).mp materialized
  change (do
    let instr ← ssa.lift.constant_instr allocatedId (.Small result)
    let after ← FnLift.emit allocated instr
    ok (allocatedId, after)) = _ at materialized
  have instruction : ssa.lift.constant_instr allocatedId (.Small result) =
      ok (.ConstSmall allocatedId result) := rfl
  rw [instruction] at materialized
  change Std.bind (ok (.ConstSmall allocatedId result : ssa.SsaInstr)) _ = _ at materialized
  rw [bind_ok] at materialized
  obtain ⟨emittedState, appended, materialized⟩ := (bind_eq_ok _ _ _).mp materialized
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective materialized)
  have readDone := Prod.mk.inj (ok_injective read)
  have sameId := core.result.Result.Ok.inj readDone.1
  have sameState := readDone.2
  subst allocatedId readState
  obtain ⟨blocks, regs, cur⟩ := LiftRegisters.value_allocation_preserves alloc
  have capacity : initial.instrs.val.length < Usize.max := by
    rw [empty]
    change 0 < Usize.max
    have sufficient := usize_max_ge
    rw [UScalar.max_USize_eq] at sufficient
    omega
  obtain ⟨emission, ops, emit, placed, contents, emitRegs, _, emitCur⟩ :=
    LiftRegisters.emit_active_block allocated (.ConstSmall dst result) (cur.trans active)
      (by rwa [blocks]) capacity
  have same : emittedState = emission := ok_injective (appended.symm.trans emit)
  subst emittedState
  obtain ⟨nextRegs, written, binding⟩ := LiftRegisters.write_x_register emission input index
    0#u32 dst (by simpa [emitRegs, regs] using hasX0)
  have writtenState := (Prod.mk.inj (ok_injective (write.symm.trans written))).2
  subst after
  have rowBound := (List.getElem?_eq_some_iff.mp found).1
  refine ⟨dst, { initial with instrs := ops }, skipEq, emitCur.trans (cur.trans active), ?_, ?_, ?_, ?_⟩
  · exact (emit_keeps_end emit).trans (by rw [LiftRegisters.value_allocation_shape alloc])
  · simp [binding, emitRegs, regs, List.getElem?_set_self hasX0]
  · simp only [placed, blocks, List.getElem?_set_self rowBound]
  · simpa [empty] using contents

/-- Returning from the same cursor closes exactly that block, with the
current X0 binding as its sole return operand. -/
private theorem closed_return_row {input : LiftInput} {before after : FnLift}
    {block index skip : Usize} {current : U32} {row : ssa.SsaBlock} {ins : beam.BeamInstr}
    {dst : ssa.ValId}
    (bytecode : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 19#u16)
    (run : FnLift.lift_instr before input index block = ok (.Ok skip, after))
    (active : before.cur = some current) (found : before.blocks.val[current.val]? = some row)
    (binding : before.regs.val[0]? = some (some dst)) :
    ∃ (values : alloc.vec.Vec ssa.ValId), values.val = [dst] ∧ after.cur = none ∧
      after.blocks.val[current.val]? = some { row with term := .Return values } := by
  obtain ⟨id, values, read, packed, closed, _⟩ := return_lift_parts bytecode opcode run
  have idEq := core.result.Result.Ok.inj
    (ok_injective (read.symm.trans (LiftRegisters.read_register before input index binding)))
  subst id
  have valuesEq : values.val = [dst] := by
    exact (BeamcProofs.Ssa.push_ok _ _ _ packed).trans rfl
  have inside : current.val < before.blocks.slice.val.length :=
    (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨out, terminate, shape⟩ :=
    LiftEmission.terminate_block_spec before.blocks.slice current (.Return values) inside
  have closedShape : FnLift.terminate before (.Return values) =
      ok { before with blocks := ⟨out⟩, cur := none } := by
    simp [FnLift.terminate, lift, bind_ok, alloc.vec.Vec.deref_mut, active, terminate]
  obtain rfl := ok_injective (closedShape.symm.trans closed)
  refine ⟨values, valuesEq, rfl, ?_⟩
  change out.val[current.val]? = _
  rw [shape, List.getElem?_set_self inside]
  have atRow : before.blocks.slice.val[current.val] = row :=
    (List.getElem?_eq_some_iff.mp found).2
  rw [atRow]

/-- The literal move and the next return are at the selected production
cursor. The bytecode rows, the block bound and the open row's state are all
that is required: the SSA row and its final contents are derived. -/
structure SmallReturnBytecode {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {source target : Spec.FullMachine.Frame}
    (site : LiftMixed.FramePlacement core source target) (result : I64) where
  move : beam.BeamInstr
  ret : beam.BeamInstr
  stop : Usize
  atMove : site.lifted.input.m.code.val[site.bytecode.val]? = some move
  moveOp : move.opcode = 64#u16
  operands : move.args.val = [.LiteralInt result, .XReg 0#u32]
  atReturn : site.lifted.input.m.code.val[site.bytecode.val + 1]? = some ret
  returnOp : ret.opcode = 19#u16
  endAt : site.state.bend.val[site.block.val]? = some stop
  inside : site.bytecode.val + 1 < stop.val
  empty : site.prefixRow.instrs.val = []
  hasX0 : 0 < site.state.regs.val.length
  fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val

private theorem exact_constant_row {rows : List ssa.SsaInstr} {dst : ssa.ValId} {result : I64}
    (size : rows.length = 1) (atZero : rows[0]? = some (.ConstSmall dst result)) :
    rows = [.ConstSmall dst result] := by
  obtain ⟨instruction, rfl⟩ := List.length_eq_one_iff.mp size
  simpa using atZero

/-- Follow the actual literal MOVE and RETURN through the scheduled
emitter. The compiler's first compaction preserves the constant and the
singleton terminator in the linked row at the selected label. -/
theorem SmallReturnBytecode.lifted_row {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {source target : Spec.FullMachine.Frame}
    {site : LiftMixed.FramePlacement core source target} {result : I64} {word : U64}
    (code : SmallReturnBytecode site result) (small : beamc_core.abi.encode_small result = ok (some word))
    (atEntry : site.offset = 0) :
    site.fn.blocks.val.length ≤ U32.max ∧
    ∃ (dst : ssa.ValId) (values : alloc.vec.Vec ssa.ValId),
      site.row.instrs.val = [.ConstSmall dst result] ∧ site.row.term = .Return values ∧ values.val = [dst] := by
  have inside : site.bytecode < code.stop := by
    change site.bytecode.val < code.stop.val
    have := code.inside
    omega
  obtain ⟨skip, afterMove, move⟩ :=
    site.lifted.emitsIn_dispatch site.emission site.active code.endAt inside
  obtain ⟨dst, moved, rfl, active, endSame, binding, atMoved, body⟩ :=
    literal_move_row code.atMove code.moveOp code.operands move site.active site.prefixAt
      code.empty code.hasX0 small
  obtain ⟨returnIndex, index, cursor⟩ :=
    site.lifted.emitsIn_successor site.emission site.active code.endAt inside move
  have nextIndex : returnIndex.val = site.bytecode.val + 1 := by simpa using index
  have nextAt : afterMove.bend.val[site.block.val]? = some code.stop := endSame ▸ code.endAt
  have nextInside : returnIndex < code.stop := by
    change returnIndex.val < code.stop.val
    rw [nextIndex]
    exact code.inside
  obtain ⟨returnSkip, closed, returned⟩ := site.lifted.emitsIn_dispatch cursor active nextAt nextInside
  obtain ⟨values, singleton, finished, closedAt⟩ :=
    closed_return_row (by rw [nextIndex]; exact code.atReturn) code.returnOp returned active atMoved binding
  obtain ⟨next, following, suffix⟩ :=
    site.lifted.emitsIn_terminator cursor active nextAt nextInside returned finished
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := code.fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have final := LiftClosedRows.closed_row_final site.lifted cursor active returned finished
    (List.getElem?_eq_some_iff.mp closedAt).1 following suffix bounded
  rw [← final, site.originalAt] at closedAt
  have rawEq := Option.some.inj closedAt
  have rawBody : site.original.instrs.val = [.ConstSmall dst result] := by rw [rawEq]; exact body
  have rawTerm : site.original.term = .Return values := by rw [rawEq]
  obtain ⟨visited, _, count, _, total, _, marked, _, retained⟩ :=
    LiftLayout.compacted_retained_block code.fits site.lifted.compaction
  obtain ⟨dense, mapped, final, header, _, rank, remap, finalAt, _, _, term, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have rankEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    exact LiftMixed.rank_congr (fun i => (marked i).trans (site.visitedRows i).symm) _
  rw [rankEq, site.rowAt] at finalAt
  obtain rfl := Option.some.inj finalAt
  have keepTerm := remap.2.2.2
  rw [rawTerm] at keepTerm
  have termEq : mapped.term = .Return values := (ok_injective keepTerm).symm
  obtain ⟨width, atIndex⟩ := LiftEdges.remap_instruction_runs remap.2.2.1
  obtain ⟨constant, atConstant, unchanged⟩ := atIndex 0 (.ConstSmall dst result) (by simp [rawBody])
  have constantEq : constant = .ConstSmall dst result :=
    ok_injective (unchanged.symm.trans (show ssa.verify.set_instr_edge (.ConstSmall dst result) _ = _ from rfl))
  have mappedBody : mapped.instrs.val = [.ConstSmall dst result] :=
    exact_constant_row (by simpa [rawBody] using width) (constantEq ▸ atConstant)
  have finalWidth : site.row.instrs.val.length = 1 := by
    have eq := site.offsetEq
    have lower := site.widthLower
    simp [atEntry, code.empty, rawBody] at eq lower
    omega
  refine ⟨by rw [total]; scalar_tac, dst, values, ?_, term.trans termEq, singleton⟩
  rw [instructions, mappedBody]
  cases header
  · rfl
  · simp [instructions, mappedBody, LiftCompaction.headerInstructions] at finalWidth

/-- Deleting unreachable blocks preserves an edge-free constant body
and the same singleton-return operands at the production mapped label. -/
theorem CompactedExactSwitch.retained_small_return {source target : ssa.SsaFunction}
    {row selector cases fallback args} (site : CompactedExactSwitch source target row selector cases fallback args)
    {old new : U32} {original output : ssa.SsaBlock} {dst : ssa.ValId} {result : I64}
    {values : alloc.vec.Vec ssa.ValId}
    (related : CompactedLabel site.layout old new) (before : source.blocks.val[old.val]? = some original)
    (after : target.blocks.val[new.val]? = some output)
    (live : ∀ layout, site.layout = some layout → Reaches layout.graph old.val)
    (body : original.instrs.val = [.ConstSmall dst result]) (control : original.term = .Return values) :
    output.instrs.val = [.ConstSmall dst result] ∧ output.term = .Return values := by
  cases chosen : site.layout with
  | none =>
    have same := site.relocated
    rw [chosen] at same
    have label : new = old := by simpa [CompactedLabel, chosen] using related
    rw [same.1, label, before] at after
    obtain rfl := Option.some.inj after
    exact ⟨body, control⟩
  | some layout =>
    obtain ⟨id, resultBlock, _, mapped, installed, _, _, instructions, term⟩ :=
      layout.retained before (live layout chosen)
    have newId : id = new := Option.some.inj (mapped.symm.trans (by
      simpa [CompactedLabel, chosen] using related))
    rw [newId, after] at installed
    obtain rfl := Option.some.inj installed
    obtain ⟨width, atIndex⟩ := RemoveUnreachable.remapped_instruction_rows instructions
    obtain ⟨constant, atConstant, unchanged⟩ := atIndex 0 (.ConstSmall dst result) (by simp [body])
    rw [RemoveUnreachable.optimizer_remap_instruction] at unchanged
    have constantEq : constant = .ConstSmall dst result :=
      ok_injective (unchanged.symm.trans (show ssa.verify.set_instr_edge (.ConstSmall dst result) _ = _ from rfl))
    rw [control] at term
    exact ⟨exact_constant_row (by simpa [body] using width) (constantEq ▸ atConstant), (ok_injective term).symm⟩

end BeamcProofs.Sim.EndToEnd
