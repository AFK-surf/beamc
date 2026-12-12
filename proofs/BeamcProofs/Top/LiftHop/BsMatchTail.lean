import BeamcProofs.Top.LiftHop.BsMatchCommand

/-!
G4-bsmatch: the target side of a `get_tail` piece. The lifter appends one `BsGetTail` row on the
context to the piece's row and binds the destination register to its result; that row is fetched
at the piece's target point as the reference primitive `bsGetTail`.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open LiftLiteral (oneValue)

/-- A register write only rebinds a register. -/
theorem write_fields {state next : FnLift} {input : LiftInput} {a : beam.BeamArg} {v : ssa.ValId}
    {idx : Usize} (run : FnLift.write state input a v idx = ok (.Ok (), next)) :
    next.blocks = state.blocks ∧ next.cur = state.cur := by
  unfold FnLift.write at run
  obtain ⟨o, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain ⟨_, _, bad⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  | some r =>
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl⟩

/-- A result primitive with no fail edge lowers to the reference primitive row. -/
theorem tail_row_lowered {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId} :
    program.lowerInstr (.ofProgram core) f base entry (.Prim dsts .BsGetTail args none)
        (CoreToFullSsa.programLink core) =
      some (.reference (.prim ⟨.bsGetTail, args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), none⟩)) :=
  LiftSsaExt.Program.lower_reference rfl rfl

/-- **The `get_tail` row of a piece.** The command under the cursor is `get_tail`: the lifter's
state after it keeps the piece's row active, that row is the piece's prefix and one `BsGetTail`
row on the context, and the target fetches that row at the piece's point. -/
theorem MatchPiecePlacement.tail_row {core : ssa.SsaProgram} {s t : Frame}
    (piece : MatchPiecePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {k' : Usize} {next : FnLift} {i : U32} {dstArg : beam.BeamArg}
    (step : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "get_tail")
    (dstAt : piece.commands.val[piece.cursor.val + 3]? = some dstArg)
    (typesFit : piece.state.val_types.val.length < 2 ^ 32)
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val) :
    ∃ (dst : ssa.ValId) (afterPrim : FnLift) (nextRow : ssa.SsaBlock),
      FnLift.write afterPrim piece.site.lifted.input dstArg dst piece.site.bytecode = ok (.Ok (), next) ∧
      afterPrim = { piece.state with val_types := afterPrim.val_types, blocks := afterPrim.blocks } ∧
      dst.val = piece.state.val_types.val.length ∧
      next.cur = some piece.current ∧ next.blocks.val[piece.current.val]? = some nextRow ∧
      nextRow.instrs.val.length = piece.prefixRow.instrs.val.length + 1 ∧
      piece.prefixRow.instrs.val <+: nextRow.instrs.val ∧
      program.fetch t.point = some (.reference (.prim ⟨.bsGetTail,
        [CoreToFullSsa.operand piece.site.entry.params.val piece.context],
        [CoreToFullSsa.slot piece.site.entry.params.val dst], none⟩)) ∧
      k'.val = piece.cursor.val + 4 := by
  obtain ⟨dst, afterPrim, primRun, writeRun, width⟩ := LiftLiteral.tail_parts tagAt named dstAt step
  obtain ⟨nextRow, dsts, afterEq, _, number, rowAt, dstsVal, body⟩ :=
    prim1_shape primRun typesFit piece.active piece.prefixAt
  obtain ⟨sameBlocks, sameCur⟩ := write_fields writeRun
  have activeAfter : afterPrim.cur = some piece.current := by rw [afterEq]; exact piece.active
  have nextAt : next.blocks.val[piece.current.val]? = some nextRow := by rw [sameBlocks]; exact rowAt
  have inOriginal : piece.original.instrs.val[piece.prefixRow.instrs.val.length + 0]? =
      some (.Prim dsts .BsGetTail (oneValue piece.context) none) := by
    obtain ⟨suffix, whole⟩ := later nextRow nextAt
    rw [← whole, body, Nat.add_zero, List.append_assoc, List.getElem?_append_right (by omega)]
    simp
  obtain ⟨actual, lowered, fetched⟩ := piece.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique piece.site.linked) fits inOriginal rfl
  rw [tail_row_lowered] at lowered
  obtain rfl := Option.some.inj lowered
  refine ⟨dst, afterPrim, nextRow, writeRun, afterEq, number, by rw [sameCur]; exact activeAfter, nextAt,
    by rw [body]; simp, by rw [body]; exact List.prefix_append _ _, ?_, width⟩
  have oneVal : (oneValue piece.context).val = [piece.context] := by
    simp [oneValue, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  simpa [dstsVal, oneVal] using fetched
