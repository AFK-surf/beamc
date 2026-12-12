import BeamcProofs.Top.LiftHop.BsMatchTail

/-!
G4-bsmatch: the target rows of the `integer` / `binary` / `skip` commands of a `bs_match` piece.
The reference projection has no row for `BsGet` / `BsSkip`; the extended projection lowers them to
the source's primitives (`LiftSsaExt.prim`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- A binary read row lowers to the reference `bsGetBinary` primitive. -/
theorem get_binary_lowered {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Binary unit flags) args none)
      (CoreToFullSsa.programLink core) = some body) :
    body = .reference (.prim ⟨.bsGetBinary unit.val, args.val.map (CoreToFullSsa.operand entry),
      dsts.val.map (CoreToFullSsa.slot entry), none⟩) := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

/-- An integer read row lowers to the reference `bsGetInteger` primitive with the flags' byte
order and signedness. -/
theorem get_integer_lowered {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Integer unit flags) args none)
      (CoreToFullSsa.programLink core) = some body) :
    body = .reference (.prim ⟨.bsGetInteger unit.val (CoreToFullSsa.flagEndian flags) (flags.val.testBit 2),
      args.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry), none⟩) := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

/-- An integer skip row lowers to the extended `bsSkipInteger` primitive. -/
theorem skip_integer_lowered {core : ssa.SsaProgram} {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry
      (.Prim (alloc.vec.Vec.new ssa.ValId) (.BsSkip .Integer unit flags) args none)
      (CoreToFullSsa.programLink core) = some body) :
    body = .primitive (.bsSkipInteger unit.val) (args.val.map (CoreToFullSsa.operand entry)) [] none := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

open BeamcProofs.Top.LiftReadPrefix in
/-- **A read, then a result primitive on the context and the read value, then a write.** The
target runs the read's silent prefix to `ready`, where it fetches the primitive's reference row;
the lifter's row after the write is the read's row and that primitive. -/
theorem MatchPiecePlacement.read_prim_row {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg dstArg : beam.BeamArg} {v dst : ssa.ValId} {readState afterPrim next : FnLift}
    {op : ssa.PrimOp} {refOp : Prim}
    (shape : ∀ (dsts args : alloc.vec.Vec ssa.ValId) (body : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val
        (.Prim dsts op args none) (CoreToFullSsa.programLink core) = some body →
      body = .reference (.prim ⟨refOp, args.val.map (CoreToFullSsa.operand piece.site.entry.params.val),
        dsts.val.map (CoreToFullSsa.slot piece.site.entry.params.val), none⟩))
    (readRun : FnLift.read piece.state piece.site.lifted.input arg piece.site.bytecode = ok (.Ok v, readState))
    (primRun : FnLift.prim1 readState op (LiftLiteral.twoValues piece.context v) .Term none = ok (dst, afterPrim))
    (writeRun : FnLift.write afterPrim piece.site.lifted.input dstArg dst piece.site.bytecode = ok (.Ok (), next))
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val)
    {src : FullBeam.Src} {x : FullVal}
    (decoded : piece.site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange piece.state arg) (below : RegistersBelow piece.state)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: piece.site.lifted.emitted.new_lits.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      piece.site.fn.val_types.val[id.val]? = some ty)
    (leaves : PushedLeavesLinked core piece.state.lit_base piece.site.lifted.emitted) (encodings : LeafEncodings)
    (litsFit : piece.site.lifted.emitted.new_lits.val.length < 2 ^ 32)
    (valuesFit : readState.val_types.val.length < 2 ^ 32) :
    ∃ (ready : State World) (events : Trace) (readRow nextRow : ssa.SsaBlock),
      LiftBranchTrace.Prefix runtime program t ready events ∧ ReadDone piece.toRowSite readState readRow ready ∧
      (CoreToFullSsa.operand piece.site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows piece.site.entry.params.val piece.state readState v t ready ∧
      next.cur = some piece.current ∧ next.blocks.val[piece.current.val]? = some nextRow ∧
      nextRow.instrs.val.length = readRow.instrs.val.length + 1 ∧
      piece.prefixRow.instrs.val <+: nextRow.instrs.val ∧
      program.fetch ready.frame.point = some (.reference (.prim ⟨refOp,
        [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
          CoreToFullSsa.operand piece.site.entry.params.val v],
        [CoreToFullSsa.slot piece.site.entry.params.val dst], none⟩)) := by
  have mono := read_mono readRun piece.active
  obtain ⟨readRow, rowAt, readGrows⟩ := mono.row _ piece.prefixAt
  have activeRead : readState.cur = some piece.current := mono.fields.2.2.1.trans piece.active
  obtain ⟨nextRow, dsts, afterEq, _, _, primRowAt, dstsVal, body⟩ :=
    prim1_shape primRun valuesFit activeRead rowAt
  obtain ⟨sameBlocks, sameCur⟩ := write_fields writeRun
  have activeAfter : afterPrim.cur = some piece.current := by rw [afterEq]; exact activeRead
  have nextAt : next.blocks.val[piece.current.val]? = some nextRow := by rw [sameBlocks]; exact primRowAt
  have readLater : readRow.instrs.val <+: piece.original.instrs.val := by
    have whole := later nextRow nextAt
    rw [body] at whole
    exact (List.prefix_append _ _).trans whole
  obtain ⟨ready, events, prefixRun, done, operandRead, kept⟩ := read_prefix (World := World) (runtime := runtime)
    piece.toRowSite projected unique fits readRun decoded value inRange below linked litsKept rowAt readLater
    typesKept leaves encodings litsFit valuesFit
  have inOriginal : piece.original.instrs.val[piece.prefixRow.instrs.val.length +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length)]? =
      some (.Prim dsts op (LiftLiteral.twoValues piece.context v) none) := by
    have longer := readGrows.length_le
    obtain ⟨suffix, whole⟩ := later nextRow nextAt
    rw [show piece.prefixRow.instrs.val.length + (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) =
      readRow.instrs.val.length by omega, ← whole, body, List.append_assoc,
      List.getElem?_append_right (by omega)]
    simp
  obtain ⟨actual, lowered, fetched⟩ := piece.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique piece.site.linked) fits inOriginal rfl
  obtain rfl := shape _ _ _ lowered
  refine ⟨ready, events, readRow, nextRow, prefixRun, done, operandRead, kept, by rw [sameCur]; exact activeAfter,
    nextAt, by rw [body]; simp, readGrows.trans (by rw [body]; exact List.prefix_append _ _), ?_⟩
  have twoVal : (LiftLiteral.twoValues piece.context v).val = [piece.context, v] := by
    simp [LiftLiteral.twoValues, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  rw [point]
  simpa [dstsVal, twoVal] using fetched

end BeamcProofs.Sim.BeamToSsa.LiftMixed
