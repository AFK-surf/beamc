import BeamcProofs.Top.LiftHop.BsMatchPiece

/-!
G4-bsmatch: the lifter's next command at a `bs_match` piece. The piece's chain of lifted commands
(`MatchPiecePlacement.emitted`) is a prefix of the whole production run of `lift_bs_match`, so the
command under the cursor was lifted and the rest of the list follows it (`next_command`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

namespace BsMatchCommands

variable {input : LiftInput} {commands : Slice beam.BeamArg} {context : ssa.ValId} {fail : U32}
  {index : Usize}

/-- **Resuming a chain.** A chain stopped at a pending cursor is a prefix of every chain from the
same start that runs past the end of the list: the command under the cursor was lifted, and the
rest of the longer chain follows it. -/
theorem resume {first mid last : FnLift × Usize} {n m : Nat}
    (pre : BsMatchCommands input commands context fail index first n mid)
    (full : BsMatchCommands input commands context fail index first m last)
    (stops : commands.val.length ≤ last.2.val) (pending : mid.2.val < commands.val.length) :
    ∃ (k' : Usize) (next : FnLift) (r : Nat),
      FnLift.lift_bs_match_command mid.1 input commands mid.2 context fail index = ok (.Ok k', next) ∧
      BsMatchCommands input commands context fail index (next, k') r last := by
  induction pre generalizing m with
  | nil cursor =>
    cases full with
    | nil => omega
    | cons _ step rest => exact ⟨_, _, _, step, rest⟩
  | cons inside step rest ih =>
    cases full with
    | nil => simp only at stops; omega
    | cons _ step' rest' =>
      rw [step] at step'
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective step')
      cases same
      exact ih rest' pending

end BsMatchCommands

/-- **The command under a piece's cursor.** At a `bs_match` piece whose instruction is still
inside its block, the production dispatch lifted the command under the cursor (to `next`, cursor
`k'`), and the remaining commands run from there past the end of the list to the dispatch's final
state `after`, from which the lifter continues with the next bytecode. -/
theorem MatchPiecePlacement.next_command {core : ssa.SsaProgram} {s t : Frame}
    (piece : MatchPiecePlacement core s t) {stop : Usize}
    (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) :
    ∃ (k' : Usize) (next after : FnLift) (r : Nat) (k : Usize),
      FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
        piece.context piece.fail piece.site.bytecode = ok (.Ok k', next) ∧
      BsMatchCommands piece.site.lifted.input piece.commands piece.context piece.fail piece.site.bytecode
        (next, k') r (after, k) ∧ piece.commands.val.length ≤ k.val ∧
      FnLift.lift_instr piece.site.state piece.site.lifted.input piece.site.bytecode piece.site.block =
        ok (.Ok 0#usize, after) := by
  obtain ⟨skip, after, dispatch⟩ :=
    piece.site.lifted.emitsIn_dispatch piece.site.emission piece.site.active stopAt within
  obtain ⟨rfl, run⟩ := bs_match_dispatch piece.fetched piece.opcode dispatch
  obtain ⟨failArg, contextArg, commandsArg, fail, commands, context, afterRead, count, k, at0, at1, at2,
    failRun, listRun, readRun, chain, past⟩ := bs_match_parts piece.fetched run
  rw [piece.arguments] at at0 at1 at2
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at at0 at1 at2
  subst at0 at1 at2
  rw [piece.failLabel] at failRun
  cases Result.ok_injective failRun
  rw [piece.commandList] at listRun
  cases Result.ok_injective listRun
  rw [piece.contextRead] at readRun
  obtain ⟨sameContext, rfl⟩ := Prod.mk.inj (Result.ok_injective readRun)
  cases sameContext
  obtain ⟨k', next, r, step, rest⟩ := BsMatchCommands.resume piece.emitted chain past piece.pending
  exact ⟨k', next, after, r, k, step, rest, past, dispatch⟩

/-- **The last command lands on the next bytecode (③, same block).** When the `bs_match`
dispatch ends in the piece's own row (the last command emitted no branch), the next bytecode is
placed in that row, after what the remaining commands appended: the piece's block-level fields with
the instruction start's function-level fields and the successor's emission. -/
noncomputable def MatchPiecePlacement.finish {core : ssa.SsaProgram} {s t s' t' : Frame}
    (piece : MatchPiecePlacement core s t) {stop next : Usize} {after : FnLift} {nextRow : ssa.SsaBlock}
    (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    (dispatch : FnLift.lift_instr piece.site.state piece.site.lifted.input piece.site.bytecode
      piece.site.block = ok (.Ok 0#usize, after))
    (step : next.val = piece.site.bytecode.val + 1)
    (active : after.cur = some piece.current)
    (nextAt : after.blocks.val[piece.current.val]? = some nextRow)
    (grows : piece.prefixRow.instrs.val <+: nextRow.instrs.val)
    (sourcePc : piece.site.context.offsets[next.val]? = some s'.point.pc)
    (sourceMod : s'.point.modAtom = piece.site.context.modAtom)
    (targetPc : t'.point =
      { t.point with pc := t.point.pc + (nextRow.instrs.val.length - piece.prefixRow.instrs.val.length) })
    (registers : LiftFrame.RegistersAgree after piece.site.entry.params.val s'.regs t'.regs)
    (registerWidth : LiftFrame.RegistersSized after)
    (handlers : FrameHandlersAgree piece.site.context after s' t') :
    FramePlacement core s' t' :=
  have emission : piece.site.lifted.emitsIn piece.site.block next after := by
    obtain ⟨index, width, emission⟩ :=
      piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
    obtain rfl : next = index := UScalar.eq_of_val_eq (by rw [step, width]; rfl)
    exact emission
  { piece.site with
    bytecode := next
    state := after
    current := piece.current
    dense := piece.dense
    original := piece.original
    prefixRow := nextRow
    row := piece.row
    offset := piece.offset + (nextRow.instrs.val.length - piece.prefixRow.instrs.val.length)
    sourcePc := sourcePc
    emission := emission
    active := active
    prefixAt := nextAt
    originalAt := piece.originalAt
    reachable := piece.reachable
    rank := piece.rank
    sourceMod := sourceMod
    rowAt := piece.rowAt
    instructionPrefix := by
      obtain ⟨final, atFinal, _, body⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ nextAt
      obtain rfl := Option.some.inj (piece.originalAt.symm.trans atFinal)
      exact body
    widthLower := piece.widthLower
    widthUpper := piece.widthUpper
    offsetEq := by
      have longer := grows.length_le
      rw [piece.offsetEq]
      omega
    targetPc := by
      rw [targetPc, piece.targetPc]
      simp only [Nat.add_assoc]
    registers := registers
    registerWidth := registerWidth
    handlers := handlers }

end BeamcProofs.Sim.BeamToSsa.LiftMixed
