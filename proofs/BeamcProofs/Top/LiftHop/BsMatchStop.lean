import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftStopSites
import BeamcProofs.Top.LiftHop.BsMatchDispatch

/-!
G4-bsmatch: a piece of a `bs_match` that ends the run. A test piece has a real failure label, so it never does.
A read or skip has none: with no handler in the frame it raises, and so does the target's row
(`MatchPiecePlacement.command_raise`); a raise that no saved handler catches ends both runs with the same exit
(`PairedRaise.exits`).
-/

set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (ensure_least_test ensure_exactly_test equal_test binary_parts
  integer_parts skip_parts)

/-- A jump continues. -/
theorem jump_next {World : Type} (runtime : Runtime World) (s : State World) (pc : Nat) :
    ∃ events s', jump runtime s pc = .next events s' := by
  unfold jump
  split <;> exact ⟨_, _, rfl⟩

/-- A raise into a handler of the frame continues. -/
theorem unwind_handler {World : Type} (process : Process World) (exc : Exception) {frame : Frame}
    (stack : List Continuation) {handler : Handler} {outer : List Handler}
    (active : frame.handlers = handler :: outer) : ∃ s', unwind process exc frame stack = .next [] s' := by
  rw [unwind.eq_def]
  simp only [active]
  exact ⟨_, rfl⟩

/-- **A lowered `exec` that ends the run**: it has no failure label, its frame has no handler, it read every
operand and the primitive failed. -/
theorem exec_exits {World : Type} (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s : State World) {P : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    {tr : Trace} {final : Final}
    (fetched : source.fetch s.frame.point = some (.reference (.exec P srcs dsts fail)))
    (exits : LiftGuard.sourceStep runtime source s = .done tr final) :
    fail = none ∧ s.frame.handlers = [] ∧ ∃ values exc process left,
      srcs.mapM (FullBeam.Src.read s.frame.regs) = some values ∧
      P.eval runtime s.currentModule s.process values = .failed exc process left := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at exits
  simp only [FullBeam.exec] at exits
  cases read : srcs.mapM (FullBeam.Src.read s.frame.regs) with
  | none => simp [read] at exits
  | some values =>
    simp only [read] at exits
    cases eval : P.eval runtime s.currentModule s.process values with
    | malformed => simp [eval] at exits
    | values results process left =>
      simp only [eval] at exits
      cases written : s.frame.regs.writeMany dsts results with
      | none => simp [written] at exits
      | some regs => simp [written] at exits
    | failed exc process left =>
      simp only [eval] at exits
      cases fail with
      | some pc =>
        exfalso
        obtain ⟨events, s', goes⟩ := jump_next runtime { s with process := process } pc
        have ran : (jump runtime { s with process := process } pc).prepend left = .done tr final := exits
        rw [goes] at ran
        cases ran
      | none =>
        have ran : (unwind process exc s.frame s.stack).prepend left = .done tr final := exits
        refine ⟨rfl, ?_, values, exc, process, left, rfl, eval⟩
        by_contra nonempty
        obtain ⟨handler, outer, active⟩ := List.exists_cons_of_ne_nil nonempty
        obtain ⟨s', goes⟩ := unwind_handler process exc s.stack active
        rw [goes] at ran
        cases ran

open private RunsWithoutBlocking raise_without_blocking from BeamcProofs.Sim.BeamToSsa.LiftStopSites in
/-- **A lowered `exec` that neither continues nor gets stuck ends the run**: it never waits. -/
theorem exec_ends {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World}
    {P : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    (fetched : source.fetch s.frame.point = some (.reference (.exec P srcs dsts fail)))
    (notStuck : LiftGuard.sourceStep runtime source s ≠ .stuck)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime source s ≠ .next events s') :
    ∃ tr final, LiftGuard.sourceStep runtime source s = .done tr final := by
  cases step : LiftGuard.sourceStep runtime source s with
  | next events s' => exact absurd step (noNext events s')
  | stuck => exact absurd step notStuck
  | done tr final => exact ⟨tr, final, rfl⟩
  | blocked events suspended =>
    exfalso
    rw [LiftGuard.source_fetch_reference runtime source s fetched] at step
    simp only [FullBeam.exec] at step
    cases read : srcs.mapM (FullBeam.Src.read s.frame.regs) with
    | none => simp [read] at step
    | some values =>
      simp only [read] at step
      cases eval : P.eval runtime s.currentModule s.process values with
      | malformed => simp [eval] at step
      | values results process left =>
        simp only [eval] at step
        cases written : s.frame.regs.writeMany dsts results with
        | none => simp [written] at step
        | some regs => simp [written] at step
      | failed exc process left =>
        simp only [eval] at step
        cases fail with
        | some pc =>
          obtain ⟨events', s', goes⟩ := jump_next runtime { s with process := process } pc
          have ran : (jump runtime { s with process := process } pc).prepend left = .blocked events suspended := step
          rw [goes] at ran
          cases ran
        | none =>
          have ran : (unwind process exc s.frame s.stack).prepend left = .blocked events suspended := step
          have never := raise_without_blocking process exc s.frame s.stack
          cases unwound : unwind process exc s.frame s.stack with
          | blocked => rw [unwound] at never; exact never
          | next => rw [unwound] at ran; cases ran
          | done => rw [unwound] at ran; cases ran
          | stuck => rw [unwound] at ran; cases ran

/-- **A paired raise that no saved handler catches ends both runs with the same exit** (`paired_saved_exit`). -/
theorem PairedRaise.exits {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (raise : PairedRaise runtime source program s t)
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack) {tr : Trace} {final : Final}
    (ends : LiftGuard.sourceStep runtime source s = .done tr final) :
    LiftReverse.StopSite runtime program t (.done tr final) := by
  obtain ⟨ready, setupEvents, left, right, exc, beamProcess, ssaProcess, setup, sourceStep, targetRaise, observe,
    _⟩ := raise.raises
  have ran := sourceStep.symm.trans ends
  cases unwound : unwind beamProcess exc s.frame s.stack with
  | done events value =>
    rw [unwound] at ran
    simp only [TracedStep.prepend, TracedStep.done.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    have savedReady : List.Forall₂ (SavedFramesAgree core program) s.stack ready.stack := by
      rw [setup.stack]; exact saved
    have targetRun := paired_saved_exit savedReady beamProcess ssaProcess exc s.frame ready.frame raise.sourceClear
      (setup.handlers.trans raise.targetClear) unwound
    refine .done (raw := right ++ events) setup.steps setup.silent ?_ ?_
    · rw [targetRaise, targetRun, TracedStep.prepend]
    · simp only [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, observe]
  | next => rw [unwound] at ran; cases ran
  | blocked => rw [unwound] at ran; cases ran
  | stuck => rw [unwound] at ran; cases ran

open BeamcProofs.Top.LiftHopGeneric BeamcProofs.Top.LiftReadPrefix in
open private MatchCommand MatchCommand.ensure MatchCommand.get MatchCommand.skip MatchCommand.tail
  MatchCommand.equal from BeamcProofs.Frontend.DecodeInstructions in
open private bitsFlags from BeamcProofs.Frontend.DecodeInstructions in
/-- **A piece that ends the run raises on both sides.** As the failing branches of `command_step`, with no handler
in the frame. -/
theorem MatchPiecePlacement.command_raise (piecesDecode : PlacementPieces)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (registersAll : BeamcProofs.Top.LiftHopGeneric.RegistersBelow)
    (literalFlags : ∀ (flagsArg sizeArg : beam.BeamArg) (endian : Endian) (signed : Bool) (flags sizeFlag : U32),
      (∃ i, flagsArg = .LiteralRef i) →
      bitsFlags piece.site.context flagsArg = some (endian, signed) →
      FnLift.bs_flags piece.state piece.site.lifted.input flagsArg piece.site.bytecode = ok (.Ok flags) →
      FnLift.bs_default_size_flag piece.state piece.site.lifted.input sizeArg none piece.site.bytecode =
        ok (.Ok sizeFlag) →
      CoreToFullSsa.flagEndian (flags ||| sizeFlag) = endian ∧ (flags ||| sizeFlag).val.testBit 2 = signed)
    (uncaught : piece.state.hstack.val ≠ [] → s.frame.caught = none)
    (processes : { s.process with reds := 0 } = { t.process with reds := 0 })
    {tr : Trace} {final : Final} (exits : LiftGuard.sourceStep runtime folded s = .done tr final) :
    PairedRaise runtime folded program s t := by
  have regs := piece.command_registers registersAll setting stopAt within
  have sizes : ∀ sizeArg, (piece.commands.val[piece.cursor.val + 1]? = some sizeArg ∨
      piece.commands.val[piece.cursor.val + 3]? = some sizeArg) → ArgInRange piece.state sizeArg :=
    fun a h => arg_in_range_of_item (h.elim (regs _ a) (regs _ a))
  have emptyOf : s.frame.handlers = [] → piece.state.hstack.val = [] := by
    intro clear
    by_contra nonempty
    obtain ⟨handler, outer, active⟩ := piece.source_handler nonempty (uncaught nonempty)
    rw [clear] at active
    cases active
  obtain ⟨fail, c, cs, lowered, instruction, failed, decodedCmds, lowerRun, fetched, image⟩ :=
    piece.source_command piecesDecode setting
  obtain ⟨i, nm, rest, dropped, named, _, _, _, args⟩ := Frontend.bsMatchCommands_cons decodedCmds
  have at_ := drop_at dropped
  have tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i) := by simpa using at_ 0
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  have projected := setting.links
  cases c with
  | ensure width unit =>
    have loweredEq := Frontend.bsMatchPiece_ensure lowerRun
    cases unit with
    | some unit =>
      obtain ⟨rfl, w, u, tail, rfl, rfl, rfl⟩ := args
      have sizeAt : piece.commands.val[piece.cursor.val + 1]? = some (.Unsigned w) := by simpa using at_ 1
      have unitAt : piece.commands.val[piece.cursor.val + 2]? = some (.Unsigned u) := by simpa using at_ 2
      obtain ⟨testRun, _, _⟩ := ensure_least_test tagAt named sizeAt unitAt commandRun
      obtain ⟨failure, rfl, _⟩ := piece.fail_pc (test_fail_nonzero testRun) failed
      have sourceAt := fetched
      rw [image, loweredEq] at sourceAt
      simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
        LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
      cases (exec_exits runtime folded s sourceAt exits).1
    | none =>
      obtain ⟨rfl, w, tail, rfl, rfl⟩ := args
      have sizeAt : piece.commands.val[piece.cursor.val + 1]? = some (.Unsigned w) := by simpa using at_ 1
      obtain ⟨testRun, _⟩ := ensure_exactly_test tagAt named sizeAt commandRun
      obtain ⟨failure, rfl, _⟩ := piece.fail_pc (test_fail_nonzero testRun) failed
      have sourceAt := fetched
      rw [image, loweredEq] at sourceAt
      simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
        LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
      cases (exec_exits runtime folded s sourceAt exits).1
  | equal width value =>
    have loweredEq := Frontend.bsMatchPiece_equal lowerRun
    obtain ⟨rfl, a, w, v, tail, rfl, rfl, rfl, small⟩ := args
    have bitsAt : piece.commands.val[piece.cursor.val + 2]? = some (.Unsigned w) := by simpa using at_ 2
    have valueAt : piece.commands.val[piece.cursor.val + 3]? = some (.Unsigned v) := by simpa using at_ 3
    obtain ⟨testRun, _⟩ := equal_test tagAt named bitsAt valueAt small commandRun
    obtain ⟨failure, rfl, _⟩ := piece.fail_pc (test_fail_nonzero testRun) failed
    have sourceAt := fetched
    rw [image, loweredEq] at sourceAt
    simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
    cases (exec_exits runtime folded s sourceAt exits).1
  | skip size =>
    obtain ⟨src, decoded, loweredEq⟩ := Frontend.bsMatchPiece_skip lowerRun
    have sourceAt := fetched
    rw [image, loweredEq] at sourceAt
    simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
    obtain ⟨rfl, tail, rfl⟩ := args
    have sizeAt : piece.commands.val[piece.cursor.val + 1]? = some size := by simpa using at_ 1
    obtain ⟨_, clear, values, exc, p, left, read, eval⟩ := exec_exits runtime folded s sourceAt exits
    have empty := emptyOf clear
    obtain ⟨context, x, contextAt, sizeValue, rfl⟩ := read_snapshot_two read
    have inRange := sizes size (.inl sizeAt)
    obtain ⟨_, afterRead, afterExc, exc', _, readRun, excRun, _, primRun, _⟩ :=
      skip_parts tagAt named sizeAt commandRun
    obtain ⟨rfl, rfl⟩ := LiftLiteral.exc_edge_none
      (by rw [(read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
    have nextEq := prim0_frame primRun
    obtain ⟨litsKept, valuesFit, typesKept⟩ := kept_of_next (piece.command_kept stopAt within commandRun) readRun
      ⟨List.prefix_rfl, rfl⟩ ⟨(congrArg FnLift.val_types nextEq).symm, (congrArg FnLift.new_lits nextEq).symm⟩
      readRun
    exact piece.read_skip_fail projected unique fits empty readRun primRun
      (piece.command_rows stopAt within commandRun) decoded sizeValue contextAt inRange linked litsKept typesKept
      valuesFit sourceAt eval processes
  | tail dst =>
    obtain ⟨d, dstOk, loweredEq⟩ := Frontend.bsMatchPiece_tail lowerRun
    have sourceAt := fetched
    rw [image, loweredEq] at sourceAt
    simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
    obtain ⟨rfl, a, b, tail, rfl⟩ := args
    have dstAt : piece.commands.val[piece.cursor.val + 3]? = some dst := by simpa using at_ 3
    obtain ⟨_, clear, values, exc, p, left, read, eval⟩ := exec_exits runtime folded s sourceAt exits
    obtain ⟨context, contextAt, rfl⟩ := read_snapshot_one read
    have typesFit : piece.state.val_types.val.length < 2 ^ 32 := by
      obtain ⟨typesNext, _, small⟩ := piece.command_kept stopAt within commandRun
      have := ((bs_match_command_grows commandRun).types.trans typesNext).length_le
      omega
    exact piece.tail_fail projected unique fits stopAt within tagAt named dstAt typesFit (emptyOf clear) sourceAt
      contextAt eval processes
  | get binary flagsArg sizeArg unit dst =>
    obtain ⟨nmEq, x', u, tail, rfl, rfl⟩ := args
    have flagsAt : piece.commands.val[piece.cursor.val + 2]? = some flagsArg := by simpa using at_ 2
    have sizeAt : piece.commands.val[piece.cursor.val + 3]? = some sizeArg := by simpa using at_ 3
    have unitAt : piece.commands.val[piece.cursor.val + 4]? = some (.Unsigned u) := by simpa using at_ 4
    have dstAt : piece.commands.val[piece.cursor.val + 5]? = some dst := by simpa using at_ 5
    have inRange := sizes sizeArg (.inr sizeAt)
    cases binary with
    | true =>
      subst nmEq
      obtain ⟨_, _, _, _, afterRead, afterExc, afterPrim, exc', _, _, readRun, excRun, primRun, writeRun, _,
        unitFits⟩ := binary_parts tagAt (by simpa using named) flagsAt sizeAt unitAt dstAt commandRun
      obtain ⟨src, d, decoded, dstOk, loweredEq⟩ := Frontend.bsMatchPiece_binary lowerRun
      have sourceAt := fetched
      rw [image, loweredEq] at sourceAt
      simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
        LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
      obtain ⟨_, clear, values, exc, p, left, read, eval⟩ := exec_exits runtime folded s sourceAt exits
      have empty := emptyOf clear
      obtain ⟨context, x, contextAt, sizeValue, rfl⟩ := read_snapshot_two read
      obtain ⟨rfl, rfl⟩ := LiftLiteral.exc_edge_none
        (by rw [(read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
      have castEq : (UScalar.cast .U32 u).val = u.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by simpa using unitFits)
      rw [← castEq] at sourceAt eval
      obtain ⟨litsKept, valuesFit, typesKept⟩ := kept_of_next (piece.command_kept stopAt within commandRun) readRun
        (prim1_kept primRun) (write_kept writeRun) readRun
      exact piece.read_prim_fail projected unique fits empty (fun _ _ _ lowered => get_binary_lowered lowered) readRun
        primRun writeRun (piece.command_rows stopAt within commandRun) decoded sizeValue contextAt inRange linked
        litsKept typesKept valuesFit sourceAt eval processes
    | false =>
      subst nmEq
      obtain ⟨flagsW, sizeFlagW, _, _, afterRead, afterExc, afterPrim, exc', flagsRunW, sizeFlagRunW, readRun, excRun,
        primRun, writeRun, _, unitFits⟩ :=
        integer_parts tagAt (by simpa using named) flagsAt sizeAt unitAt dstAt commandRun
      obtain ⟨endian, signed, src, d, flagsOk, decoded, dstOk, loweredEq⟩ := Frontend.bsMatchPiece_integer lowerRun
      have sourceAt := fetched
      rw [image, loweredEq] at sourceAt
      simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
        LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
      obtain ⟨_, clear, values, exc, p, left, read, eval⟩ := exec_exits runtime folded s sourceAt exits
      have empty := emptyOf clear
      obtain ⟨context, x, contextAt, sizeValue, rfl⟩ := read_snapshot_two read
      obtain ⟨rfl, rfl⟩ := LiftLiteral.exc_edge_none
        (by rw [(read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
      have castEq : (UScalar.cast .U32 u).val = u.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by simpa using unitFits)
      have both : CoreToFullSsa.flagEndian (flagsW ||| sizeFlagW) = endian ∧
          (flagsW ||| sizeFlagW).val.testBit 2 = signed := by
        by_cases literal : ∃ i, flagsArg = .LiteralRef i
        · exact literalFlags flagsArg sizeArg endian signed flagsW sizeFlagW literal flagsOk flagsRunW sizeFlagRunW
        · exact integer_flags_agree (fun i h => literal ⟨i, h⟩) flagsOk flagsRunW sizeFlagRunW
      obtain ⟨endianEq, signedEq⟩ := both
      rw [← castEq, ← endianEq, ← signedEq] at sourceAt eval
      obtain ⟨litsKept, valuesFit, typesKept⟩ := kept_of_next (piece.command_kept stopAt within commandRun) readRun
        (prim1_kept primRun) (write_kept writeRun) readRun
      exact piece.read_prim_fail projected unique fits empty (fun _ _ _ lowered => get_integer_lowered lowered) readRun
        primRun writeRun (piece.command_rows stopAt within commandRun) decoded sizeValue contextAt inRange linked
        litsKept typesKept valuesFit sourceAt eval processes

open BeamcProofs.Top.LiftHopGeneric BeamcProofs.Top.LiftReadPrefix in
/-- **A piece of a `bs_match` that ends the run is a stop site.** -/
theorem MatchPiecePlacement.stops (piecesDecode : PlacementPieces) (insideAll : PlacementInsideAll)
    (uniqueIds : UniqueIds) (placementFits : PlacementFits)
    (registersAll : BeamcProofs.Top.LiftHopGeneric.RegistersBelow)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : State World} (agree : StatesAgree core program s t) (piece : MatchPiecePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (caughtInv : LiftCaughtAtHead.CaughtInv folded s) {tr : Trace} {final : Final}
    (exits : LiftGuard.sourceStep runtime folded s = .done tr final) :
    LiftReverse.StopSite runtime program t (.done tr final) := by
  obtain ⟨stop, stopAt, within⟩ := piece.inside piecesDecode insideAll setting
  exact (piece.command_raise piecesDecode setting (uniqueIds core real)
    (placementFits runtime core real program folded _ _ setting piece.site) stopAt within linked registersAll
    (piece.literal_flags setting linked.literals) (fun _ => piece.uncaught_of_inv piecesDecode setting caughtInv)
    agree.process exits).exits agree.saved exits

end BeamcProofs.Sim.BeamToSsa.LiftMixed
