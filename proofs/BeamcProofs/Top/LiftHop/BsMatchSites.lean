import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHop.BsMatchTest
import BeamcProofs.Sim.BeamToSsa.LiftBsMatchDecode
import BeamcProofs.Top.LiftHopShared
import BeamcProofs.Sim.BeamToSsa.LiftBsMatchSemantics

/-!
G4-bsmatch: a `bs_match` piece as a continuing site. The lifter's command loop and the reference
decoder read the command list in the same steps (`command_aligned`), so the piece's cursor stands on
the command the source's piece lowers.
-/

set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (ensure_least_test ensure_exactly_test equal_test integer_parts
  binary_parts skip_parts tail_parts)

open private primitiveBlock continuation_none from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private MatchCommand MatchCommand.ensure MatchCommand.get MatchCommand.skip MatchCommand.tail
  MatchCommand.equal from BeamcProofs.Frontend.DecodeInstructions

/-- **One command, read the same way.** The lifter's command at cursor `k` and the reference decoder's
first command of the list from `k` take the same operands: the lifter's next cursor is where the
decoder reads the remaining commands. -/
theorem command_aligned {state next : FnLift} {input : LiftInput} {commands : Slice beam.BeamArg}
    {k k' : Usize} {ctx : ssa.ValId} {fail : U32} {idx : Usize}
    {c : Frontend.BsMatchCommand} {cs : List Frontend.BsMatchCommand}
    (run : FnLift.lift_bs_match_command state input commands k ctx fail idx = ok (.Ok k', next))
    (decoded : Frontend.bsMatchCommands input.m (commands.val.drop k.val) = some (c :: cs)) :
    Frontend.bsMatchCommands input.m (commands.val.drop k'.val) = some cs := by
  obtain ⟨i, nm, rest, dropEq, named, _, _, more, args⟩ := Frontend.bsMatchCommands_cons decoded
  have at_ : ∀ j, commands.val[k.val + j]? = (beam.BeamArg.Atom i :: rest)[j]? := by
    intro j
    rw [← dropEq, List.getElem?_drop]
  have tagAt : commands.val[k.val]? = some (.Atom i) := by simpa using at_ 0
  have restEq : ∀ n, commands.val.drop (k.val + 1 + n) = rest.drop n := by
    intro n
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_drop, List.getElem?_drop, show k.val + 1 + n + j = k.val + (n + j + 1) by omega, at_]
    simp
  suffices cursor : k'.val = k.val + 1 + Frontend.bsCmdWidth nm by
    rw [cursor, restEq]
    exact more
  cases c with
  | ensure width unit =>
    cases unit with
    | some u =>
      obtain ⟨rfl, w, u', tail, rfl, _, _⟩ := args
      have := (ensure_least_test tagAt named (by simpa using at_ 1) (by simpa using at_ 2) run).2.1
      simp only [Frontend.bsCmdWidth, ite_true]
      omega
    | none =>
      obtain ⟨rfl, w, tail, rfl, _⟩ := args
      have := (ensure_exactly_test tagAt named (by simpa using at_ 1) run).2
      simp [Frontend.bsCmdWidth]
      omega
  | get binary flags size unit dst =>
    obtain ⟨nameEq, x, u, tail, rfl, _⟩ := args
    cases binary with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at nameEq
      subst nameEq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, this, _⟩ := integer_parts tagAt named (by simpa using at_ 2)
        (by simpa using at_ 3) (by simpa using at_ 4) (by simpa using at_ 5) run
      simp [Frontend.bsCmdWidth]
      omega
    | true =>
      simp only [ite_true] at nameEq
      subst nameEq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, this, _⟩ := binary_parts tagAt named (by simpa using at_ 2)
        (by simpa using at_ 3) (by simpa using at_ 4) (by simpa using at_ 5) run
      simp [Frontend.bsCmdWidth]
      omega
  | skip size =>
    obtain ⟨rfl, tail, rfl⟩ := args
    obtain ⟨_, _, _, _, _, _, _, _, _, this⟩ := skip_parts tagAt named (by simpa using at_ 1) run
    simp [Frontend.bsCmdWidth]
    omega
  | tail dst =>
    obtain ⟨rfl, a, b, tail, rfl⟩ := args
    obtain ⟨_, _, _, _, _, _, _, this⟩ := tail_parts tagAt named (by simpa using at_ 3) run
    simp [Frontend.bsCmdWidth]
    omega
  | equal width value =>
    obtain ⟨rfl, a, w, v, tail, rfl, _, _, small⟩ := args
    have := (equal_test tagAt named (by simpa using at_ 2) (by simpa using at_ 3) small run).2
    simp [Frontend.bsCmdWidth]
    omega

/-- **A run of commands, read the same way.** After `n` lifted commands from a cursor where the
decoder reads `cmds`, the decoder reads the commands past the first `n`. -/
theorem BsMatchCommands.aligned {input : LiftInput} {commands : Slice beam.BeamArg} {context : ssa.ValId}
    {fail : U32} {index : Usize} {first last : FnLift × Usize} {n : Nat}
    (chain : BsMatchCommands input commands context fail index first n last)
    {cmds : List Frontend.BsMatchCommand}
    (decoded : Frontend.bsMatchCommands input.m (commands.val.drop first.2.val) = some cmds) :
    Frontend.bsMatchCommands input.m (commands.val.drop last.2.val) = some (cmds.drop n) := by
  induction chain generalizing cmds with
  | nil => simpa using decoded
  | cons inside step _ ih =>
    cases cmds with
    | nil =>
      have empty := Frontend.bsMatchCommands_eq_nil decoded
      simp only [List.drop_eq_nil_iff] at empty
      omega
    | cons c cs =>
      simpa using ih (command_aligned step decoded)

/-- **The source at a piece is the command under the cursor** (`PlacementPieces` at a piece). The
reference front end lowered the `bs_match` to the context snapshot and one piece per decoded command;
the piece's source pc is `done + 1` pieces past the instruction's, and the decoder reads the command
list from the piece's cursor as the lifter does (`BsMatchCommands.aligned`). So the folded source at
the piece is the image of the lowered command `c` that the decoder reads at the cursor. -/
theorem MatchPiecePlacement.source_command (piecesDecode : BeamcProofs.Top.LiftHopGeneric.PlacementPieces)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : BeamcProofs.Top.LiftHopGeneric.RealLift core} {program : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram}
    (setting : BeamcProofs.Top.LiftHopGeneric.Setting runtime core real program folded)
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame) :
    ∃ (fail : Option Nat) (c : Frontend.BsMatchCommand) (cs : List Frontend.BsMatchCommand)
      (lowered : FullBeam.Instr) (instruction : LiftGuard.SourceInstruction),
      piece.site.context.failTarget piece.failArg = some fail ∧
      Frontend.bsMatchCommands piece.site.lifted.input.m (piece.commands.val.drop piece.cursor.val) =
        some (c :: cs) ∧
      Frontend.bsMatchPiece piece.site.context fail c = some lowered ∧
      folded.fetch s.frame.point = some instruction ∧
      BeamcProofs.Top.LiftHopGeneric.SourceImage real s.frame.point (.reference lowered) instruction := by
  obtain ⟨ins, pieces, insAt, lowerRun, _, image⟩ :=
    piecesDecode runtime core real program folded ⟨piece.sourceStart, s.stack, s.process⟩
      ⟨piece.targetStart, t.stack, t.process⟩ setting piece.site
  rw [piece.fetched] at insAt
  obtain rfl := Option.some.inj insAt
  have op : piece.instruction.opcode.val = 182 := by rw [piece.opcode]; rfl
  obtain ⟨lowered, lowering, rfl⟩ := LiftGuard.lowerSource_bsMatch op lowerRun
  obtain ⟨failArg', contextArg', list, fail, src, cmds, rest, args, failed, _, decoded, piecesRun, rfl⟩ :=
    Frontend.lowerInstruction_bsMatch op lowering
  rw [piece.arguments] at args
  simp only [List.cons.injEq, and_true] at args
  obtain ⟨rfl, _, commandsEq⟩ := args
  have listed := piece.commandList
  rw [commandsEq] at listed
  have sameList : piece.commands.val = list.val := by
    rw [← Result.ok_injective listed]
    exact BeamcProofs.Ssa.deref_val _
  rw [piece.site.sameModule, ← sameList] at decoded
  have aligned := piece.emitted.aligned (cmds := cmds) (by simpa using decoded)
  cases tailEq : cmds.drop piece.done with
  | nil =>
    rw [tailEq] at aligned
    have empty := Frontend.bsMatchCommands_eq_nil aligned
    simp only [List.drop_eq_nil_iff] at empty
    have := piece.pending
    omega
  | cons c cs =>
    rw [tailEq] at aligned
    have cAt : cmds[piece.done]? = some c := by
      have := congrArg List.head? tailEq
      simpa [List.head?_drop] using this
    obtain ⟨r, rAt, rRun⟩ := BeamcProofs.Top.LiftB0MapSite.mapM_getElem piecesRun cAt
    obtain ⟨instruction, fetched, imaged⟩ := image (piece.done + 1) (.reference r) (by simp [rAt])
    refine ⟨fail, c, cs, r, instruction, failed, aligned, rRun, ?_, ?_⟩
    · rw [piece.sourcePoint]; exact fetched
    · rw [piece.sourcePoint]; exact imaged

/-! ### The linked test rows of the three test commands -/

theorem oneValue_val (value : ssa.ValId) : (LiftLiteral.oneValue value).val = [value] := rfl

/-- **`=:=`'s linked row**: the raw-Boolean test of the big-endian literal (`testPrim`). -/
theorem equal_body {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {cond context : ssa.ValId} {bits value : U64} {instruction : ssa.SsaInstr}
    {body : LiftSsaExt.Block}
    (made : ssa.lift.result_primitive cond (.BsEqual (UScalar.cast .U32 bits) value) (LiftLiteral.oneValue context)
      none = ok instruction)
    (condType : f.val_types.val[cond.val]? = some .Bool)
    (lowered : program.lowerInstr (.ofProgram core) f base entry instruction (CoreToFullSsa.programLink (funIndex := funIndex) core) =
      some body) :
    LiftSsaExt.PrimitiveBlock
      (.test (.bsMatchBits (BitSlice.encodeInteger .big (UScalar.cast .U32 bits).val value.val)) false)
      [CoreToFullSsa.operand entry context] [CoreToFullSsa.slot entry cond] none body := by
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec made
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    simp [LiftSsaExt.instr, LiftSsaExt.callEdge, primitiveBlock, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.testPrim, LiftSsaExt.boolRep, outputs, condType, continuation_none, oneValue_val] at lowered
    subst lowered
    exact .extended _ _ _ _

/-- **`ensure_exactly`'s linked row**: the tail test (`bsTestTail`, the row of `BS_TEST_TAIL2`). -/
theorem ensure_exactly_body {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {cond context : ssa.ValId} {width : U64} {instruction : ssa.SsaInstr}
    {body : LiftSsaExt.Block}
    (made : ssa.lift.result_primitive cond (.BsEnsureExactly width) (LiftLiteral.oneValue context) none =
      ok instruction)
    (condType : f.val_types.val[cond.val]? = some .Bool)
    (lowered : program.lowerInstr (.ofProgram core) f base entry instruction (CoreToFullSsa.programLink (funIndex := funIndex) core) =
      some body) :
    LiftSsaExt.PrimitiveBlock (.bsTestTail width.val) [CoreToFullSsa.operand entry context]
      [CoreToFullSsa.slot entry cond] none body := by
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec made
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    simp [LiftSsaExt.instr, LiftSsaExt.callEdge, primitiveBlock, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.primitiveWithOperands, LiftSsaExt.prim, outputs, continuation_none, oneValue_val,
      CoreToFullSsa.boxedFor, condType] at lowered
    subst lowered
    exact .extended _ _ _ _

/-- **`ensure_at_least`'s linked row**: the reference `bsEnsureAtLeast` with a raw-Boolean result. -/
theorem ensure_least_body {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {cond context : ssa.ValId} {bits : U64} {unit : U32}
    {instruction : ssa.SsaInstr} {body : LiftSsaExt.Block}
    (made : ssa.lift.result_primitive cond (.BsEnsureAtLeast bits unit) (LiftLiteral.oneValue context) none =
      ok instruction)
    (condType : f.val_types.val[cond.val]? = some .Bool)
    (lowered : program.lowerInstr (.ofProgram core) f base entry instruction (CoreToFullSsa.programLink (funIndex := funIndex) core) =
      some body) :
    LiftSsaExt.PrimitiveBlock (.reference (.bsEnsureAtLeast bits.val unit.val false))
      [CoreToFullSsa.operand entry context] [CoreToFullSsa.slot entry cond] none body := by
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec made
  have row := CoreToFullSsa.instr_bsEnsureAtLeast_bool (f := f) (base := base) (entry := entry)
    (link := CoreToFullSsa.programLink (funIndex := funIndex) core) (bits := bits) (unit := unit) outputs (oneValue_val context)
  have boxed : CoreToFullSsa.boxedFor f [cond] = false := by simp [CoreToFullSsa.boxedFor, condType]
  rw [boxed] at row
  cases program with
  | reference old =>
    simp only [LiftSsaExt.Program.lowerInstr, row, Option.map_some, Option.some.injEq] at lowered
    subst lowered
    exact .reference _ _ _ _
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    simp [LiftSsaExt.instr, LiftSsaExt.callEdge, row, primitiveBlock, LiftSsaExt.rawFailure] at lowered
    subst lowered
    exact .reference _ _ _ _

/-! ### Test commands that keep the process (`ensure_at_least`, `ensure_exactly`) -/

/-- A continuing source step of a primitive on the context snapshot read the snapshot and did not
find the primitive malformed. -/
theorem test_source_facts {World : Type} (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s : State World) {P : Prim} {dsts : List Nat} {fail : Option Nat} {tr : Trace} {s' : State World}
    (fetched : source.fetch s.frame.point = some (.reference (.exec P [.reg 2048] dsts fail)))
    (step : LiftGuard.sourceStep runtime source s = .next tr s') :
    ∃ v, s.frame.regs 2048 = some v ∧ P.eval runtime s.currentModule s.process [v] ≠ .malformed := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at step
  cases read : s.frame.regs 2048 with
  | none => simp [FullBeam.exec, FullBeam.Src.read, read] at step
  | some v =>
    refine ⟨v, rfl, fun bad => ?_⟩
    simp [FullBeam.exec, FullBeam.Src.read, read, bad] at step

/-- The source step of a test on the context snapshot: it advances when the test holds and jumps
to the fail label when it does not, keeping the process. -/
theorem bs_test_source_step {World : Type} (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s : State World) {P : Prim} {failure : Nat} {v : FullVal} {b : Bool} {exc : Exception}
    (fetched : source.fetch s.frame.point = some (.reference (.exec P [.reg 2048] [] (some failure))))
    (read : s.frame.regs 2048 = some v)
    (eval : P.eval runtime s.currentModule s.process [v] =
      if b then .values [] s.process else .failed exc s.process) :
    LiftGuard.sourceStep runtime source s = if b then .next [] s.advance else jump runtime s failure := by
  have nilPrepend : ∀ x : TracedStep (State World), x.prepend [] = x := fun x => by cases x <;> rfl
  rw [LiftGuard.source_fetch_reference runtime source s fetched]
  cases b <;>
    simp [FullBeam.exec, FullBeam.Src.read, read, eval, RegFile.writeMany, nilPrepend, State.withRegs,
      State.advance, State.atPc]

/-- **A test command that keeps the process, at a piece** (`test_step` with the source decided). The
source tests the context snapshot with `P`, failing to `failure`; the linked row is `top` on the
context, and both answer alike on every operand the source does not find malformed (`agree`). -/
theorem MatchPiecePlacement.test_command_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    {op : ssa.PrimOp} {k' : Usize} {next : FnLift}
    (commandRun : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (testRun : FnLift.test piece.state piece.site.lifted.input op (LiftLiteral.oneValue piece.context) piece.fail
      piece.site.bytecode = ok (.Ok (), next))
    {top : LiftSsaExt.Primitive}
    (lowers : ∀ (cond : ssa.ValId) (instruction : ssa.SsaInstr) (body : LiftSsaExt.Block),
      ssa.lift.result_primitive cond op (LiftLiteral.oneValue piece.context) none = ok instruction →
      piece.site.fn.val_types.val[cond.val]? = some .Bool →
      program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val instruction
        (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      LiftSsaExt.PrimitiveBlock top [CoreToFullSsa.operand piece.site.entry.params.val piece.context]
        [CoreToFullSsa.slot piece.site.entry.params.val cond] none body)
    {P : Prim} {failure : Nat}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec P [.reg 2048] [] (some failure))))
    (agree : ∀ v, P.eval runtime s.currentModule s.process [v] ≠ .malformed → ∃ b : Bool,
      top.eval runtime t.currentModule t.process [v] = .values [.bool b] t.process [] ∧
      P.eval runtime s.currentModule s.process [v] =
        if b then .values [] s.process else .failed LiftBsMatch.badargError s.process)
    (failPc : piece.site.context.pc piece.fail.val = some failure)
    (failLands : piece.FailLands program)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      k'.val < piece.commands.val.length)
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (processes : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  intro tr s' step
  obtain ⟨v, read, notMalformed⟩ := test_source_facts runtime source s sourceAt step
  obtain ⟨b, targetEval, sourceEval⟩ := agree v notMalformed
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context].mapM
      (FullSsa.Operand.read t.frame.regs) = some [v] := by
    simp [CoreToFullSsa.operand, FullSsa.Operand.read, ← piece.snapshot, read]
  exact piece.test_step (sourceProcess := s.process) (targetProcess := t.process) projected unique fits stopAt
    within commandRun testRun (fun _ _ made => by obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec made; rfl)
    lowers targetRead targetEval (bs_test_source_step runtime source s sourceAt read sourceEval)
    failPc failLands lastPc saved (by simp only [ite_self]; exact processes) tr s' step

/-- **`ensure_exactly` at a piece.** -/
theorem MatchPiecePlacement.ensure_exactly_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) {k' : Usize} {next : FnLift}
    (commandRun : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    {i : U32} {w : U64} (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "ensure_exactly")
    (sizeAt : piece.commands.val[piece.cursor.val + 1]? = some (.Unsigned w))
    {failure : Nat}
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (.bsEnsure w.val none) [.reg 2048] [] (some failure))))
    (failPc : piece.site.context.pc piece.fail.val = some failure)
    (failLands : piece.FailLands program)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      k'.val < piece.commands.val.length)
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (processes : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨testRun, _⟩ := ensure_exactly_test tagAt named sizeAt commandRun
  have heaps : s.process.heap = t.process.heap := by
    have same := congrArg (fun p : Process World => p.heap) processes
    exact same
  exact piece.test_command_step projected unique fits stopAt within commandRun testRun
    (fun _ _ _ made condType lowered => ensure_exactly_body made condType lowered) sourceAt
    (fun v notMalformed => by
      obtain ⟨a, ctx, rfl, live⟩ := LiftBsMatch.bsEnsure_live_of runtime _ notMalformed
      have liveT : t.process.heap[a]? = some ctx := by rw [← heaps]; exact live
      exact ⟨ctx.remaining == w.val,
        by simpa [LiftSsaExt.Primitive.eval] using (LiftBsMatch.ensureExactly_live runtime t.currentModule liveT).1,
        (LiftBsMatch.ensureExactly_live runtime s.currentModule live).2⟩)
    failPc failLands lastPc saved processes

/-- **`ensure_at_least` at a piece.** The lifter accepts only a unit that fits `u32` (`uarg32`). -/
theorem MatchPiecePlacement.ensure_least_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) {k' : Usize} {next : FnLift}
    (commandRun : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    {i : U32} {w u : U64} (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "ensure_at_least")
    (sizeAt : piece.commands.val[piece.cursor.val + 1]? = some (.Unsigned w))
    (unitAt : piece.commands.val[piece.cursor.val + 2]? = some (.Unsigned u))
    {failure : Nat}
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (.bsEnsure w.val (some u.val)) [.reg 2048] [] (some failure))))
    (failPc : piece.site.context.pc piece.fail.val = some failure)
    (failLands : piece.FailLands program)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      k'.val < piece.commands.val.length)
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (processes : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨testRun, _, unitFits⟩ := ensure_least_test tagAt named sizeAt unitAt commandRun
  have heaps : s.process.heap = t.process.heap := by
    have same := congrArg (fun p : Process World => p.heap) processes
    exact same
  have castEq : (UScalar.cast .U32 u).val = u.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simpa using unitFits)
  exact piece.test_command_step projected unique fits stopAt within commandRun testRun
    (fun _ _ _ made condType lowered => ensure_least_body made condType lowered) sourceAt
    (fun v notMalformed => by
      obtain ⟨a, ctx, rfl, live⟩ := LiftBsMatch.bsEnsure_live_of runtime _ notMalformed
      have liveT : t.process.heap[a]? = some ctx := by rw [← heaps]; exact live
      have target := (LiftBsMatch.ensureAtLeast_live runtime t.currentModule (width := w.val)
        (unit := (UScalar.cast .U32 u).val) liveT).1
      have sourceSide := (LiftBsMatch.ensureAtLeast_live runtime s.currentModule (width := w.val)
        (unit := u.val) live).2
      rw [castEq] at target
      exact ⟨_, by simpa [LiftSsaExt.Primitive.eval, castEq] using target, sourceSide⟩)
    failPc failLands lastPc saved processes

/-! ### `=:=`: a test that advances the match context when it holds -/

/-- The source step of a test on the context snapshot that may update the process: it advances on
the returned process when the test holds and jumps to the fail label, keeping the process, when it
does not. -/
theorem bs_test_source_step_process {World : Type} (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s : State World) {P : Prim} {failure : Nat} {v : FullVal} {b : Bool} {exc : Exception}
    {sourceProcess : Process World}
    (fetched : source.fetch s.frame.point = some (.reference (.exec P [.reg 2048] [] (some failure))))
    (read : s.frame.regs 2048 = some v)
    (eval : P.eval runtime s.currentModule s.process [v] =
      if b then .values [] sourceProcess else .failed exc s.process) :
    LiftGuard.sourceStep runtime source s =
      if b then .next [] { s.advance with process := sourceProcess } else jump runtime s failure := by
  have nilPrepend : ∀ x : TracedStep (State World), x.prepend [] = x := fun x => by cases x <;> rfl
  rw [LiftGuard.source_fetch_reference runtime source s fetched]
  cases b <;>
    simp [FullBeam.exec, FullBeam.Src.read, read, eval, RegFile.writeMany, nilPrepend, State.withRegs,
      State.advance, State.atPc]

/-- **`=:=` at a piece.** The source's `bsMatchBits` of the big-endian literal and the linked raw
Boolean test of the same literal take the same bits from the same live context: when they match, both
advance the context alike (the processes still agree up to `reds`); otherwise (including an operand
that is no live context) both keep the process and the source jumps to the fail label. -/
theorem MatchPiecePlacement.equal_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) {k' : Usize} {next : FnLift}
    (commandRun : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    {i : U32} {w value : U64} (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "=:=")
    (bitsAt : piece.commands.val[piece.cursor.val + 2]? = some (.Unsigned w))
    (valueAt : piece.commands.val[piece.cursor.val + 3]? = some (.Unsigned value)) (small : w.val ≤ 64)
    {failure : Nat}
    (sourceAt : source.fetch s.frame.point = some (.reference
      (.exec (.bsMatchBits (BitSlice.encodeInteger .big w.val value.val)) [.reg 2048] [] (some failure))))
    (failPc : piece.site.context.pc piece.fail.val = some failure)
    (failLands : piece.FailLands program)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      k'.val < piece.commands.val.length)
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (processes : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨testRun, _⟩ := equal_test tagAt named bitsAt valueAt small commandRun
  intro tr s' step
  obtain ⟨v, read, _⟩ := test_source_facts runtime source s sourceAt step
  have heaps : s.process.heap = t.process.heap := by
    have same := congrArg (fun p : Process World => p.heap) processes
    exact same
  let expected := BitSlice.encodeInteger .big w.val value.val
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context].mapM
      (FullSsa.Operand.read t.frame.regs) = some [v] := by
    simp [CoreToFullSsa.operand, FullSsa.Operand.read, ← piece.snapshot, read]
  have finish : ∀ (b : Bool) (sp tp : Process World),
      Prim.eval runtime s.currentModule s.process (.bsMatchBits expected) [v] =
        (if b then .values [] sp else .failed LiftBsMatch.badargError s.process) →
      (LiftSsaExt.Primitive.test (.bsMatchBits expected) false).eval runtime t.currentModule t.process [v] =
        .values [.bool b] tp [] →
      { (if b then sp else s.process) with reds := 0 } = { tp with reds := 0 } →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
    intro b sp tp sEval tEval procs
    exact piece.test_step (sourceProcess := sp) (targetProcess := tp) projected unique fits stopAt within
      commandRun testRun (fun _ _ made => by obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec made; rfl)
      (fun _ _ _ made condType lowered => by
        have shape := equal_body made condType lowered
        rwa [LiftBsMatch.bsEqual_width small] at shape)
      targetRead tEval (bs_test_source_step_process runtime source s sourceAt read sEval)
      failPc failLands lastPc saved procs tr s' step
  rcases LiftBsMatch.bsMatchBits_pair runtime s.currentModule t.currentModule heaps expected v with
    ⟨a, rest, sourceEval, targetEval⟩ | ⟨sourceEval, targetEval⟩
  · refine finish true { s.process with heap := s.process.heap.set! a rest }
      { t.process with heap := t.process.heap.set! a rest } (by rw [sourceEval]; rfl) ?_
      (congrArg (fun p : Process World => { p with heap := p.heap.set! a rest }) processes)
    simp [LiftSsaExt.Primitive.eval, FullSsa.ExtPrim.eval, targetEval]
  · refine finish false s.process t.process (by rw [sourceEval]; rfl) ?_ processes
    simp [LiftSsaExt.Primitive.eval, FullSsa.ExtPrim.eval, targetEval]

end BeamcProofs.Sim.BeamToSsa.LiftMixed
