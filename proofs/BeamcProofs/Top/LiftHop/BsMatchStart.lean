import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftReadPrefix
import BeamcProofs.Top.LiftHopShared
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows
import BeamcProofs.Sim.BeamToSsa.LiftBsMatchEmission
import BeamcProofs.Sim.BeamToSsa.LiftBsMatchSource
import BeamcProofs.Sim.BeamToSsa.LiftFrameAdvance

/-!
**`bs_match` entry (G4-bsmatch; the former `PIECES-MATCH` row).** At a frame placement on a `bs_match` (opcode 182)
the reference source runs the context snapshot `move Context → 2048`; the lifter only reads the
context (`FnLift.read`, at most one silent linked move, `read_prefix`). `matchPiece_start` gives the
last premise of `LocalStepSite.movePiece`: after the read prefix the pair stands on the first command
piece (`PendingPieces.matchPiece`, `done = 0`), or, for an empty command list, at the placement of
the next bytecode (`FrameSite`).

Explicit premises not derived here (owners):
* `layout` (G3b `LayoutYBelow`, Front C): `nx ≤ 1026` and `ny ≤ 1024`, so slot 2048 is no mapped register;
* `kept` (F-A, shared `Keeps` prefix fields): the read state's types and literals survive to the
  installed function; `valuesFit` (`READ-WIDTH`, F-A);
* `linked` (read_prefix's open premise, C3);
* `inRange` (G3b `RegistersBelow`), `stopAt` / `within` (G3b `PlacementInsideAll`),
  `offsetsNext` (G3b `InBlockWidth`), `fits` (G3b `PlacementFits`), `unique` (G3b `UniqueIds`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Grows Keeps Names count frozen_refl)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open Spec FullMachine

/-- One lifted `bs_match` command only extends the emitter state. -/
theorem bs_match_command_grows {state next : FnLift} {input : LiftInput} {commands : Slice beam.BeamArg}
    {k : Usize} {context : ssa.ValId} {fail : U32} {index : Usize}
    {out : _}
    (run : FnLift.lift_bs_match_command state input commands k context fail index = ok (out, next)) :
    Grows state next := by
  have start (floor : Nat) (names : Names floor (count state) state.regs.val) : Keeps floor state state :=
    ⟨rfl, le_refl _, .refl _, ⟨names, rfl⟩, rfl, rfl, frozen_refl state, List.prefix_rfl, List.prefix_rfl⟩
  have wide : Names (2 ^ 32) (count state) state.regs.val := by
    intro _ id _
    have : id.val < 2 ^ 32 := by scalar_tac
    omega
  have kept : ∀ floor, Keeps floor state state → Keeps floor state next := fun floor held =>
    (LiftEmissionGrowth.Worker.lift_bs_match_command state input commands k context fail index held _ run).1
  obtain ⟨lay, values, rows, ⟨_, width⟩, params, numbers, frozen, types, lits⟩ := kept _ (start _ wide)
  exact ⟨lay, values, rows, fun floor names => (kept floor (start floor names)).names, params, numbers, frozen,
    types, lits, width⟩

/-- A chain of lifted `bs_match` commands only extends the emitter state. -/
theorem BsMatchCommands.grows {input : LiftInput} {commands : Slice beam.BeamArg} {context : ssa.ValId}
    {fail : U32} {index : Usize} {first last : FnLift × Usize} {count : Nat}
    (chain : BsMatchCommands input commands context fail index first count last) : Grows first.1 last.1 := by
  induction chain with
  | nil => exact .refl _
  | cons _ step _ ih => exact (bs_match_command_grows step).trans ih

/-- An empty command list runs no command. -/
theorem BsMatchCommands.empty {input : LiftInput} {commands : Slice beam.BeamArg} {context : ssa.ValId}
    {fail : U32} {index : Usize} {first last : FnLift × Usize} {count : Nat}
    (chain : BsMatchCommands input commands context fail index first count last)
    (empty : commands.val = []) : count = 0 ∧ last = first := by
  cases chain with
  | nil => exact ⟨rfl, rfl⟩
  | cons inside _ _ => simp [empty] at inside

/-- Writing the snapshot slot 2048 keeps the register relation: it is neither an X slot
(`nx ≤ 1026`) nor a Y slot `1024 + i` (`i < ny ≤ 1024`). -/
theorem registers_write_snapshot {state : FnLift} {entry : List ssa.ValId} {source target : RegFile}
    (agree : LiftFrame.RegistersAgree state entry source target)
    (nx : state.lay.nx.val ≤ 1026) (ny : state.lay.ny.val ≤ 1024) (value : FullVal) :
    LiftFrame.RegistersAgree state entry (source.write 2048 value) target := by
  have notX : ∀ i, i < state.lay.nx.val → (2048 = i) = False := fun i below => by
    simp only [eq_iff_iff, iff_false]; omega
  have notY : ∀ i, i < state.lay.ny.val → (2048 = 1024 + i) = False := fun i below => by
    simp only [eq_iff_iff, iff_false]; omega
  have notF : ∀ i, (2048 = 2049 + i) = False := fun i => by simp only [eq_iff_iff, iff_false]; omega
  refine ⟨fun i below id bound => ?_, fun i below id bound => ?_, fun i below id bound => ?_,
    fun i below id bound => ?_, fun i below id bound => ?_, fun i below id bound => ?_⟩
  · simp only [RegFile.write, notX i below, ite_false]
    exact agree.x_agree i below id bound
  · simp only [RegFile.write, notY i below, ite_false]
    exact agree.y_agree i below id bound
  · simp only [RegFile.write, notX i below, ite_false]
    exact agree.x_defined i below id bound
  · simp only [RegFile.write, notY i below, ite_false]
    exact agree.y_defined i below id bound
  · simp only [RegFile.write, notF i, ite_false]
    exact agree.f_agree i below id bound
  · simp only [RegFile.write, notF i, ite_false]
    exact agree.f_defined i below id bound

end BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Top.LiftReadPrefix

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftBranchTrace (Prefix)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed

variable {World : Type}

set_option maxHeartbeats 1000000

/-- The context operand of a placed `bs_match`, as `RegisterBelow` / `ArgInRange` see it. -/
private theorem argInRange_of_below {state : FnLift} {arg : beam.BeamArg}
    (below : LiftHopGeneric.RegisterBelow state.lay arg) : ArgInRange state arg := by
  cases arg <;> simp_all [LiftHopGeneric.RegisterBelow, ArgInRange]

/-- **`matchPiece_start` (G4-bsmatch).** At a frame placement on a `bs_match` whose snapshot
`move Context → 2048` reads `value`, the linked target runs the context read's silent prefix to
`ready`, after which the pair with the snapshot written stands on the first command piece, or at
the next bytecode's placement when the command list is empty. This is the last premise of
`LocalStepSite.movePiece`. -/
theorem matchPiece_start {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (fetched : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 182#u16)
    {lowered : List FullBeam.Instr}
    (lowering : Frontend.lowerInstruction site.context s.frame.point.pc ins = some lowered)
    {src : FullBeam.Src} (head : lowered.head? = some (.exec .move [src] [2048]))
    {value : FullVal} (read : src.read s.frame.regs = some value)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offsetsNext : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + lowered.length))
    (inRange : ∀ arg ∈ ins.args.val, LiftHopGeneric.RegisterBelow site.state.lay arg)
    (layout : site.state.lay.nx.val ≤ 1026 ∧ site.state.lay.ny.val ≤ 1024)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (kept : ∀ {arg : beam.BeamArg} {v : ssa.ValId} {st : FnLift}, ins.args.val[1]? = some arg →
      FnLift.read site.state site.lifted.input arg site.bytecode = ok (.Ok v, st) →
      st.new_lits.val <+: site.lifted.emitted.new_lits.val ∧ st.val_types.val.length < 2 ^ 32 ∧
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st.val_types.val[id.val]? = some ty →
        site.fn.val_types.val[id.val]? = some ty) :
    ∃ ready events, Prefix runtime program t ready events ∧
      (FrameSite core (s.advance.withRegs (s.frame.regs.write 2048 value)).frame ready.frame ∨
        PendingPieces core (s.advance.withRegs (s.frame.regs.write 2048 value)).frame ready.frame) := by
  -- Lifter side: the dispatch is `lift_bs_match`, a context read and the command loop.
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rfl, run⟩ := bs_match_dispatch fetched opcode dispatch
  obtain ⟨failArg0, contextArg0, commandsArg, fail, commands, context, afterRead, count, k, at0, at1, at2,
    failRun, listRun, readRun, chain, past⟩ := bs_match_parts fetched run
  -- Source side: the reference operands.
  have op182 : ins.opcode.val = 182 := by rw [opcode]; rfl
  obtain ⟨failArg, contextArg, list, failNat, src', commandsF, rest, arguments, _, decoded, decodedCommands,
    piecesRun, shape⟩ := Frontend.lowerInstruction_bsMatch op182 lowering
  subst shape
  simp only [List.head?_cons, Option.some.injEq, FullBeam.Instr.exec.injEq, List.cons.injEq, and_true,
    true_and] at head
  subst head
  rw [arguments] at at0 at1 at2
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at at0 at1 at2
  subst at0 at1 at2
  have contextAt : ins.args.val[1]? = some contextArg := by rw [arguments]; rfl
  obtain ⟨litsKept, valuesFit, typesKept⟩ := kept contextAt readRun
  -- The read's row grows from the placement's row and survives to the emitted function.
  have mono := read_mono readRun site.active
  obtain ⟨readRow, rowAt, grows⟩ := mono.row _ site.prefixAt
  obtain ⟨nextIndex, width, emission'⟩ :=
    site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have later : readRow.instrs.val <+: site.original.instrs.val := by
    obtain ⟨mid, midAt, _, readMid⟩ := chain.grows.rows.1 _ _ rowAt
    obtain ⟨final, finalAt, _, midFinal⟩ := (site.lifted.emitsIn_retained emission').1 _ _ midAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans finalAt)
    exact readMid.trans midFinal
  have argBelow : ArgInRange site.state contextArg :=
    argInRange_of_below (inRange contextArg (by rw [arguments]; simp))
  obtain ⟨ready, prefixRun, done, operandRead, _⟩ := read_step_row (World := World) (runtime := runtime) site.toRowSite projected unique fits
    (ReadDone.start site) readRun decoded read argBelow linked litsKept rowAt later typesKept site.lifted.fits.2
    (by have := mono.types.length_le; omega)
  obtain ⟨_, sameRegs, sameLay, _, sameStack, sameLitBase⟩ := done.frame
  have activeRead : afterRead.cur = some site.current := done.frame.1.trans site.active
  have registers : LiftFrame.RegistersAgree afterRead site.entry.params.val
      (s.frame.regs.write 2048 value) ready.frame.regs :=
    registers_write_snapshot done.registers (by rw [sameLay]; exact layout.1) (by rw [sameLay]; exact layout.2) value
  have sized : LiftFrame.RegistersSized afterRead := by
    unfold LiftFrame.RegistersSized
    rw [sameRegs, sameLay]
    exact site.registerWidth
  have handlers : FrameHandlersAgree site.context afterRead
      (s.advance.withRegs (s.frame.regs.write 2048 value)).frame ready.frame := by
    obtain ⟨rows, targetHandlers, payload⟩ := site.handlers
    refine ⟨?_, ?_, ?_⟩
    · rw [sameStack]; exact rows
    · rw [done.handlersTarget.1]; exact targetHandlers
    · simp only [State.advance, State.atPc, State.withRegs] at payload ⊢
      simpa [caughtPayload, done.handlersTarget.2] using payload
  have snapshot : (s.advance.withRegs (s.frame.regs.write 2048 value)).frame.regs 2048 =
      ready.frame.regs (CoreToFullSsa.slot site.entry.params.val context) := by
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read, FramePlacement.toRowSite] at operandRead
    simp [State.advance, State.atPc, State.withRegs, RegFile.write, operandRead]
  have rowLe := grows.length_le
  refine ⟨ready, [], prefixRun, ?_⟩
  by_cases empty : commands.val = []
  · -- No command: the snapshot is the whole lowering and the pair is at the next bytecode.
    left
    obtain ⟨rfl, lastEq⟩ := chain.empty empty
    simp only [Prod.mk.injEq] at lastEq
    obtain ⟨rfl, rfl⟩ := lastEq
    have listEmpty : list.val = [] := by
      simp only [BeamcCore.Lift.ssa.lift.list_of] at listRun
      cases Result.ok_injective listRun
      simpa using empty
    rw [listEmpty, Frontend.bsMatchCommands_nil] at decodedCommands
    cases decodedCommands
    simp only [List.mapM_nil] at piecesRun
    obtain ⟨rfl, rfl⟩ := piecesRun
    have nextEq : nextIndex.val = site.bytecode.val + 1 := by simpa using width
    exact ⟨site.advance (next := nextIndex) stopAt within dispatch (by simpa using width) activeRead rowAt
      (by rw [nextEq]; simpa [State.advance, State.atPc, State.withRegs] using offsetsNext) rfl
      (by rw [done.point]; rfl) registers sized handlers⟩
  · -- The pair stands on the first command.
    right
    have pending : (0#usize).val < commands.val.length := by
      cases h : commands.val with
      | nil => exact absurd h empty
      | cons _ _ => simp
    refine .matchPiece
      { sourceStart := s.frame, targetStart := t.frame, site := site, instruction := ins,
        failArg := failArg, contextArg := contextArg, commandsArg := .List list, fail := fail,
        commands := commands, context := context, afterRead := afterRead, state := afterRead,
        cursor := 0#usize, done := 0, current := site.current, dense := site.dense,
        original := site.original, prefixRow := readRow, row := site.row,
        offset := readRow.instrs.val.length + (site.row.instrs.val.length - site.original.instrs.val.length),
        fetched := fetched, opcode := opcode, arguments := arguments, failLabel := failRun,
        commandList := listRun, contextRead := readRun, emitted := .nil _, pending := pending,
        sourcePoint := by simp [State.advance, State.atPc, State.withRegs],
        active := activeRead, prefixAt := rowAt, originalAt := site.originalAt,
        reachable := site.reachable, rank := site.rank, rowAt := site.rowAt,
        instructionPrefix := later, widthLower := site.widthLower, widthUpper := site.widthUpper,
        offsetEq := rfl, targetPc := ?_, registers := registers, registerWidth := sized,
        handlers := handlers, snapshot := snapshot,
        bindingsBelow := fun i id bound => by
          have older := site.lifted.emitsIn_bindings site.emission i id (by simpa only [sameRegs, FramePlacement.toRowSite] using bound)
          have := mono.types.length_le
          omega,
        litBase := sameLitBase.trans (site.lifted.emitsIn_lit_base site.emission),
        origin := LiftClosedRows.cursor_origin site.lifted site.emission site.active (by
          have := fits
          rw [BeamcProofs.Ssa.none_val] at this
          simp [U32.max, U32.numBits] at this
          omega) }
    rw [done.point, site.targetPc, site.offsetEq]
    simp only [Point.mk.injEq, true_and, FramePlacement.toRowSite]
    omega

end BeamcProofs.Top.LiftReadPrefix
