import BeamcProofs.Top.LiftHop.BsMatchDispatch
import BeamcProofs.Sim.BeamToSsa.LiftExcEdgeLanding
import BeamcProofs.Top.LiftTrampolineLanding

/-!
G4-bsmatch, inside a handler: the lifter's `exc_edge` (a trampoline, or for a `catch` a fresh row
reading the caught value) only appends rows and, for a `catch`, one value; the registers and the
function's literal nodes stay.
-/

set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftExcEdge

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- **What `exc_edge` keeps.** -/
theorem exc_edge_frame {state after : FnLift} {input : LiftInput} {index : Usize} {e : Option ssa.BlockId}
    (run : FnLift.exc_edge state input index = ok (.Ok e, after))
    (fits : state.blocks.val.length < 2 ^ 32) :
    after.regs = state.regs ∧ after.new_lits = state.new_lits ∧ state.val_types.val <+: after.val_types.val := by
  unfold FnLift.exc_edge at run
  simp only [alloc.vec.Vec.is_empty, bind_ok] at run
  split at run
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, List.prefix_rfl⟩
  obtain ⟨last, minusOne, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨y, lab, isCatch⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [uncurry_apply_pair] at run
  split at run
  · -- catch
    obtain ⟨resolution, labelled, run⟩ := (bind_eq_ok _ _ _).mp run
    cases resolution with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok b =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨number, numberAt, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases (Prod.mk.inj (Result.ok_injective run)).1
      · obtain ⟨⟨t, fresh⟩, added, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨v, named⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
        simp only [lift, bind_ok] at run
        obtain ⟨caught, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨edge, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases edge with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok args =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨number', numberAt', run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨row, put⟩, updated, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨some, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          obtain ⟨freshShape, _, _⟩ := new_block_row added fits
          have namedShape := LiftRegisters.value_allocation_shape allocated
          have namedTypes := BeamcProofs.Top.LiftB0Test.new_val_types allocated
          unfold FnLift.emit_in at emitted
          simp only [lift, bind_ok] at emitted
          obtain ⟨⟨openRow, back⟩, opened, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
          obtain ⟨pushedInstrs, pushed, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
          obtain rfl := Result.ok_injective emitted
          refine ⟨?_, ?_, ?_⟩
          · have h1 := congrArg FnLift.regs namedShape
            have h2 := congrArg FnLift.regs freshShape
            exact h1.trans h2
          · have h1 := congrArg FnLift.new_lits namedShape
            have h2 := congrArg FnLift.new_lits freshShape
            exact h1.trans h2
          · have h2 := congrArg FnLift.val_types freshShape
            show state.val_types.val <+: named.val_types.val
            rw [namedTypes]
            have this : fresh.val_types.val = state.val_types.val := by
              have h3 := congrArg (fun v : alloc.vec.Vec ssa.ValType => v.val) h2
              exact h3
            rw [this]
            exact List.prefix_append _ _
  · -- try: a trampoline
    obtain ⟨⟨made, made'⟩, jump, run⟩ := (bind_eq_ok _ _ _).mp run
    cases made with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok edge =>
      simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨_, _, _, _, _, _, _, _, shape, _⟩ :=
        BeamcProofs.Sim.BeamToSsa.LiftMixed.trampoline_shape jump fits
      refine ⟨?_, ?_, ?_⟩
      · have h := congrArg FnLift.regs shape
        exact h
      · have h := congrArg FnLift.new_lits shape
        exact h
      · have h := congrArg FnLift.val_types shape
        rw [show made'.val_types = state.val_types from h]

end BeamcProofs.Sim.BeamToSsa.LiftExcEdge

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open private primitiveBlock getInteger from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

/-- A `bs_match` binary read with an exception edge into a handler (G4-bsmatch, in a `try`) is a
caught primitive. -/
theorem bs_get_binary_caught {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {edge : ssa.BlockId}
    {row : ssa.SsaBlock} {handler : ExceptionTarget} {args dsts : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    (found : f.blocks.val[edge.val]? = some row) (empty : row.params.val = [])
    (target : exceptionTarget f base edge = some handler) :
    instr names f base entry (.Prim dsts (.BsGet .Binary unit flags) args (some edge)) link =
      some (.caughtPrimitive (.reference (.bsGetBinary unit.val)) (args.val.map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  have next := continuation_some (base := base) found empty
  simp [instr, callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, prim, primitiveWithOperands, next,
    primitiveBlock, target]

/-- A `bs_match` integer read with an exception edge into a handler is a caught primitive. -/
theorem bs_get_integer_caught {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {edge : ssa.BlockId}
    {row : ssa.SsaBlock} {handler : ExceptionTarget} {args dsts : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    (found : f.blocks.val[edge.val]? = some row) (empty : row.params.val = [])
    (target : exceptionTarget f base edge = some handler) :
    instr names f base entry (.Prim dsts (.BsGet .Integer unit flags) args (some edge)) link =
      some (.caughtPrimitive (.reference (.bsGetInteger unit.val (CoreToFullSsa.flagEndian flags)
          (flags.val.testBit 2))) (args.val.map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  have next := continuation_some (base := base) found empty
  simp [instr, callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, prim, primitiveWithOperands, getInteger, next,
    primitiveBlock, target]

/-- A `bs_match` integer skip with an exception edge into a handler is a caught primitive. -/
theorem bs_skip_integer_caught {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {edge : ssa.BlockId}
    {row : ssa.SsaBlock} {handler : ExceptionTarget} {args : alloc.vec.Vec ssa.ValId} {unit flags : U32}
    (found : f.blocks.val[edge.val]? = some row) (empty : row.params.val = [])
    (target : exceptionTarget f base edge = some handler) :
    instr names f base entry (.Prim (alloc.vec.Vec.new ssa.ValId) (.BsSkip .Integer unit flags) args (some edge))
        link =
      some (.caughtPrimitive (.bsSkipInteger unit.val) (args.val.map (CoreToFullSsa.operand entry)) [] handler) := by
  have next := continuation_some (base := base) found empty
  simp [instr, callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, prim, primitiveWithOperands, next,
    primitiveBlock, target]

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents eraseRuntimeEvents_append)
open ProgramSimulation (Steps)

/-- A caught primitive that returns values binds them and moves on, as an uncaught one does. -/
theorem caught_values_step {World : Type} {runtime : Runtime World} {program : LiftSsaExt.Program}
    {t : State World} {args : List FullSsa.Operand} {values : List FullVal} {op : LiftSsaExt.Primitive}
    {writes : List Nat} {result : List FullVal} {regs : RegFile} {edge : LiftSsaExt.ExceptionTarget}
    {process : Process World} {events : Trace}
    (fetched : program.fetch t.frame.point = some (.caughtPrimitive op args writes edge))
    (read : args.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (evaluated : op.eval runtime t.currentModule t.process values = .values result process events)
    (bound : FullSsa.bindResults t.frame.regs writes result = some regs) :
    LiftSsaExt.step runtime program t = .next events ({ t with process }.advance.withRegs regs) := by
  rw [LiftSsaExt.step_of_fetch runtime program t fetched]
  show (match args.mapM (FullSsa.Operand.read t.frame.regs) with
    | none => TracedStep.stuck
    | some values =>
      match op.eval runtime t.currentModule t.process values with
      | .malformed => .stuck
      | .values defs process events =>
        match FullSsa.bindResults t.frame.regs writes defs with
        | none => .stuck
        | some regs => .next events { t.advance.withRegs regs with process }
      | .failed exception process events => TracedStep.prepend events _) = _
  simp only [read, evaluated, bound]
  rfl

/-- Renumbering a primitive's exception edge keeps the row and maps the edge through the table. -/
theorem set_instr_edge_prim {dsts : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {old : ssa.BlockId} {map : Slice U32} {after : ssa.SsaInstr}
    (run : ssa.verify.set_instr_edge (.Prim dsts op args (some old)) map = ok after) :
    ∃ new : ssa.BlockId, map.val[old.val]? = some new ∧ after = .Prim dsts op args (some new) := by
  simp only [ssa.verify.set_instr_edge, lift, bind_ok] at run
  obtain ⟨n, found, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨inside, value⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ found
  refine ⟨n, ?_, (Result.ok_injective run).symm⟩
  rw [BeamcProofs.Ssa.cast_usize] at inside value
  rw [List.getElem?_eq_getElem inside, value]

/-- **A primitive row with an exception edge, at a piece.** As `fetch_data_instruction`, for a
`Prim` whose edge the compactor renumbers: the fetched block is the lowering of the row with the
renumbered edge. -/
theorem MatchPiecePlacement.fetch_edge_prim {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core piece.site.fn piece.site.base)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {dsts : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId} {raw : ssa.BlockId}
    {i : Nat}
    (emitted : piece.original.instrs.val[piece.prefixRow.instrs.val.length + i]? =
      some (.Prim dsts op args (some raw)))
    (rawReached : LiftReachability.Reachable piece.site.lifted.emitted.blocks raw.val)
    (rawAt : ∃ r, piece.site.lifted.emitted.blocks.val[raw.val]? = some r) :
    ∃ (dense : ssa.BlockId) (body : LiftSsaExt.Block),
      dense.val = LiftNumbering.reachableRank piece.site.visited.val raw.val ∧
      program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val
        (.Prim dsts op args (some dense)) (CoreToFullSsa.programLink core) = some body ∧
      program.fetch { t.point with pc := t.point.pc + i } = some body := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits piece.site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ piece.originalAt piece.reachable
  have denseEq : dense.val = piece.dense.val := by
    rw [rank, piece.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [piece.site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (piece.site.visitedRows i).symm
  have finalEq : final = piece.row := by
    rw [denseEq, piece.rowAt] at row
    exact (Option.some.inj row).symm
  obtain ⟨movedWidth, same⟩ := LiftEdges.remap_instruction_runs remapped.2.2.1
  obtain ⟨updated, movedAt, step⟩ := same _ _ emitted
  obtain ⟨new, mapped, rfl⟩ := set_instr_edge_prim step
  obtain ⟨r, rAt⟩ := rawAt
  obtain ⟨id, _, _, _, idAt, idRank, _⟩ := retained _ _ rAt rawReached
  have newEq : new = id := by
    have h : (alloc.vec.Vec.deref ids).val[raw.val]? = some new := mapped
    rw [BeamcProofs.Ssa.deref_val] at h
    exact Option.some.inj (h.symm.trans idAt)
  subst newEq
  have rawIn := (List.getElem?_eq_some_iff.mp rAt).1
  have denseNew : new.val = LiftNumbering.reachableRank piece.site.visited.val raw.val := by
    rw [idRank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [piece.site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (piece.site.visitedRows i).symm
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions, finalEq] at kept finalWidth
  have position : piece.prefixRow.instrs.val.length + i + shift = piece.offset + i := by
    rw [piece.offsetEq, finalWidth, movedWidth]
    omega
  rw [position] at kept
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected piece.site.lifted.installed located piece.dense.val piece.row piece.rowAt
  rw [piece.site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  refine ⟨new, body, denseNew, translated, ?_⟩
  rw [piece.targetPc]
  simpa only [Nat.add_assoc] using fetched

open BeamcProofs.Top.LiftHopGeneric in
/-- **A caught primitive at a piece that returns.** As `piece_values_step`, with the target row a
caught primitive (`caught_values_step`): the edge is not taken. -/
theorem caught_piece_values_step {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program} {s t s' : State World} {tr : Trace}
    {op : Prim} {src : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    {ready : State World} {events : Trace} {top : LiftSsaExt.Primitive} {handler : LiftSsaExt.ExceptionTarget}
    {operands : List FullSsa.Operand} {writes : List Nat}
    {args results : List FullVal} {left right : Trace}
    {beamProcess ssaProcess : Process World} {sourceRegs targetRegs : RegFile}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec op src dsts fail)))
    (sourceRead : src.mapM (FullBeam.Src.read s.frame.regs) = some args)
    (sourceEval : op.eval runtime s.currentModule s.process args = .values results beamProcess left)
    (sourceWrite : s.frame.regs.writeMany dsts results = some sourceRegs)
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (targetAt : program.fetch ready.frame.point = some (.caughtPrimitive top operands writes handler))
    (targetRead : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some args)
    (targetEval : top.eval runtime ready.currentModule ready.process args = .values results ssaProcess right)
    (observe : eraseRuntimeEvents left = eraseRuntimeEvents right)
    (processes : { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (bound : FullSsa.bindResults ready.frame.regs writes results = some targetRegs)
    (destination : FrameSite core (s.advance.withRegs sourceRegs).frame (ready.advance.withRegs targetRegs).frame ∨
      PendingPieces core (s.advance.withRegs sourceRegs).frame (ready.advance.withRegs targetRegs).frame)
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (step : LiftGuard.sourceStep runtime source s = .next tr s') :
    ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
      LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
      SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  have beamRun : LiftGuard.sourceStep runtime source s =
      .next left { s.advance.withRegs sourceRegs with process := beamProcess } := by
    rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    simp only [FullBeam.exec, sourceRead, sourceEval, sourceWrite]
  have ssaRun : LiftSsaExt.step runtime program ready =
      .next right ({ ready with process := ssaProcess }.advance.withRegs targetRegs) :=
    caught_values_step targetAt targetRead targetEval bound
  obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step beamRun
  refine ⟨events ++ right, _, .ordinary
    (by simpa only [List.append_nil] using Steps.next beamRun (.refl _))
    (by simpa only [List.append_nil] using setup.steps.append (Steps.next ssaRun (.refl _)))
    (by rw [eraseRuntimeEvents_append, setup.silent, List.nil_append]; exact observe),
    .emitted (.before setup.steps setup.silent (.single ssaRun)),
    ⟨destination.elim .inl (fun pieces => .inr (.inr (.inr pieces))), ?_, processes⟩, trivial⟩
  change List.Forall₂ _ s.stack ready.stack
  rw [setup.stack]
  exact saved

/-- **A caught result command at a piece** (`integer`, `binary` in a `try`). As `prim_step`, with
the target row a caught primitive. -/
theorem MatchPiecePlacement.caught_prim_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame) {stop : Usize}
    (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) {k' : Usize} {next : FnLift} {nextRow : ssa.SsaBlock}
    (commandRun : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    (active : next.cur = some piece.current)
    (nextAt : next.blocks.val[piece.current.val]? = some nextRow)
    (grows : piece.prefixRow.instrs.val <+: nextRow.instrs.val)
    {ready : State World} {events : Trace} (setup : LiftBranchTrace.Prefix runtime program t ready events)
    {op : Prim} {src : List FullBeam.Src} {d : Nat} {operands : List FullSsa.Operand} {slot : Nat}
    {handler : LiftSsaExt.ExceptionTarget}
    {args : List FullVal} {value : FullVal} {left right : Trace} {beamProcess ssaProcess : Process World}
    (targetAt : program.fetch ready.frame.point = some (.caughtPrimitive (.reference op) operands [slot] handler))
    (readyPc : ready.frame.point.pc + 1 =
      t.frame.point.pc + (nextRow.instrs.val.length - piece.prefixRow.instrs.val.length))
    (readyModule : ready.frame.point.modAtom = t.frame.point.modAtom)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec op src [d] none)))
    (sourceRead : src.mapM (FullBeam.Src.read s.frame.regs) = some args)
    (sourceEval : op.eval runtime s.currentModule s.process args = .values [value] beamProcess left)
    (targetRead : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some args)
    (targetEval : op.eval runtime ready.currentModule ready.process args = .values [value] ssaProcess right)
    (observe : eraseRuntimeEvents left = eraseRuntimeEvents right)
    (processes : { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (registers : LiftFrame.RegistersAgree next piece.site.entry.params.val (s.frame.regs.write d value)
      (ready.frame.regs.write slot value))
    (registerWidth : LiftFrame.RegistersSized next)
    (handlers : FrameHandlersAgree piece.site.context next (s.advance.withRegs (s.frame.regs.write d value)).frame
      (ready.advance.withRegs (ready.frame.regs.write slot value)).frame)
    (snapshot : (s.frame.regs.write d value) 2048 =
      (ready.frame.regs.write slot value) (CoreToFullSsa.slot piece.site.entry.params.val piece.context))
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      k'.val < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  intro tr s' step
  have destination := piece.land stopAt within commandRun active nextAt grows
    (s' := (s.advance.withRegs (s.frame.regs.write d value)).frame)
    (t' := (ready.advance.withRegs (ready.frame.regs.write slot value)).frame)
    (by simp [State.advance, State.atPc, State.withRegs])
    (by simp [State.advance, State.atPc, State.withRegs, readyPc, readyModule])
    registers registerWidth handlers snapshot lastPc
  exact caught_piece_values_step sourceAt sourceRead sourceEval (by simp [RegFile.writeMany]) setup targetAt
    targetRead targetEval observe processes (by simp [FullSsa.bindResults]) destination saved step

/-- A binary read row with an exception edge into a handler lowers to the caught `bsGetBinary`. -/
theorem get_binary_caught_lowered {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId}
    {unit flags : U32} {edge : ssa.BlockId} {row : ssa.SsaBlock} {handler : LiftSsaExt.ExceptionTarget}
    {body : LiftSsaExt.Block}
    (found : f.blocks.val[edge.val]? = some row) (empty : row.params.val = [])
    (target : LiftSsaExt.exceptionTarget f base edge = some handler)
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Binary unit flags) args (some edge))
      (CoreToFullSsa.programLink core) = some body) :
    body = .caughtPrimitive (.reference (.bsGetBinary unit.val)) (args.val.map (CoreToFullSsa.operand entry))
      (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  cases program with
  | reference => cases lowered
  | extended =>
    rw [LiftSsaExt.Program.lowerInstr, LiftSsaExt.bs_get_binary_caught found empty target] at lowered
    exact (Option.some.inj lowered).symm

/-- An integer read row with an exception edge into a handler lowers to the caught `bsGetInteger`. -/
theorem get_integer_caught_lowered {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId}
    {unit flags : U32} {edge : ssa.BlockId} {row : ssa.SsaBlock} {handler : LiftSsaExt.ExceptionTarget}
    {body : LiftSsaExt.Block}
    (found : f.blocks.val[edge.val]? = some row) (empty : row.params.val = [])
    (target : LiftSsaExt.exceptionTarget f base edge = some handler)
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Integer unit flags) args (some edge))
      (CoreToFullSsa.programLink core) = some body) :
    body = .caughtPrimitive (.reference (.bsGetInteger unit.val (CoreToFullSsa.flagEndian flags) (flags.val.testBit 2)))
      (args.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  cases program with
  | reference => cases lowered
  | extended =>
    rw [LiftSsaExt.Program.lowerInstr, LiftSsaExt.bs_get_integer_caught found empty target] at lowered
    exact (Option.some.inj lowered).symm

/-- An integer skip row with an exception edge into a handler lowers to the caught `bsSkipInteger`. -/
theorem skip_integer_caught_lowered {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {unit flags : U32} {edge : ssa.BlockId} {row : ssa.SsaBlock} {handler : LiftSsaExt.ExceptionTarget}
    {body : LiftSsaExt.Block}
    (found : f.blocks.val[edge.val]? = some row) (empty : row.params.val = [])
    (target : LiftSsaExt.exceptionTarget f base edge = some handler)
    (lowered : program.lowerInstr (.ofProgram core) f base entry
      (.Prim (alloc.vec.Vec.new ssa.ValId) (.BsSkip .Integer unit flags) args (some edge))
      (CoreToFullSsa.programLink core) = some body) :
    body = .caughtPrimitive (.bsSkipInteger unit.val) (args.val.map (CoreToFullSsa.operand entry)) [] handler := by
  cases program with
  | reference => cases lowered
  | extended =>
    rw [LiftSsaExt.Program.lowerInstr, LiftSsaExt.bs_skip_integer_caught found empty target] at lowered
    exact (Option.some.inj lowered).symm

end BeamcProofs.Sim.BeamToSsa.LiftMixed
