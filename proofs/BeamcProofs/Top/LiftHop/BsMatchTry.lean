import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHop.BsMatchSites
import BeamcProofs.Sim.BeamToSsa.LiftExcEdgeLanding
import BeamcProofs.Top.LiftTrampolineLanding
import BeamcProofs.Sim.BeamToSsa.LiftReferenceNoHandler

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

/-- **What `exc_edge` keeps.** Every field but the rows and the value types (`exc_edge_row` says how
the rows grow). -/
theorem exc_edge_frame {state after : FnLift} {input : LiftInput} {index : Usize} {e : Option ssa.BlockId}
    (run : FnLift.exc_edge state input index = ok (.Ok e, after))
    (fits : state.blocks.val.length < 2 ^ 32) :
    after.regs = state.regs ∧ after.new_lits = state.new_lits ∧ state.val_types.val <+: after.val_types.val ∧
      after = { state with val_types := after.val_types, blocks := after.blocks } := by
  unfold FnLift.exc_edge at run
  simp only [alloc.vec.Vec.is_empty, bind_ok] at run
  split at run
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, List.prefix_rfl, rfl⟩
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
          refine ⟨?_, ?_, ?_, ?_⟩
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
          · rw [namedShape, freshShape]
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
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := congrArg FnLift.regs shape
        exact h
      · have h := congrArg FnLift.new_lits shape
        exact h
      · have h := congrArg FnLift.val_types shape
        rw [show made'.val_types = state.val_types from h]
      · rw [shape]

/-- With a handler on the stack, an `exc_edge` that succeeds names a row. -/
theorem exc_edge_some {state after : FnLift} {input : LiftInput} {index : Usize} {e : Option ssa.BlockId}
    (nonempty : state.hstack.val ≠ [])
    (run : FnLift.exc_edge state input index = ok (.Ok e, after)) : ∃ raw, e = some raw := by
  cases e with
  | some raw => exact ⟨raw, rfl⟩
  | none =>
    exfalso
    unfold FnLift.exc_edge at run
    simp only [alloc.vec.Vec.is_empty, bind_ok] at run
    split at run
    · simp_all
    obtain ⟨last, minusOne, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨y, lab, isCatch⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨resolution, labelled, run⟩ := (bind_eq_ok _ _ _).mp run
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
            cases (Prod.mk.inj (Result.ok_injective run)).1
    · obtain ⟨⟨made, made'⟩, jump, run⟩ := (bind_eq_ok _ _ _).mp run
      cases made with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok edge =>
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        cases (Prod.mk.inj (Result.ok_injective run)).1

end BeamcProofs.Sim.BeamToSsa.LiftExcEdge

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open private primitiveBlock getInteger from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

/-- A `bs_match` binary read whose exception edge is a handler (G4-bsmatch, in a `try`) is a
caught primitive. -/
theorem bs_get_binary_caught {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {edge : ssa.BlockId}
    {handler : ExceptionTarget} {args dsts : alloc.vec.Vec ssa.ValId} {unit flags : U32} {body : Block}
    (target : exceptionTarget f base edge = some handler)
    (lowered : instr names f base entry (.Prim dsts (.BsGet .Binary unit flags) args (some edge)) link = some body) :
    body = .caughtPrimitive (.reference (.bsGetBinary unit.val)) (args.val.map (CoreToFullSsa.operand entry))
      (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  unfold instr at lowered
  simp [callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, prim, primitiveWithOperands, primitiveBlock,
    target] at lowered
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp lowered
  exact (Option.some.inj h).symm

/-- A `bs_match` integer read whose exception edge is a handler is a caught primitive. -/
theorem bs_get_integer_caught {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {edge : ssa.BlockId}
    {handler : ExceptionTarget} {args dsts : alloc.vec.Vec ssa.ValId} {unit flags : U32} {body : Block}
    (target : exceptionTarget f base edge = some handler)
    (lowered : instr names f base entry (.Prim dsts (.BsGet .Integer unit flags) args (some edge)) link = some body) :
    body = .caughtPrimitive (.reference (.bsGetInteger unit.val (CoreToFullSsa.flagEndian flags)
      (flags.val.testBit 2))) (args.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  unfold instr at lowered
  simp [callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, prim, primitiveWithOperands, getInteger, primitiveBlock,
    target] at lowered
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp lowered
  exact (Option.some.inj h).symm

/-- A `bs_match` integer skip whose exception edge is a handler is a caught primitive. -/
theorem bs_skip_integer_caught {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {edge : ssa.BlockId}
    {handler : ExceptionTarget} {args dsts : alloc.vec.Vec ssa.ValId} {unit flags : U32} {body : Block}
    (target : exceptionTarget f base edge = some handler)
    (lowered : instr names f base entry (.Prim dsts (.BsSkip .Integer unit flags) args (some edge)) link = some body) :
    body = .caughtPrimitive (.bsSkipInteger unit.val) (args.val.map (CoreToFullSsa.operand entry))
      (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  unfold instr at lowered
  simp [callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, prim, primitiveWithOperands, primitiveBlock,
    target] at lowered
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp lowered
  exact (Option.some.inj h).symm

/-- A `bs_match` `get_tail` whose exception edge is a handler is a caught primitive (in the
extended projection). -/
theorem bs_get_tail_caught {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {edge : ssa.BlockId}
    {handler : ExceptionTarget} {args dsts : alloc.vec.Vec ssa.ValId} {body : Block}
    (target : exceptionTarget f base edge = some handler)
    (lowered : instr names f base entry (.Prim dsts .BsGetTail args (some edge)) link = some body) :
    body = .caughtPrimitive (.reference .bsGetTail) (args.val.map (CoreToFullSsa.operand entry))
      (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  unfold instr at lowered
  cases cont : CoreToFullSsa.Internal.continuation f base (some edge) with
  | none =>
    simp [callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, cont, prim, primitiveWithOperands] at lowered
  | some failure =>
    simp [callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, cont, rawFailure, primitiveBlock, target] at lowered
    exact lowered.symm

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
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
theorem set_instr_edge_prim_some {dsts : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {old : ssa.BlockId} {map : Slice U32} {after : ssa.SsaInstr}
    (run : ssa.verify.set_instr_edge (.Prim dsts op args (some old)) map = ok after) :
    ∃ new : ssa.BlockId, map.val[old.val]? = some new ∧ after = .Prim dsts op args (some new) := by
  simp only [ssa.verify.set_instr_edge, lift, bind_ok] at run
  obtain ⟨n, found, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨inside, value⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ found
  refine ⟨n, ?_, (Result.ok_injective run).symm⟩
  have h : map.val[(UScalar.cast .Usize old).val]? = some n := by
    rw [List.getElem?_eq_getElem inside, value]
  rw [BeamcProofs.Ssa.cast_usize] at h
  exact h

/-- **A primitive row with an exception edge, at a piece.** As `fetch_data_instruction`, for a
`Prim` whose edge the compactor renumbers: the fetched block is the lowering of the row with the
renumbered edge. -/
theorem MatchPiecePlacement.fetch_edge_prim {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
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
        (.Prim dsts op args (some dense)) (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body ∧
      program.fetch { t.point with pc := t.point.pc + i } = some body := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits piece.site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ piece.originalAt piece.reachable
  have inside := (List.getElem?_eq_some_iff.mp piece.originalAt).1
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
  obtain ⟨new, mapped, rfl⟩ := set_instr_edge_prim_some step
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
    (observe : eraseInternalEvents left = eraseInternalEvents right)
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
    (by rw [eraseInternalEvents_append, setup.silent, List.nil_append]; exact observe),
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
    (observe : eraseInternalEvents left = eraseInternalEvents right)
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
    {unit flags : U32} {edge : ssa.BlockId} {handler : LiftSsaExt.ExceptionTarget}
    {body : LiftSsaExt.Block}
    (target : LiftSsaExt.exceptionTarget f base edge = some handler)
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Binary unit flags) args (some edge))
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body) :
    body = .caughtPrimitive (.reference (.bsGetBinary unit.val)) (args.val.map (CoreToFullSsa.operand entry))
      (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  cases program with
  | reference => cases lowered
  | extended =>
    exact LiftSsaExt.bs_get_binary_caught (link := CoreToFullSsa.programLink (funIndex := funIndex) core) target lowered

/-- An integer read row with an exception edge into a handler lowers to the caught `bsGetInteger`. -/
theorem get_integer_caught_lowered {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId}
    {unit flags : U32} {edge : ssa.BlockId} {handler : LiftSsaExt.ExceptionTarget}
    {body : LiftSsaExt.Block}
    (target : LiftSsaExt.exceptionTarget f base edge = some handler)
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Integer unit flags) args (some edge))
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body) :
    body = .caughtPrimitive (.reference (.bsGetInteger unit.val (CoreToFullSsa.flagEndian flags) (flags.val.testBit 2)))
      (args.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  cases program with
  | reference => cases lowered
  | extended =>
    exact LiftSsaExt.bs_get_integer_caught (link := CoreToFullSsa.programLink (funIndex := funIndex) core) target lowered

/-- An integer skip row with an exception edge into a handler lowers to the caught `bsSkipInteger`. -/
theorem skip_integer_caught_lowered {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {unit flags : U32} {edge : ssa.BlockId} {handler : LiftSsaExt.ExceptionTarget}
    {body : LiftSsaExt.Block}
    (target : LiftSsaExt.exceptionTarget f base edge = some handler)
    (lowered : program.lowerInstr (.ofProgram core) f base entry
      (.Prim (alloc.vec.Vec.new ssa.ValId) (.BsSkip .Integer unit flags) args (some edge))
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body) :
    body = .caughtPrimitive (.bsSkipInteger unit.val) (args.val.map (CoreToFullSsa.operand entry))
      ((alloc.vec.Vec.new ssa.ValId).val.map (CoreToFullSsa.slot entry)) handler := by
  cases program with
  | reference => cases lowered
  | extended =>
    exact LiftSsaExt.bs_skip_integer_caught (link := CoreToFullSsa.programLink (funIndex := funIndex) core) target lowered

open BeamcProofs.Top.LiftReadPrefix in
/-- **A read, the handler edge, then a result primitive with that edge, then a write** (`integer`,
`binary` in a `try`). As `read_prim_row`: `exc_edge` only appends rows (and for a `catch` one value)
and keeps the cursor, so the primitive lands on the read's row; the target fetches, at `ready`, the
lowering of that row with its edge renumbered by the compactor (`fetch_edge_prim`). -/
theorem MatchPiecePlacement.read_edge_prim_row {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [ProgOf core] {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg dstArg : beam.BeamArg} {v dst : ssa.ValId} {readState afterExc afterPrim next : FnLift}
    {op : ssa.PrimOp} {raw : ssa.BlockId}
    (readRun : FnLift.read piece.state piece.site.lifted.input arg piece.site.bytecode = ok (.Ok v, readState))
    (excRun : FnLift.exc_edge readState piece.site.lifted.input piece.site.bytecode = ok (.Ok (some raw), afterExc))
    (primRun : FnLift.prim1 afterExc op (LiftLiteral.twoValues piece.context v) .Term (some raw) = ok (dst, afterPrim))
    (writeRun : FnLift.write afterPrim piece.site.lifted.input dstArg dst piece.site.bytecode = ok (.Ok (), next))
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val)
    {src : FullBeam.Src} {x : FullVal}
    (decoded : piece.site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange piece.state arg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: piece.site.lifted.emitted.new_lits.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      piece.site.fn.val_types.val[id.val]? = some ty)
    (blocksFit : readState.blocks.val.length < 2 ^ 32)
    (valuesFit : afterExc.val_types.val.length < 2 ^ 32)
    (rawAt : LiftReachability.Reachable piece.site.lifted.emitted.blocks raw.val →
      ∃ r, piece.site.lifted.emitted.blocks.val[raw.val]? = some r) :
    ∃ (ready : State World) (events : Trace) (readRow nextRow : ssa.SsaBlock) (dsts : alloc.vec.Vec ssa.ValId)
      (dense : ssa.BlockId) (body : LiftSsaExt.Block),
      LiftReachability.Reachable piece.site.lifted.emitted.blocks raw.val ∧
      LiftBranchTrace.Prefix runtime program t ready events ∧ RowReadDone piece.toRowSite readState readRow ready ∧
      (CoreToFullSsa.operand piece.site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows piece.site.entry.params.val piece.state readState v t ready ∧
      next.cur = some piece.current ∧ next.blocks.val[piece.current.val]? = some nextRow ∧
      nextRow.instrs.val.length = readRow.instrs.val.length + 1 ∧
      piece.prefixRow.instrs.val <+: nextRow.instrs.val ∧
      dsts.val = [dst] ∧
      dense.val = LiftNumbering.reachableRank piece.site.visited.val raw.val ∧
      program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val
        (.Prim dsts op (LiftLiteral.twoValues piece.context v) (some dense)) (CoreToFullSsa.programLink (funIndex := funIndex) core) =
        some body ∧
      program.fetch ready.frame.point = some body ∧
      afterPrim = { readState with val_types := afterPrim.val_types, blocks := afterPrim.blocks } ∧
      readState.val_types.val.length ≤ dst.val ∧
      piece.state.val_types.val.length ≤ readState.val_types.val.length := by
  have mono := read_mono readRun piece.active
  obtain ⟨readRow, rowAt, readGrows⟩ := mono.row _ piece.prefixAt
  have activeRead : readState.cur = some piece.current := mono.fields.2.2.1.trans piece.active
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, excCur, _, _, excBlocks, _⟩ := LiftExcEdge.exc_edge_row excRun blocksFit
  obtain ⟨_, _, typesPrefix, excShape⟩ := LiftExcEdge.exc_edge_frame excRun blocksFit
  have rowIn := (List.getElem?_eq_some_iff.mp rowAt).1
  have rowAtExc : afterExc.blocks.val[piece.current.val]? = some readRow := by
    rw [excBlocks, List.getElem?_append_left rowIn]
    exact rowAt
  have activeExc : afterExc.cur = some piece.current := excCur.trans activeRead
  obtain ⟨nextRow, dsts, afterEq, _, dstFresh, primRowAt, dstsVal, body⟩ :=
    prim1_shape primRun valuesFit activeExc rowAtExc
  obtain ⟨sameBlocks, sameCur⟩ := write_fields writeRun
  have activeAfter : afterPrim.cur = some piece.current := by rw [afterEq]; exact activeExc
  have nextAt : next.blocks.val[piece.current.val]? = some nextRow := by rw [sameBlocks]; exact primRowAt
  have readLater : readRow.instrs.val <+: piece.original.instrs.val := by
    have whole := later nextRow nextAt
    rw [body] at whole
    exact (List.prefix_append _ _).trans whole
  obtain ⟨ready, prefixRun, done, operandRead, kept⟩ := read_step_row (World := World) (runtime := runtime)
    piece.toRowSite projected unique fits (RowReadDone.start piece.toRowSite) readRun decoded value inRange linked
    litsKept rowAt readLater typesKept piece.site.lifted.fits.2
    (show piece.state.val_types.val.length < 2 ^ 32 by
      have := mono.types.length_le
      have := typesPrefix.length_le
      have := valuesFit
      omega)
  have inOriginal : piece.original.instrs.val[piece.prefixRow.instrs.val.length +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length)]? =
      some (.Prim dsts op (LiftLiteral.twoValues piece.context v) (some raw)) := by
    have longer := readGrows.length_le
    obtain ⟨suffix, whole⟩ := later nextRow nextAt
    rw [show piece.prefixRow.instrs.val.length + (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) =
      readRow.instrs.val.length by omega, ← whole, body, List.append_assoc,
      List.getElem?_append_right (by omega)]
    simp
  have rawReached : LiftReachability.Reachable piece.site.lifted.emitted.blocks raw.val := by
    obtain ⟨ts, tsRun, cap⟩ := term_cap_of piece.originalAt piece.reachable
    exact .edge piece.reachable (instr_successor piece.originalAt tsRun cap inOriginal
      (by first | rfl | simp [ssa.verify.instr_edge]))
  obtain ⟨dense, lowered, rank, translated, fetched⟩ := piece.fetch_edge_prim projected
    (LiftSsaExt.module_function_at_of_callee unique piece.site.linked) fits inOriginal rawReached (rawAt rawReached)
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  refine ⟨ready, [], readRow, nextRow, dsts, dense, lowered, rawReached, prefixRun, done, operandRead, kept,
    by rw [sameCur]; exact activeAfter, nextAt, by rw [body]; simp,
    readGrows.trans (by rw [body]; exact List.prefix_append _ _), dstsVal, rank, translated,
    by rw [point]; exact fetched, ?_, ?_, mono.types.length_le⟩
  · calc afterPrim = _ := afterEq
      _ = _ := by rw [excShape]
  · rw [dstFresh]
    exact typesPrefix.length_le

/-- **A failed read with the handler active.** As `failed_saved_raise`, with the target row a caught
primitive: the source's raise enters its innermost handler (`handlerLanding`), the target takes the
row's exception edge (`caught_primitive_step`), and the pair is a `CaughtLanding` when the edge meets
the handler. -/
theorem failed_caught_raise {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t ready : State World}
    {P : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {values : List FullVal} {exc : Exception}
    {beamProcess ssaProcess : Process World} {left right setupEvents : Trace}
    {top : LiftSsaExt.Primitive} {ops : List FullSsa.Operand} {writes : List Nat}
    {edge : LiftSsaExt.ExceptionTarget} {handler : Handler} {outer : List Handler}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec P srcs dsts none)))
    (read : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (eval : P.eval runtime s.currentModule s.process values = .failed exc beamProcess left)
    (setup : LiftBranchTrace.Prefix runtime program t ready setupEvents)
    (fetched : program.fetch ready.frame.point = some (.caughtPrimitive top ops writes edge))
    (targetRead : ops.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (targetEval : top.eval runtime ready.currentModule ready.process values = .failed exc ssaProcess right)
    (observe : eraseInternalEvents left = eraseInternalEvents right)
    (processes : { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (active : s.frame.handlers = handler :: outer) (targetClear : t.frame.handlers = [])
    (meet : HandlersMeet core program handler outer edge.handler s.frame ready.frame)
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  intro tr s' step
  have original := step
  have sourceStep : LiftGuard.sourceStep runtime source s =
      (unwind beamProcess exc s.frame s.stack).prepend left := by
    rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    simp [FullBeam.exec, read, eval, State.raise]
  have ran : unwind beamProcess exc s.frame s.stack =
      .next [] ⟨LiftSsaExt.handlerLanding s.frame handler outer exc, s.stack, beamProcess⟩ := by
    rw [unwind.eq_def]
    simp only [active]
    rfl
  rw [sourceStep, ran] at step
  simp only [TracedStep.prepend, TracedStep.next.injEq, List.append_nil] at step
  obtain ⟨rfl, rfl⟩ := step
  let arrived := ready.atPc edge.pc
  let targetNext : State World :=
    ⟨{ arrived.frame with caught := some (edge.handler, exc) }, ready.stack, ssaProcess⟩
  have targetStep : LiftSsaExt.step runtime program ready = .next right targetNext := by
    rw [LiftSsaExt.caught_primitive_step runtime program ready fetched targetRead targetEval]
    simp only [LiftSsaExt.exceptionEdge, TracedStep.prepend, List.append_nil]
    rfl
  refine ⟨setupEvents ++ right, targetNext, .ordinary ?_ (setup.steps.append ?_) ?_,
    .emitted (.before setup.steps setup.silent (.single targetStep)),
    ⟨.inr (.inl ?_), ?_, ?_⟩, trivial⟩
  · simpa only [List.append_nil] using ProgramSimulation.Steps.next original (.refl _)
  · simpa only [List.append_nil] using ProgramSimulation.Steps.next targetStep (.refl _)
  · simp only [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, setup.silent, List.nil_append, observe]
  · have landed : targetNext.frame = LiftSsaExt.handlerLanding ready.frame edge.handler [] exc := by
      simp only [targetNext, arrived, State.atPc, LiftSsaExt.handlerLanding, LiftSsaExt.ExceptionTarget.handler,
        setup.handlers.trans targetClear]
    rw [landed]
    exact meet.landing exc
  · change List.Forall₂ _ s.stack ready.stack
    rw [setup.stack]
    exact saved
  · exact processes

/-- **The handler facts of a piece's edge** (`exc_edge_landing_at` at a piece): from the lifter state
`st`, `exc_edge`'s row fits, is reached and retained, and its compacted number is a handler that meets the
source's innermost one, for every target frame of the piece's function whose registers agree at the piece. -/
def MatchPiecePlacement.EdgeLandsFrom {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) (program : LiftSsaExt.Program) (st : FnLift) (handler : Handler) : Prop :=
  ∀ {st' : FnLift} {raw : ssa.BlockId},
    FnLift.exc_edge st piece.site.lifted.input piece.site.bytecode = ok (.Ok (some raw), st') →
    st.blocks.val.length < 2 ^ 32 ∧ st'.val_types.val.length < 2 ^ 32 ∧
    (LiftReachability.Reachable piece.site.lifted.emitted.blocks raw.val →
      (∃ r, piece.site.lifted.emitted.blocks.val[raw.val]? = some r) ∧
      ∀ dense : ssa.BlockId, dense.val = LiftNumbering.reachableRank piece.site.visited.val raw.val →
        ∃ target : LiftSsaExt.ExceptionTarget,
          LiftSsaExt.exceptionTarget piece.site.fn piece.site.base dense = some target ∧
          ∀ outer, s.handlers = handler :: outer → ∀ tgt : Frame, tgt.point.modAtom = t.point.modAtom →
            LiftFrame.RegistersAgree piece.state piece.site.entry.params.val s.regs tgt.regs →
            HandlersMeet core program handler outer target.handler s tgt)

/-- `EdgeLandsFrom` at the state after the command's operand read. -/
def MatchPiecePlacement.EdgeLands {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) (program : LiftSsaExt.Program) (arg : beam.BeamArg) (handler : Handler) :
    Prop :=
  ∀ {v : ssa.ValId} {st : FnLift},
    FnLift.read piece.state piece.site.lifted.input arg piece.site.bytecode = ok (.Ok v, st) →
    piece.EdgeLandsFrom program st handler

open BeamcProofs.Top.LiftReadPrefix in
/-- **A `binary` piece step in a `try`.** As `binary_step`, with the handler stack nonempty: the row
carries `exc_edge`'s edge (`read_edge_prim_row`), lowers to a caught `bsGetBinary`
(`get_binary_caught_lowered`), and returns (`caught_prim_step`). -/
theorem MatchPiecePlacement.binary_caught_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    (nonempty : piece.state.hstack.val ≠ [])
    {i : U32} {u : U64} {flagsArg sizeArg dstArg : beam.BeamArg}
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "binary")
    (flagsAt : piece.commands.val[piece.cursor.val + 2]? = some flagsArg)
    (sizeAt : piece.commands.val[piece.cursor.val + 3]? = some sizeArg)
    (unitAt : piece.commands.val[piece.cursor.val + 4]? = some (.Unsigned u))
    (dstAt : piece.commands.val[piece.cursor.val + 5]? = some dstArg)
    {src : FullBeam.Src} {x context value : FullVal} {d : Nat} {left : Trace} {beamProcess : Process World}
    (decoded : piece.site.context.src sizeArg = some src) (sizeValue : src.read s.frame.regs = some x)
    (contextAt : s.frame.regs 2048 = some context)
    (inRange : ArgInRange piece.state sizeArg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (kept : ∀ {v : ssa.ValId} {st : FnLift},
      FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v, st) →
      st.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st.val_types.val.length < 2 ^ 32 ∧
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st.val_types.val[id.val]? = some ty →
        piece.site.fn.val_types.val[id.val]? = some ty)
    {handler : Handler} (lands : piece.EdgeLands program sizeArg handler)
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (.bsGetBinary (UScalar.cast .U32 u).val) [.reg 2048, src] [d] none)))
    (sourceEval : Prim.eval runtime s.currentModule s.process (.bsGetBinary (UScalar.cast .U32 u).val)
      [context, x] = .values [value] beamProcess left)
    (budgets : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    {dstReg : LiftFrame.Register} (dstIs : dstArg = dstReg.operand) (slotIs : d = dstReg.beamSlot)
    (dstRange : dstReg.inRange piece.state) (aliasFree : dstReg.unaliased piece.state)
    (notSnapshot : d ≠ 2048)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      piece.cursor.val + 6 < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  obtain ⟨flags, sizeFlag, size, dst, afterRead, afterExc, afterPrim, exc, _, _, readRun, excRun, primRun, writeRun,
    width, _⟩ := LiftLiteral.binary_parts tagAt named flagsAt sizeAt unitAt dstAt commandRun
  obtain ⟨raw, rfl⟩ := LiftExcEdge.exc_edge_some
    (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact nonempty) excRun
  obtain ⟨litsKept, _, typesKept⟩ := kept readRun
  obtain ⟨blocksFit, valuesFit, landsOf⟩ := lands readRun excRun
  have later : ∀ row, next.blocks.val[piece.current.val]? = some row →
      row.instrs.val <+: piece.original.instrs.val := by
    intro row rowAt
    obtain ⟨k'', next', after, r, k, commandRun', rest, _, dispatch⟩ := piece.next_command stopAt within
    rw [commandRun] at commandRun'
    obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
    obtain ⟨index, _, emission⟩ :=
      piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
    obtain ⟨mid, midAt, _, rowMid⟩ := rest.grows.rows.1 _ _ rowAt
    obtain ⟨final, finalAt, _, midFinal⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ midAt
    obtain rfl := Option.some.inj (piece.originalAt.symm.trans finalAt)
    exact rowMid.trans midFinal
  obtain ⟨ready, events, readRow, nextRow, dsts, dense, body, rawReached, setup, done, sizeRead, readKept, active, nextAt,
      rowWidth, grows, dstsVal, rank, translated, fetched, afterEq, dstFresh, readLonger⟩ :=
    piece.read_edge_prim_row (runtime := runtime) projected unique fits readRun excRun primRun writeRun later
      decoded sizeValue inRange linked litsKept typesKept blocksFit valuesFit (fun reached => (landsOf reached).1)
  obtain ⟨target, targetAt, _⟩ := (landsOf rawReached).2 dense rank
  obtain rfl := get_binary_caught_lowered targetAt translated
  have twoVal : (LiftLiteral.twoValues piece.context size).val = [piece.context, size] := by
    simp [LiftLiteral.twoValues, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  simp only [dstsVal, twoVal, List.map_cons, List.map_nil] at fetched
  have contextKept := readKept.kept _ piece.context_old
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have readGrows : piece.prefixRow.instrs.val <+: readRow.instrs.val := done.grows
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  have modules : s.currentModule = t.currentModule := piece.same_module
  obtain ⟨ssaProcess, right, eval, observe, processes⟩ :=
    prim_eval_reds runtime _ budgets sourceEval ready.process setup.process
  rw [modules] at eval
  subst dstIs
  obtain ⟨registers, sized, handlers⟩ :=
    piece.write_relations (value := value) done afterEq dstFresh dstRange aliasFree writeRun
  rw [← slotIs] at registers handlers
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
      CoreToFullSsa.operand piece.site.entry.params.val size].mapM (FullSsa.Operand.read ready.frame.regs) =
      some [context, x] := by
    have ctxRead : (CoreToFullSsa.operand piece.site.entry.params.val piece.context).read ready.frame.regs =
        some context := by
      have snap := piece.snapshot
      rw [contextAt] at snap
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at sizeRead ⊢
      rw [contextKept, ← snap]
    simp only [List.mapM_cons, List.mapM_nil, ctxRead, sizeRead]
    rfl
  have older : piece.context.val < dst.val := by
    have := piece.context_old
    omega
  exact piece.caught_prim_step stopAt within commandRun active nextAt grows setup fetched
    (by have := readGrows.length_le; rw [point, rowWidth]; simp only; omega)
    (by rw [point])
    sourceAt (by
      have ctxSrc : FullBeam.Src.read s.frame.regs (.reg 2048) = some context := contextAt
      simp only [List.mapM_cons, List.mapM_nil, ctxSrc, sizeValue]
      rfl) sourceEval targetRead
    (by rw [sameModule]; exact eval) observe processes saved registers sized handlers
    (snapshot_write (piece.snapshot.trans contextKept.symm) notSnapshot older) (by rw [width] at *; exact lastPc)

open BeamcProofs.Top.LiftReadPrefix in
/-- **An `integer` piece step in a `try`.** As `binary_caught_step`, with the caught `bsGetInteger` on
the lifter's flag word (as `integer_step`). -/
theorem MatchPiecePlacement.integer_caught_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    (nonempty : piece.state.hstack.val ≠ [])
    {i : U32} {u : U64} {flagsArg sizeArg dstArg : beam.BeamArg}
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "integer")
    (flagsAt : piece.commands.val[piece.cursor.val + 2]? = some flagsArg)
    (sizeAt : piece.commands.val[piece.cursor.val + 3]? = some sizeArg)
    (unitAt : piece.commands.val[piece.cursor.val + 4]? = some (.Unsigned u))
    (dstAt : piece.commands.val[piece.cursor.val + 5]? = some dstArg)
    {src : FullBeam.Src} {x context value : FullVal} {d : Nat} {left : Trace} {beamProcess : Process World}
    (decoded : piece.site.context.src sizeArg = some src) (sizeValue : src.read s.frame.regs = some x)
    (contextAt : s.frame.regs 2048 = some context)
    (inRange : ArgInRange piece.state sizeArg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (kept : ∀ {v : ssa.ValId} {st : FnLift},
      FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v, st) →
      st.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st.val_types.val.length < 2 ^ 32 ∧
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st.val_types.val[id.val]? = some ty →
        piece.site.fn.val_types.val[id.val]? = some ty)
    {handler : Handler} (lands : piece.EdgeLands program sizeArg handler)
    (sourceAt : ∀ flags sizeFlag : U32,
      FnLift.bs_flags piece.state piece.site.lifted.input flagsArg piece.site.bytecode = ok (.Ok flags) →
      FnLift.bs_default_size_flag piece.state piece.site.lifted.input sizeArg none piece.site.bytecode = ok (.Ok sizeFlag) →
      source.fetch s.frame.point = some (.reference (.exec (.bsGetInteger (UScalar.cast .U32 u).val
        (CoreToFullSsa.flagEndian (flags ||| sizeFlag)) ((flags ||| sizeFlag).val.testBit 2)) [.reg 2048, src] [d] none)) ∧
      Prim.eval runtime s.currentModule s.process (.bsGetInteger (UScalar.cast .U32 u).val
        (CoreToFullSsa.flagEndian (flags ||| sizeFlag)) ((flags ||| sizeFlag).val.testBit 2)) [context, x] =
        .values [value] beamProcess left)
    (budgets : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    {dstReg : LiftFrame.Register} (dstIs : dstArg = dstReg.operand) (slotIs : d = dstReg.beamSlot)
    (dstRange : dstReg.inRange piece.state) (aliasFree : dstReg.unaliased piece.state)
    (notSnapshot : d ≠ 2048)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      piece.cursor.val + 6 < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  obtain ⟨flags, sizeFlag, size, dst, afterRead, afterExc, afterPrim, exc, flagsRun, sizeFlagRun, readRun, excRun,
    primRun, writeRun, width, _⟩ := LiftLiteral.integer_parts tagAt named flagsAt sizeAt unitAt dstAt commandRun
  obtain ⟨raw, rfl⟩ := LiftExcEdge.exc_edge_some
    (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact nonempty) excRun
  obtain ⟨litsKept, _, typesKept⟩ := kept readRun
  obtain ⟨blocksFit, valuesFit, landsOf⟩ := lands readRun excRun
  have later : ∀ row, next.blocks.val[piece.current.val]? = some row →
      row.instrs.val <+: piece.original.instrs.val := by
    intro row rowAt
    obtain ⟨k'', next', after, r, k, commandRun', rest, _, dispatch⟩ := piece.next_command stopAt within
    rw [commandRun] at commandRun'
    obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
    obtain ⟨index, _, emission⟩ :=
      piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
    obtain ⟨mid, midAt, _, rowMid⟩ := rest.grows.rows.1 _ _ rowAt
    obtain ⟨final, finalAt, _, midFinal⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ midAt
    obtain rfl := Option.some.inj (piece.originalAt.symm.trans finalAt)
    exact rowMid.trans midFinal
  obtain ⟨ready, events, readRow, nextRow, dsts, dense, body, rawReached, setup, done, sizeRead, readKept, active, nextAt,
      rowWidth, grows, dstsVal, rank, translated, fetched, afterEq, dstFresh, readLonger⟩ :=
    piece.read_edge_prim_row (runtime := runtime) projected unique fits readRun excRun primRun writeRun later
      decoded sizeValue inRange linked litsKept typesKept blocksFit valuesFit (fun reached => (landsOf reached).1)
  obtain ⟨target, targetAt, _⟩ := (landsOf rawReached).2 dense rank
  obtain rfl := get_integer_caught_lowered targetAt translated
  have twoVal : (LiftLiteral.twoValues piece.context size).val = [piece.context, size] := by
    simp [LiftLiteral.twoValues, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  simp only [dstsVal, twoVal, List.map_cons, List.map_nil] at fetched
  have contextKept := readKept.kept _ piece.context_old
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have readGrows : piece.prefixRow.instrs.val <+: readRow.instrs.val := done.grows
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  have modules : s.currentModule = t.currentModule := piece.same_module
  obtain ⟨sourceAt, sourceEval⟩ := sourceAt flags sizeFlag flagsRun sizeFlagRun
  obtain ⟨ssaProcess, right, eval, observe, processes⟩ :=
    prim_eval_reds runtime _ budgets sourceEval ready.process setup.process
  rw [modules] at eval
  subst dstIs
  obtain ⟨registers, sized, handlers⟩ :=
    piece.write_relations (value := value) done afterEq dstFresh dstRange aliasFree writeRun
  rw [← slotIs] at registers handlers
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
      CoreToFullSsa.operand piece.site.entry.params.val size].mapM (FullSsa.Operand.read ready.frame.regs) =
      some [context, x] := by
    have ctxRead : (CoreToFullSsa.operand piece.site.entry.params.val piece.context).read ready.frame.regs =
        some context := by
      have snap := piece.snapshot
      rw [contextAt] at snap
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at sizeRead ⊢
      rw [contextKept, ← snap]
    simp only [List.mapM_cons, List.mapM_nil, ctxRead, sizeRead]
    rfl
  have older : piece.context.val < dst.val := by
    have := piece.context_old
    omega
  exact piece.caught_prim_step stopAt within commandRun active nextAt grows setup fetched
    (by have := readGrows.length_le; rw [point, rowWidth]; simp only; omega)
    (by rw [point])
    sourceAt (by
      have ctxSrc : FullBeam.Src.read s.frame.regs (.reg 2048) = some context := contextAt
      simp only [List.mapM_cons, List.mapM_nil, ctxSrc, sizeValue]
      rfl) sourceEval targetRead
    (by rw [sameModule]; exact eval) observe processes saved registers sized handlers
    (snapshot_write (piece.snapshot.trans contextKept.symm) notSnapshot older) (by rw [width] at *; exact lastPc)

open BeamcProofs.Top.LiftReadPrefix in
/-- **A read and a result primitive that fails, in a `try`.** As `read_prim_fail`, with the row's
edge into the innermost handler: the source enters it and the target takes the caught primitive's
edge (`failed_caught_raise`). -/
theorem MatchPiecePlacement.read_prim_fail_caught {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg dstArg : beam.BeamArg} {v dst : ssa.ValId} {readState afterExc afterPrim next : FnLift}
    {op : ssa.PrimOp} {refOp : Prim} {raw : ssa.BlockId}
    (shape : ∀ (dsts args : alloc.vec.Vec ssa.ValId) (edge : ssa.BlockId) (target : LiftSsaExt.ExceptionTarget)
      (body : LiftSsaExt.Block),
      LiftSsaExt.exceptionTarget piece.site.fn piece.site.base edge = some target →
      program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val
        (.Prim dsts op args (some edge)) (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      body = .caughtPrimitive (.reference refOp) (args.val.map (CoreToFullSsa.operand piece.site.entry.params.val))
        (dsts.val.map (CoreToFullSsa.slot piece.site.entry.params.val)) target)
    (readRun : FnLift.read piece.state piece.site.lifted.input arg piece.site.bytecode = ok (.Ok v, readState))
    (excRun : FnLift.exc_edge readState piece.site.lifted.input piece.site.bytecode = ok (.Ok (some raw), afterExc))
    (primRun : FnLift.prim1 afterExc op (LiftLiteral.twoValues piece.context v) .Term (some raw) = ok (dst, afterPrim))
    (writeRun : FnLift.write afterPrim piece.site.lifted.input dstArg dst piece.site.bytecode = ok (.Ok (), next))
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val)
    {src : FullBeam.Src} {x context : FullVal} {dsts : List Nat} {exc : Exception} {beamProcess : Process World}
    {left : Trace}
    (decoded : piece.site.context.src arg = some src) (sizeValue : src.read s.frame.regs = some x)
    (contextAt : s.frame.regs 2048 = some context)
    (inRange : ArgInRange piece.state arg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: piece.site.lifted.emitted.new_lits.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      piece.site.fn.val_types.val[id.val]? = some ty)
    {handler : Handler} {outer : List Handler} (sourceActive : s.frame.handlers = handler :: outer)
    (lands : piece.EdgeLands program arg handler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec refOp [.reg 2048, src] dsts none)))
    (sourceEval : refOp.eval runtime s.currentModule s.process [context, x] = .failed exc beamProcess left)
    (budgets : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨blocksFit, valuesFit, landsOf⟩ := lands readRun excRun
  obtain ⟨ready, events, readRow, nextRow, dstsV, dense, body, rawReached, setup, done, sizeRead, readKept, _, _, _, _,
      dstsVal, rank, translated, fetched, _, _, _⟩ :=
    piece.read_edge_prim_row (runtime := runtime) projected unique fits readRun excRun primRun writeRun later
      decoded sizeValue inRange linked litsKept typesKept blocksFit valuesFit (fun reached => (landsOf reached).1)
  obtain ⟨target, targetAt, meets⟩ := (landsOf rawReached).2 dense rank
  obtain rfl := shape _ _ _ _ _ targetAt translated
  have contextKept := readKept.kept _ piece.context_old
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  have modules : s.currentModule = t.currentModule := piece.same_module
  obtain ⟨ssaProcess, eval, processes⟩ :=
    prim_eval_reds_failed runtime _ budgets sourceEval ready.process setup.process
  rw [modules, ← sameModule] at eval
  have twoVal : (LiftLiteral.twoValues piece.context v).val = [piece.context, v] := by
    simp [LiftLiteral.twoValues, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  have targetRead : ((LiftLiteral.twoValues piece.context v).val.map
      (CoreToFullSsa.operand piece.site.entry.params.val)).mapM (FullSsa.Operand.read ready.frame.regs) =
      some [context, x] := by
    have ctxRead : (CoreToFullSsa.operand piece.site.entry.params.val piece.context).read ready.frame.regs =
        some context := by
      have snap := piece.snapshot
      rw [contextAt] at snap
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at sizeRead ⊢
      rw [contextKept, ← snap]
    rw [twoVal]
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, ctxRead, sizeRead]
    rfl
  have sourceRead : [FullBeam.Src.reg 2048, src].mapM (FullBeam.Src.read s.frame.regs) = some [context, x] := by
    have ctxSrc : FullBeam.Src.read s.frame.regs (.reg 2048) = some context := contextAt
    simp only [List.mapM_cons, List.mapM_nil, ctxSrc, sizeValue]
    rfl
  exact failed_caught_raise sourceAt sourceRead sourceEval setup fetched targetRead eval rfl processes
    sourceActive piece.handlers.2.1
    (meets _ sourceActive _ (by have moved := congrArg Point.modAtom done.point; exact moved)
      done.startRegisters) saved

open BeamcProofs.Top.LiftReadPrefix in
/-- **A read, the handler edge, then the skip with that edge** (`skip` in a `try`). As
`read_skip_row` with `exc_edge` between the read and the effect row (as `read_edge_prim_row`). -/
theorem MatchPiecePlacement.read_edge_skip_row {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [ProgOf core] {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg : beam.BeamArg} {v : ssa.ValId} {readState afterExc next : FnLift} {sizeFlag : U32} {raw : ssa.BlockId}
    (readRun : FnLift.read piece.state piece.site.lifted.input arg piece.site.bytecode = ok (.Ok v, readState))
    (excRun : FnLift.exc_edge readState piece.site.lifted.input piece.site.bytecode = ok (.Ok (some raw), afterExc))
    (primRun : FnLift.prim0 afterExc (.BsSkip .Integer 1#u32 sizeFlag) (LiftLiteral.twoValues piece.context v)
      (some raw) = ok next)
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val)
    {src : FullBeam.Src} {x : FullVal}
    (decoded : piece.site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (inRange : ArgInRange piece.state arg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: piece.site.lifted.emitted.new_lits.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      piece.site.fn.val_types.val[id.val]? = some ty)
    (blocksFit : readState.blocks.val.length < 2 ^ 32)
    (valuesFit : afterExc.val_types.val.length < 2 ^ 32)
    (rawAt : LiftReachability.Reachable piece.site.lifted.emitted.blocks raw.val →
      ∃ r, piece.site.lifted.emitted.blocks.val[raw.val]? = some r) :
    ∃ (ready : State World) (events : Trace) (readRow nextRow : ssa.SsaBlock) (dense : ssa.BlockId)
      (body : LiftSsaExt.Block),
      LiftReachability.Reachable piece.site.lifted.emitted.blocks raw.val ∧
      LiftBranchTrace.Prefix runtime program t ready events ∧ RowReadDone piece.toRowSite readState readRow ready ∧
      (CoreToFullSsa.operand piece.site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows piece.site.entry.params.val piece.state readState v t ready ∧
      next.cur = some piece.current ∧ next.blocks.val[piece.current.val]? = some nextRow ∧
      nextRow.instrs.val.length = readRow.instrs.val.length + 1 ∧
      piece.prefixRow.instrs.val <+: nextRow.instrs.val ∧
      dense.val = LiftNumbering.reachableRank piece.site.visited.val raw.val ∧
      program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val
        (.Prim (alloc.vec.Vec.new ssa.ValId) (.BsSkip .Integer 1#u32 sizeFlag) (LiftLiteral.twoValues piece.context v)
          (some dense)) (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body ∧
      program.fetch ready.frame.point = some body ∧
      next = { readState with val_types := next.val_types, blocks := next.blocks } := by
  have mono := read_mono readRun piece.active
  obtain ⟨readRow, rowAt, readGrows⟩ := mono.row _ piece.prefixAt
  have activeRead : readState.cur = some piece.current := mono.fields.2.2.1.trans piece.active
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, excCur, _, _, excBlocks, _⟩ := LiftExcEdge.exc_edge_row excRun blocksFit
  obtain ⟨_, _, typesPrefix, excShape⟩ := LiftExcEdge.exc_edge_frame excRun blocksFit
  have rowIn := (List.getElem?_eq_some_iff.mp rowAt).1
  have rowAtExc : afterExc.blocks.val[piece.current.val]? = some readRow := by
    rw [excBlocks, List.getElem?_append_left rowIn]
    exact rowAt
  have activeExc : afterExc.cur = some piece.current := excCur.trans activeRead
  obtain ⟨nextRow, active, nextAt, body, nextEq⟩ := prim0_shape primRun activeExc rowAtExc
  have readLater : readRow.instrs.val <+: piece.original.instrs.val := by
    have whole := later nextRow nextAt
    rw [body] at whole
    exact (List.prefix_append _ _).trans whole
  obtain ⟨ready, prefixRun, done, operandRead, kept⟩ := read_step_row (World := World) (runtime := runtime)
    piece.toRowSite projected unique fits (RowReadDone.start piece.toRowSite) readRun decoded value inRange linked
    litsKept rowAt readLater typesKept piece.site.lifted.fits.2
    (show piece.state.val_types.val.length < 2 ^ 32 by
      have := mono.types.length_le
      have := typesPrefix.length_le
      have := valuesFit
      omega)
  have inOriginal : piece.original.instrs.val[piece.prefixRow.instrs.val.length +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length)]? =
      some (.Prim (alloc.vec.Vec.new ssa.ValId) (.BsSkip .Integer 1#u32 sizeFlag)
        (LiftLiteral.twoValues piece.context v) (some raw)) := by
    have longer := readGrows.length_le
    obtain ⟨suffix, whole⟩ := later nextRow nextAt
    rw [show piece.prefixRow.instrs.val.length + (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) =
      readRow.instrs.val.length by omega, ← whole, body, List.append_assoc,
      List.getElem?_append_right (by omega)]
    simp
  have rawReached : LiftReachability.Reachable piece.site.lifted.emitted.blocks raw.val := by
    obtain ⟨ts, tsRun, cap⟩ := term_cap_of piece.originalAt piece.reachable
    exact .edge piece.reachable (instr_successor piece.originalAt tsRun cap inOriginal
      (by first | rfl | simp [ssa.verify.instr_edge]))
  obtain ⟨dense, lowered, rank, translated, fetched⟩ := piece.fetch_edge_prim projected
    (LiftSsaExt.module_function_at_of_callee unique piece.site.linked) fits inOriginal rawReached (rawAt rawReached)
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  refine ⟨ready, [], readRow, nextRow, dense, lowered, rawReached, prefixRun, done, operandRead, kept, active,
    nextAt, by rw [body]; simp, readGrows.trans (by rw [body]; exact List.prefix_append _ _), rank, translated,
    by rw [point]; exact fetched, ?_⟩
  have typesEq : next.val_types = afterExc.val_types := by
    have h := congrArg FnLift.val_types nextEq
    exact h
  rw [typesEq]
  calc next = _ := nextEq
    _ = _ := by rw [excShape]

open BeamcProofs.Top.LiftPrimDispatchSites in
/-- `effect_relations`, for a command whose lifter state also grew its value types (a `catch`
edge's `CatchValue`). -/
theorem MatchPiecePlacement.effect_relations_typed {World : Type} {core : ssa.SsaProgram} [ProgOf core]
    {s t ready : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    {readState next : FnLift} {readRow : ssa.SsaBlock}
    (done : BeamcProofs.Top.LiftReadPrefix.RowReadDone piece.toRowSite readState readRow ready)
    (nextEq : next = { readState with val_types := next.val_types, blocks := next.blocks }) :
    LiftFrame.RegistersAgree next piece.site.entry.params.val s.frame.regs ready.frame.regs ∧
      LiftFrame.RegistersSized next ∧
      FrameHandlersAgree piece.site.context next (s.advance.withRegs s.frame.regs).frame
        (ready.advance.withRegs ready.frame.regs).frame := by
  obtain ⟨_, sameRegs, sameLay, _, _, _⟩ := done.frame
  have regsRead : readState.regs = piece.state.regs := sameRegs
  have layRead : readState.lay = piece.state.lay := sameLay
  have regsN : next.regs = readState.regs := by
    have h := congrArg FnLift.regs nextEq
    exact h
  have layN : next.lay = readState.lay := by
    have h := congrArg FnLift.lay nextEq
    exact h
  have stackN : next.hstack = readState.hstack := by
    have h := congrArg FnLift.hstack nextEq
    exact h
  refine ⟨done.registers.transport (by rw [regsN]) layN, ?_, handlers_advance (piece.handlers_ready done) stackN⟩
  obtain ⟨exact, small⟩ := piece.registerWidth
  exact ⟨by rw [regsN, layN, regsRead, layRead]; exact exact, by rw [regsN, regsRead]; exact small⟩

/-- **A caught effect command at a piece** (`skip` in a `try`). As `effect_step`, with the target row
a caught primitive. -/
theorem MatchPiecePlacement.caught_effect_step {World : Type} {runtime : Runtime World}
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
    {op : Prim} {src : List FullBeam.Src} {top : LiftSsaExt.Primitive} {handler : LiftSsaExt.ExceptionTarget}
    {operands : List FullSsa.Operand}
    {args : List FullVal} {left right : Trace} {beamProcess ssaProcess : Process World}
    (targetAt : program.fetch ready.frame.point = some (.caughtPrimitive top operands [] handler))
    (readyPc : ready.frame.point.pc + 1 =
      t.frame.point.pc + (nextRow.instrs.val.length - piece.prefixRow.instrs.val.length))
    (readyModule : ready.frame.point.modAtom = t.frame.point.modAtom)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec op src [] none)))
    (sourceRead : src.mapM (FullBeam.Src.read s.frame.regs) = some args)
    (sourceEval : op.eval runtime s.currentModule s.process args = .values [] beamProcess left)
    (targetRead : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some args)
    (targetEval : top.eval runtime ready.currentModule ready.process args = .values [] ssaProcess right)
    (observe : eraseInternalEvents left = eraseInternalEvents right)
    (processes : { beamProcess with reds := 0 } = { ssaProcess with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (registers : LiftFrame.RegistersAgree next piece.site.entry.params.val s.frame.regs ready.frame.regs)
    (registerWidth : LiftFrame.RegistersSized next)
    (handlers : FrameHandlersAgree piece.site.context next (s.advance.withRegs s.frame.regs).frame
      (ready.advance.withRegs ready.frame.regs).frame)
    (snapshot : s.frame.regs 2048 = ready.frame.regs (CoreToFullSsa.slot piece.site.entry.params.val piece.context))
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      k'.val < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  intro tr s' step
  have destination := piece.land stopAt within commandRun active nextAt grows
    (s' := (s.advance.withRegs s.frame.regs).frame)
    (t' := (ready.advance.withRegs ready.frame.regs).frame)
    (by simp [State.advance, State.atPc, State.withRegs])
    (by simp [State.advance, State.atPc, State.withRegs, readyPc, readyModule])
    registers registerWidth handlers snapshot lastPc
  exact caught_piece_values_step sourceAt sourceRead sourceEval (by simp [RegFile.writeMany]) setup targetAt
    targetRead targetEval observe processes (by simp [FullSsa.bindResults]) destination saved step

open BeamcProofs.Top.LiftReadPrefix in
/-- **A `skip` piece step in a `try`.** As `skip_step`, with the row's edge into the handler
(`read_edge_skip_row`) and the caught `bsSkipInteger 1` (`skip_integer_caught_lowered`). -/
theorem MatchPiecePlacement.skip_caught_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    (nonempty : piece.state.hstack.val ≠ [])
    {i : U32} {sizeArg : beam.BeamArg}
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "skip")
    (sizeAt : piece.commands.val[piece.cursor.val + 1]? = some sizeArg)
    {src : FullBeam.Src} {x context : FullVal} {left : Trace} {beamProcess : Process World}
    (decoded : piece.site.context.src sizeArg = some src) (sizeValue : src.read s.frame.regs = some x)
    (contextAt : s.frame.regs 2048 = some context)
    (inRange : ArgInRange piece.state sizeArg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (kept : ∀ {v : ssa.ValId} {st : FnLift},
      FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v, st) →
      st.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st.val_types.val.length < 2 ^ 32 ∧
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st.val_types.val[id.val]? = some ty →
        piece.site.fn.val_types.val[id.val]? = some ty)
    {handler : Handler} (lands : piece.EdgeLands program sizeArg handler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec (.bsSkip 1) [.reg 2048, src] [] none)))
    (sourceEval : Prim.eval runtime s.currentModule s.process (.bsSkip 1) [context, x] = .values [] beamProcess left)
    (budgets : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      piece.cursor.val + 2 < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  obtain ⟨size, afterRead, afterExc, exc, sizeFlag, readRun, excRun, _, primRun, width⟩ :=
    LiftLiteral.skip_parts tagAt named sizeAt commandRun
  obtain ⟨raw, rfl⟩ := LiftExcEdge.exc_edge_some
    (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact nonempty) excRun
  obtain ⟨litsKept, _, typesKept⟩ := kept readRun
  obtain ⟨blocksFit, valuesFit, landsOf⟩ := lands readRun excRun
  have later : ∀ row, next.blocks.val[piece.current.val]? = some row →
      row.instrs.val <+: piece.original.instrs.val := by
    intro row rowAt
    obtain ⟨k'', next', after, r, k, commandRun', rest, _, dispatch⟩ := piece.next_command stopAt within
    rw [commandRun] at commandRun'
    obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
    obtain ⟨index, _, emission⟩ :=
      piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
    obtain ⟨mid, midAt, _, rowMid⟩ := rest.grows.rows.1 _ _ rowAt
    obtain ⟨final, finalAt, _, midFinal⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ midAt
    obtain rfl := Option.some.inj (piece.originalAt.symm.trans finalAt)
    exact rowMid.trans midFinal
  obtain ⟨ready, events, readRow, nextRow, dense, body, rawReached, setup, done, sizeRead, readKept, active, nextAt, rowWidth,
      grows, rank, translated, fetched, nextEq⟩ :=
    piece.read_edge_skip_row (runtime := runtime) projected unique fits readRun excRun primRun later decoded
      sizeValue inRange linked litsKept typesKept blocksFit valuesFit (fun reached => (landsOf reached).1)
  obtain ⟨target, targetAt, _⟩ := (landsOf rawReached).2 dense rank
  obtain rfl := skip_integer_caught_lowered targetAt translated
  have twoVal : (LiftLiteral.twoValues piece.context size).val = [piece.context, size] := by
    simp [LiftLiteral.twoValues, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  simp only [twoVal, List.map_cons, List.map_nil] at fetched
  have contextKept := readKept.kept _ piece.context_old
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have readGrows : piece.prefixRow.instrs.val <+: readRow.instrs.val := done.grows
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  have modules : s.currentModule = t.currentModule := piece.same_module
  obtain ⟨ssaProcess, right, eval, observe, processes⟩ :=
    prim_eval_reds runtime _ budgets sourceEval ready.process setup.process
  rw [modules, ← LiftBinaryEvalAgree.bsSkipInteger_eval] at eval
  obtain ⟨registers, sized, handlers⟩ := piece.effect_relations_typed done nextEq
  have snap := piece.snapshot
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
      CoreToFullSsa.operand piece.site.entry.params.val size].mapM (FullSsa.Operand.read ready.frame.regs) =
      some [context, x] := by
    have ctxRead : (CoreToFullSsa.operand piece.site.entry.params.val piece.context).read ready.frame.regs =
        some context := by
      have snap' := snap
      rw [contextAt] at snap'
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at sizeRead ⊢
      rw [contextKept, ← snap']
    simp only [List.mapM_cons, List.mapM_nil, ctxRead, sizeRead]
    rfl
  exact piece.caught_effect_step stopAt within commandRun active nextAt grows setup fetched
    (by have := readGrows.length_le; rw [point, rowWidth]; simp only; omega)
    (by rw [point])
    sourceAt (by
      have ctxSrc : FullBeam.Src.read s.frame.regs (.reg 2048) = some context := contextAt
      simp only [List.mapM_cons, List.mapM_nil, ctxSrc, sizeValue]
      rfl) sourceEval targetRead
    (by rw [sameModule]; exact eval) observe processes saved registers sized handlers
    (by rw [snap, contextKept]) (by rw [width] at *; exact lastPc)

open BeamcProofs.Top.LiftReadPrefix in
/-- **A failing `skip`, in a `try`.** As `read_skip_fail`, through the caught row
(`failed_caught_raise`). -/
theorem MatchPiecePlacement.read_skip_fail_caught {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg : beam.BeamArg} {v : ssa.ValId} {readState afterExc next : FnLift} {sizeFlag : U32} {raw : ssa.BlockId}
    (readRun : FnLift.read piece.state piece.site.lifted.input arg piece.site.bytecode = ok (.Ok v, readState))
    (excRun : FnLift.exc_edge readState piece.site.lifted.input piece.site.bytecode = ok (.Ok (some raw), afterExc))
    (primRun : FnLift.prim0 afterExc (.BsSkip .Integer 1#u32 sizeFlag) (LiftLiteral.twoValues piece.context v)
      (some raw) = ok next)
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val)
    {src : FullBeam.Src} {x context : FullVal} {exc : Exception} {beamProcess : Process World} {left : Trace}
    (decoded : piece.site.context.src arg = some src) (sizeValue : src.read s.frame.regs = some x)
    (contextAt : s.frame.regs 2048 = some context)
    (inRange : ArgInRange piece.state arg)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (litsKept : readState.new_lits.val <+: piece.site.lifted.emitted.new_lits.val)
    (typesKept : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      piece.site.fn.val_types.val[id.val]? = some ty)
    {handler : Handler} {outer : List Handler} (sourceActive : s.frame.handlers = handler :: outer)
    (lands : piece.EdgeLands program arg handler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec (.bsSkip 1) [.reg 2048, src] [] none)))
    (sourceEval : Prim.eval runtime s.currentModule s.process (.bsSkip 1) [context, x] = .failed exc beamProcess left)
    (budgets : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨blocksFit, valuesFit, landsOf⟩ := lands readRun excRun
  obtain ⟨ready, events, readRow, nextRow, dense, body, rawReached, setup, done, sizeRead, readKept, _, _, _, _, rank,
      translated, fetched, _⟩ :=
    piece.read_edge_skip_row (runtime := runtime) projected unique fits readRun excRun primRun later decoded
      sizeValue inRange linked litsKept typesKept blocksFit valuesFit (fun reached => (landsOf reached).1)
  obtain ⟨target, targetAt, meets⟩ := (landsOf rawReached).2 dense rank
  obtain rfl := skip_integer_caught_lowered targetAt translated
  have twoVal : (LiftLiteral.twoValues piece.context v).val = [piece.context, v] := by
    simp [LiftLiteral.twoValues, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  simp only [twoVal, List.map_cons, List.map_nil] at fetched
  have contextKept := readKept.kept _ piece.context_old
  have point : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (readRow.instrs.val.length - piece.prefixRow.instrs.val.length) } := done.point
  have sameModule : ready.currentModule = t.currentModule := by
    simp [State.currentModule, point]
  have modules : s.currentModule = t.currentModule := piece.same_module
  obtain ⟨ssaProcess, eval, processes⟩ :=
    prim_eval_reds_failed runtime _ budgets sourceEval ready.process setup.process
  rw [modules, ← sameModule, ← LiftBinaryEvalAgree.bsSkipInteger_eval] at eval
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context,
      CoreToFullSsa.operand piece.site.entry.params.val v].mapM (FullSsa.Operand.read ready.frame.regs) =
      some [context, x] := by
    have ctxRead : (CoreToFullSsa.operand piece.site.entry.params.val piece.context).read ready.frame.regs =
        some context := by
      have snap := piece.snapshot
      rw [contextAt] at snap
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at sizeRead ⊢
      rw [contextKept, ← snap]
    simp only [List.mapM_cons, List.mapM_nil, ctxRead, sizeRead]
    rfl
  have sourceRead : [FullBeam.Src.reg 2048, src].mapM (FullBeam.Src.read s.frame.regs) = some [context, x] := by
    have ctxSrc : FullBeam.Src.read s.frame.regs (.reg 2048) = some context := contextAt
    simp only [List.mapM_cons, List.mapM_nil, ctxSrc, sizeValue]
    rfl
  exact failed_caught_raise sourceAt sourceRead sourceEval setup fetched targetRead eval rfl processes
    sourceActive piece.handlers.2.1
    (meets _ sourceActive _ (by have moved := congrArg Point.modAtom done.point; exact moved)
      done.startRegisters) saved

/-- A `get_tail` row with a handler edge lowers to the caught `bsGetTail`. The program is the
extended projection: a reference program has no handler (`LiftSsaExt.reference_no_handler`). -/
theorem get_tail_caught_lowered {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {external : Exports} (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    {f : ssa.SsaFunction} {base : Nat} (member : f ∈ core.functions.val)
    (placed : CoreToFullSsa.ModuleFunctionAt core f base) {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId}
    {edge : ssa.BlockId} {handler : LiftSsaExt.ExceptionTarget} {body : LiftSsaExt.Block}
    (target : LiftSsaExt.exceptionTarget f base edge = some handler)
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts .BsGetTail args (some edge))
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body) :
    body = .caughtPrimitive (.reference .bsGetTail) (args.val.map (CoreToFullSsa.operand entry))
      (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  cases program with
  | reference old => exact (LiftSsaExt.reference_no_handler projected member placed target).elim
  | extended =>
    exact LiftSsaExt.bs_get_tail_caught (link := CoreToFullSsa.programLink (funIndex := funIndex) core) target lowered

/-- **The `get_tail` row of a piece, in a `try`.** As `tail_row`, with `exc_edge`'s edge on the row
(`fetch_edge_prim`). -/
theorem MatchPiecePlacement.tail_edge_row {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {afterExc afterPrim next : FnLift} {dst : ssa.ValId} {dstArg : beam.BeamArg} {raw : ssa.BlockId}
    (excRun : FnLift.exc_edge piece.state piece.site.lifted.input piece.site.bytecode = ok (.Ok (some raw), afterExc))
    (primRun : FnLift.prim1 afterExc .BsGetTail (LiftLiteral.oneValue piece.context) .Term (some raw) =
      ok (dst, afterPrim))
    (writeRun : FnLift.write afterPrim piece.site.lifted.input dstArg dst piece.site.bytecode = ok (.Ok (), next))
    (blocksFit : piece.state.blocks.val.length < 2 ^ 32)
    (valuesFit : afterExc.val_types.val.length < 2 ^ 32)
    (rawAt : LiftReachability.Reachable piece.site.lifted.emitted.blocks raw.val →
      ∃ r, piece.site.lifted.emitted.blocks.val[raw.val]? = some r)
    (later : ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val) :
    ∃ (nextRow : ssa.SsaBlock) (dsts : alloc.vec.Vec ssa.ValId) (dense : ssa.BlockId) (body : LiftSsaExt.Block),
      LiftReachability.Reachable piece.site.lifted.emitted.blocks raw.val ∧
      afterPrim = { piece.state with val_types := afterPrim.val_types, blocks := afterPrim.blocks } ∧
      piece.state.val_types.val.length ≤ dst.val ∧
      next.cur = some piece.current ∧ next.blocks.val[piece.current.val]? = some nextRow ∧
      nextRow.instrs.val.length = piece.prefixRow.instrs.val.length + 1 ∧
      piece.prefixRow.instrs.val <+: nextRow.instrs.val ∧
      dsts.val = [dst] ∧
      dense.val = LiftNumbering.reachableRank piece.site.visited.val raw.val ∧
      program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val
        (.Prim dsts .BsGetTail (LiftLiteral.oneValue piece.context) (some dense)) (CoreToFullSsa.programLink (funIndex := funIndex) core) =
        some body ∧
      program.fetch t.point = some body := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, excCur, _, _, excBlocks, _⟩ := LiftExcEdge.exc_edge_row excRun blocksFit
  obtain ⟨_, _, typesPrefix, excShape⟩ := LiftExcEdge.exc_edge_frame excRun blocksFit
  have rowIn := (List.getElem?_eq_some_iff.mp piece.prefixAt).1
  have rowAtExc : afterExc.blocks.val[piece.current.val]? = some piece.prefixRow := by
    rw [excBlocks, List.getElem?_append_left rowIn]
    exact piece.prefixAt
  have activeExc : afterExc.cur = some piece.current := excCur.trans piece.active
  obtain ⟨nextRow, dsts, afterEq, _, number, rowAt, dstsVal, body⟩ :=
    prim1_shape primRun valuesFit activeExc rowAtExc
  obtain ⟨sameBlocks, sameCur⟩ := write_fields writeRun
  have activeAfter : afterPrim.cur = some piece.current := by rw [afterEq]; exact activeExc
  have nextAt : next.blocks.val[piece.current.val]? = some nextRow := by rw [sameBlocks]; exact rowAt
  have inOriginal : piece.original.instrs.val[piece.prefixRow.instrs.val.length + 0]? =
      some (.Prim dsts .BsGetTail (LiftLiteral.oneValue piece.context) (some raw)) := by
    obtain ⟨suffix, whole⟩ := later nextRow nextAt
    rw [← whole, body, Nat.add_zero, List.append_assoc, List.getElem?_append_right (by omega)]
    simp
  have rawReached : LiftReachability.Reachable piece.site.lifted.emitted.blocks raw.val := by
    obtain ⟨ts, tsRun, cap⟩ := term_cap_of piece.originalAt piece.reachable
    exact .edge piece.reachable (instr_successor piece.originalAt tsRun cap inOriginal
      (by first | rfl | simp [ssa.verify.instr_edge]))
  obtain ⟨dense, lowered, rank, translated, fetched⟩ := piece.fetch_edge_prim projected
    (LiftSsaExt.module_function_at_of_callee unique piece.site.linked) fits inOriginal rawReached (rawAt rawReached)
  refine ⟨nextRow, dsts, dense, lowered, rawReached, ?_, ?_, by rw [sameCur]; exact activeAfter, nextAt, by rw [body]; simp,
    by rw [body]; exact List.prefix_append _ _, dstsVal, rank, translated, by simpa using fetched⟩
  · calc afterPrim = _ := afterEq
      _ = _ := by rw [excShape]
  · rw [number]
    exact typesPrefix.length_le

/-- **A `get_tail` piece step in a `try`.** As `tail_step`, through the caught `bsGetTail`. -/
theorem MatchPiecePlacement.tail_caught_step {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    (nonempty : piece.state.hstack.val ≠ [])
    {i : U32} {dstArg : beam.BeamArg} {d : Nat}
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "get_tail")
    (dstAt : piece.commands.val[piece.cursor.val + 3]? = some dstArg)
    {handler : Handler} (lands : piece.EdgeLandsFrom program piece.state handler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .bsGetTail [.reg 2048] [d])))
    {context value : FullVal} {left : Trace} {beamProcess : Process World}
    (contextAt : s.frame.regs 2048 = some context)
    (sourceEval : Prim.eval runtime s.currentModule s.process .bsGetTail [context] =
      .values [value] beamProcess left)
    (processes : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    {dstReg : LiftFrame.Register} (dstIs : dstArg = dstReg.operand) (slotIs : d = dstReg.beamSlot)
    (dstRange : dstReg.inRange piece.state) (aliasFree : dstReg.unaliased piece.state)
    (notSnapshot : d ≠ 2048)
    (lastPc : piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
      piece.cursor.val + 4 < piece.commands.val.length) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  obtain ⟨dst, afterExc, afterPrim, exc, excRun, primRun, writeRun, width⟩ :=
    LiftLiteral.tail_parts tagAt named dstAt commandRun
  obtain ⟨raw, rfl⟩ := LiftExcEdge.exc_edge_some nonempty excRun
  obtain ⟨blocksFit, valuesFit, landsOf⟩ := lands excRun
  have later : ∀ row, next.blocks.val[piece.current.val]? = some row →
      row.instrs.val <+: piece.original.instrs.val := by
    intro row rowAt
    obtain ⟨k'', next', after, r, k, commandRun', rest, _, dispatch⟩ := piece.next_command stopAt within
    rw [commandRun] at commandRun'
    obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
    obtain ⟨index, _, emission⟩ :=
      piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
    obtain ⟨mid, midAt, _, rowMid⟩ := rest.grows.rows.1 _ _ rowAt
    obtain ⟨final, finalAt, _, midFinal⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ midAt
    obtain rfl := Option.some.inj (piece.originalAt.symm.trans finalAt)
    exact rowMid.trans midFinal
  obtain ⟨nextRow, dsts, dense, body, rawReached, afterEq, dstFresh, active, nextAt, rowWidth, grows, dstsVal, rank, translated,
    fetched⟩ := piece.tail_edge_row projected unique fits excRun primRun writeRun blocksFit valuesFit (fun reached => (landsOf reached).1)
      later
  obtain ⟨target, targetAt, _⟩ := (landsOf rawReached).2 dense rank
  obtain rfl := get_tail_caught_lowered projected piece.site.lifted.installed
    (LiftSsaExt.module_function_at_of_callee unique piece.site.linked) targetAt translated
  have oneVal : (LiftLiteral.oneValue piece.context).val = [piece.context] := by
    simp [LiftLiteral.oneValue, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  simp only [dstsVal, oneVal, List.map_cons, List.map_nil] at fetched
  subst dstIs
  obtain ⟨registers, sized, handlers⟩ :=
    piece.write_relations (value := value) (BeamcProofs.Top.LiftReadPrefix.RowReadDone.start piece.toRowSite)
      afterEq dstFresh dstRange aliasFree writeRun
  rw [← slotIs] at registers handlers
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context].mapM
      (FullSsa.Operand.read t.frame.regs) = some [context] := by
    have snap := piece.snapshot
    rw [contextAt] at snap
    simp [CoreToFullSsa.operand, FullSsa.Operand.read, ← snap]
  obtain ⟨ssaProcess, right, targetEval, observe, after⟩ :=
    prim_eval_reds runtime _ processes sourceEval t.process rfl
  have modules : s.currentModule = t.currentModule := piece.same_module
  rw [modules] at targetEval
  exact piece.caught_prim_step stopAt within commandRun active nextAt grows (prefix_refl runtime program t) fetched
    (by rw [rowWidth]; omega) rfl sourceAt (by simp [FullBeam.Src.read, contextAt]) sourceEval targetRead
    targetEval observe after saved registers sized handlers
    (snapshot_write piece.snapshot notSnapshot (by have := piece.context_old; omega)) (by rw [width] at *; exact lastPc)

/-- **A failing `get_tail`, in a `try`** (`failed_caught_raise` on the piece's own row). -/
theorem MatchPiecePlacement.tail_fail_caught {World : Type} {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (piece : MatchPiecePlacement core s.frame t.frame) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    (nonempty : piece.state.hstack.val ≠ [])
    {i : U32} {dstArg : beam.BeamArg} {d : Nat}
    (tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i))
    (named : piece.site.lifted.input.m.atoms.val[i.val]? = some "get_tail")
    (dstAt : piece.commands.val[piece.cursor.val + 3]? = some dstArg)
    {handler : Handler} {outer : List Handler} (sourceActive : s.frame.handlers = handler :: outer)
    (lands : piece.EdgeLandsFrom program piece.state handler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .bsGetTail [.reg 2048] [d])))
    {context : FullVal} {exc : Exception} {left : Trace} {beamProcess : Process World}
    (contextAt : s.frame.regs 2048 = some context)
    (sourceEval : Prim.eval runtime s.currentModule s.process .bsGetTail [context] =
      .failed exc beamProcess left)
    (processes : { s.process with reds := 0 } = { t.process with reds := 0 })
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack) :
    ∀ tr s', LiftGuard.sourceStep runtime source s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
        LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  obtain ⟨dst, afterExc, afterPrim, exc', excRun, primRun, writeRun, _⟩ :=
    LiftLiteral.tail_parts tagAt named dstAt commandRun
  obtain ⟨raw, rfl⟩ := LiftExcEdge.exc_edge_some nonempty excRun
  obtain ⟨blocksFit, valuesFit, landsOf⟩ := lands excRun
  have later : ∀ row, next.blocks.val[piece.current.val]? = some row →
      row.instrs.val <+: piece.original.instrs.val := by
    intro row rowAt
    obtain ⟨k'', next', after, r, k, commandRun', rest, _, dispatch⟩ := piece.next_command stopAt within
    rw [commandRun] at commandRun'
    obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
    obtain ⟨index, _, emission⟩ :=
      piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
    obtain ⟨mid, midAt, _, rowMid⟩ := rest.grows.rows.1 _ _ rowAt
    obtain ⟨final, finalAt, _, midFinal⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ midAt
    obtain rfl := Option.some.inj (piece.originalAt.symm.trans finalAt)
    exact rowMid.trans midFinal
  obtain ⟨_, dsts, dense, body, rawReached, _, _, _, _, _, _, dstsVal, rank, translated, fetched⟩ :=
    piece.tail_edge_row projected unique fits excRun primRun writeRun blocksFit valuesFit (fun reached => (landsOf reached).1) later
  obtain ⟨target, targetAt, meets⟩ := (landsOf rawReached).2 dense rank
  obtain rfl := get_tail_caught_lowered projected piece.site.lifted.installed
    (LiftSsaExt.module_function_at_of_callee unique piece.site.linked) targetAt translated
  have oneVal : (LiftLiteral.oneValue piece.context).val = [piece.context] := by
    simp [LiftLiteral.oneValue, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
    rfl
  simp only [dstsVal, oneVal, List.map_cons, List.map_nil] at fetched
  obtain ⟨ssaProcess, eval, after⟩ := prim_eval_reds_failed runtime _ processes sourceEval t.process rfl
  have modules : s.currentModule = t.currentModule := piece.same_module
  rw [modules] at eval
  have targetRead : [CoreToFullSsa.operand piece.site.entry.params.val piece.context].mapM
      (FullSsa.Operand.read t.frame.regs) = some [context] := by
    have snap := piece.snapshot
    rw [contextAt] at snap
    simp [CoreToFullSsa.operand, FullSsa.Operand.read, ← snap]
  have sourceRead : [FullBeam.Src.reg 2048].mapM (FullBeam.Src.read s.frame.regs) = some [context] := by
    simp [FullBeam.Src.read, contextAt]
  exact failed_caught_raise sourceAt sourceRead sourceEval (prefix_refl runtime program t) fetched targetRead eval
    rfl after sourceActive piece.handlers.2.1 (meets _ sourceActive _ rfl piece.registers) saved

end BeamcProofs.Sim.BeamToSsa.LiftMixed
