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

end BeamcProofs.Sim.BeamToSsa.LiftMixed
