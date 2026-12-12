import BeamcProofs.Sim.BeamToSsa.LiftRecvEnd

/-! G4 `receive`: `wait_timeout` (26) from the production emission.

`exc_edge_grows` and `fetch_edge_instruction` are copied from #1267 (`LiftTryRaiseSites`, not yet on
main, conflicting with #1296 in `LiftMixed`); dedupe when #1267 lands. -/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.BeamToSsa.LiftRecv

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)
open ProgramSimulation (Steps)
open LiftMixed

variable {World : Type}

open private new_block_row earlier_row new_value_id from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
open BeamcProofs.Ssa (bind_eq_ok) in
/-- `exception_edge_fields` (`LiftDirectCallSites`), with the value list growing as a prefix. -/
theorem exc_edge_grows {state after : FnLift} {input : LiftInput} {index : Usize} {handler : Option ssa.BlockId}
    (run : FnLift.exc_edge state input index = ok (.Ok handler, after)) :
    after = { state with blocks := after.blocks, val_types := after.val_types } ∧
    state.val_types.val <+: after.val_types.val ∧
    after.val_types.val.length ≤ state.val_types.val.length + 1 ∧
    (state.blocks.val.length < 2 ^ 32 →
      ∀ (i : Nat) row, state.blocks.val[i]? = some row → after.blocks.val[i]? = some row) ∧
    state.blocks.val.length ≤ after.blocks.val.length ∧
    (handler = none ↔ state.hstack.val = []) := by
  unfold FnLift.exc_edge at run
  simp only [alloc.vec.Vec.is_empty, bind_ok] at run
  split at run
  · rename_i empty
    obtain ⟨none, same⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain rfl := core.result.Result.Ok.inj none
    subst after
    exact ⟨rfl, List.prefix_refl _, by omega, fun _ _ _ found => found, le_refl _, by simpa using empty⟩
  · rename_i occupied
    have guardedRow : state.hstack.val ≠ [] := by simpa using occupied
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, target, isCatch⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨resolution, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases resolution with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok destination =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨number, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases (Prod.mk.inj (Result.ok_injective run)).1
        · obtain ⟨⟨t, fresh⟩, added, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨id, named⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
          simp only [lift, bind_ok] at run
          obtain ⟨caught, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨edge, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases edge with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
          | Ok args =>
            simp only [bind_ok] at run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨row, put⟩, updated, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨some, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            obtain rfl := core.result.Result.Ok.inj some
            obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ updated
            obtain ⟨freshShape, last, rows⟩ : fresh = { state with blocks := fresh.blocks } ∧
                ∃ row, fresh.blocks.val = state.blocks.val ++ [row] := by
              unfold FnLift.new_block at added
              simp only [lift, bind_ok] at added
              obtain ⟨blocks, pushed, added⟩ := (bind_eq_ok _ _ _).mp added
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective added)
              exact ⟨rfl, _, BeamcProofs.Ssa.push_ok _ _ _ pushed⟩
            have namedShape := LiftRegisters.value_allocation_shape allocated
            have values := (new_value_id allocated).1
            rw [show fresh.val_types = state.val_types by rw [freshShape]] at values
            unfold FnLift.emit_in at emitted
            simp only [lift, bind_ok] at emitted
            obtain ⟨⟨_, back⟩, opened, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
            obtain ⟨_, _, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
            obtain rfl := Result.ok_injective emitted
            obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ opened
            have typesPrefix : state.val_types.val <+: named.val_types.val := by
              unfold FnLift.new_val at allocated
              obtain ⟨types, pushed, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
              obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
              simp only [lift, bind_ok] at allocated
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective allocated)
              have freshTypes : fresh.val_types = state.val_types := by rw [freshShape]
              rw [← freshTypes]
              exact ⟨_, (BeamcProofs.Ssa.push_ok _ _ _ pushed).symm⟩
            have blocks : named.blocks = fresh.blocks := by rw [namedShape]
            refine ⟨?_, typesPrefix,
              by change named.val_types.val.length ≤ _; omega, fun fits i row found => ?_, ?_, by simp [guardedRow]⟩
            · rw [namedShape, freshShape]
            · obtain ⟨_, atEnd, _, _⟩ := new_block_row added fits
              simp only [alloc.vec.Vec.set_val_eq, BeamcProofs.Ssa.cast_usize, blocks, rows, List.set_set]
              exact earlier_row atEnd found
            · simp [alloc.vec.Vec.set_val_eq, blocks, rows]
    · obtain ⟨⟨made, made'⟩, jump, run⟩ := (bind_eq_ok _ _ _).mp run
      cases made with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok edge =>
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨some, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        obtain rfl := core.result.Result.Ok.inj some
        unfold FnLift.trampoline at jump
        obtain ⟨resolution, _, jump⟩ := (bind_eq_ok _ _ _).mp jump
        cases resolution with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at jump
        | Ok destination =>
          obtain ⟨destination, args⟩ := destination
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at jump
          obtain ⟨⟨t, fresh⟩, added, jump⟩ := (bind_eq_ok _ _ _).mp jump
          simp only [lift, bind_ok] at jump
          obtain ⟨⟨row, put⟩, updated, jump⟩ := (bind_eq_ok _ _ _).mp jump
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective jump)
          obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ updated
          obtain ⟨freshShape, last, rows⟩ : fresh = { state with blocks := fresh.blocks } ∧
              ∃ row, fresh.blocks.val = state.blocks.val ++ [row] := by
            unfold FnLift.new_block at added
            simp only [lift, bind_ok] at added
            obtain ⟨blocks, pushed, added⟩ := (bind_eq_ok _ _ _).mp added
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective added)
            exact ⟨rfl, _, BeamcProofs.Ssa.push_ok _ _ _ pushed⟩
          have values : fresh.val_types = state.val_types := by rw [freshShape]
          refine ⟨by rw [freshShape], by rw [values], by rw [values]; omega, fun fits i row found => ?_, ?_,
            by simp [guardedRow]⟩
          · obtain ⟨_, atEnd, _, _⟩ := new_block_row added fits
            simp only [alloc.vec.Vec.set_val_eq, BeamcProofs.Ssa.cast_usize, rows]
            exact earlier_row atEnd found
          · simp [alloc.vec.Vec.set_val_eq, rows]


/-- An instruction with an exception edge at a placement: compaction remaps only its edge, and the
installed row is fetched at the emission prefix plus the reduction header. -/
theorem fetch_edge_instruction {core : ssa.SsaProgram} {s t : Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {edge : ssa.BlockId} {i : Nat}
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length + i]? =
      some (.Prim dsts op args (some edge))) :
    ∃ installed body, site.row.instrs.val[site.offset + i]? = some (.Prim dsts op args (some installed)) ∧
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args (some installed)) (CoreToFullSsa.programLink core) = some body ∧
      program.fetch { t.point with pc := t.point.pc + i } = some body := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    exact reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
      fun i => (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  obtain ⟨movedWidth, rewritten⟩ := LiftLiteral.edge_remap_rows remapped.2.2.1
  obtain ⟨updated, movedAt, operation⟩ := rewritten _ _ emitted
  obtain ⟨installed, rfl⟩ : ∃ installed, updated = .Prim dsts op args (some installed) := by
    simp only [ssa.verify.set_instr_edge, lift, bind_ok] at operation
    obtain ⟨next, _, finished⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp operation
    exact ⟨next, (Result.ok_injective finished).symm⟩
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions, finalEq] at kept finalWidth
  have position : site.prefixRow.instrs.val.length + i + shift = site.offset + i := by
    rw [site.offsetEq, finalWidth, movedWidth]
    omega
  rw [position] at kept
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  refine ⟨installed, body, kept, translated, ?_⟩
  rw [site.targetPc]
  simpa only [Nat.add_assoc] using fetched


end BeamcProofs.Sim.BeamToSsa.LiftRecv
