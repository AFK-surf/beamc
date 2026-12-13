import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHopF0AtStop
import BeamcProofs.Top.LiftReadPrefix
import BeamcProofs.Top.LiftPrimDispatchSites
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows

/-! Batch-0 lift row L8 `get_map_elements/3` (158) at a frame placement.

The source lowers it to one fallible primitive (`Frontend.lowerStructured` 158:
`.exec .getMapElements (map :: keys) dsts (some fail)`): all keys found, it writes every
destination and advances; otherwise it jumps to the fail label. The lifter
(`lift.rs` `lift_get_map_elements`) reads the map and the keys (a silent operand prefix),
allocates one fresh id per destination, resolves the fail label through a trampoline block, emits
one `Prim { dsts, MapGetElements, map :: keys, fail }` into the active row and only then binds the
destination registers to the fresh ids (`write_element_dsts`, no row). So the target
writes nothing on the fail path, and on the success path the same results in the same order.
The site is `LocalStepSite.fallibleValues` when the lookup succeeds and
`LocalStepSite.fallibleJump` when it fails (one constructor per state, chosen by the actual
outcome). No `F0Only`, no opcode allowlist; the type annotation of a `TypedReg` source is read as
the register and trusted nowhere. -/

set_option maxHeartbeats 800000

namespace BeamcProofs.Top.LiftB0Map

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type}

/-! ### The dispatch -/

/-- **`get_map_elements` (158), the dispatch.** `lift_instr` hands the operands to
`lift_map_or_record`, which runs `lift_get_map_elements`; nothing is skipped. -/
theorem get_map_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 158#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧
      FnLift.lift_get_map_elements state input (alloc.vec.Vec.deref ins.args) index = ok (.Ok (), after) := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have dispatched : FnLift.lift_instr state input index block = (do
      let (r, next) ← FnLift.lift_map_or_record state input (alloc.vec.Vec.deref ins.args) 158#u16 index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame beamc_core.CompileError) residual
        ok (err, next)) := by
    rw [FnLift.lift_instr, indexed, bind_ok, opcode]
    rfl
  rw [dispatched] at run
  obtain ⟨⟨status, next⟩, mor, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok value =>
    cases value
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨skipEq, rfl⟩ := run
    refine ⟨skipEq.symm, ?_⟩
    have chosen : FnLift.lift_map_or_record state input (alloc.vec.Vec.deref ins.args) 158#u16 index = (do
        let (r, self1) ← FnLift.lift_get_map_elements state input (alloc.vec.Vec.deref ins.args) index
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => ok (core.result.Result.Ok (), self1)
        | .Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame beamc_core.CompileError) residual
          ok (r1, self1)) := by
      unfold FnLift.lift_map_or_record
      rfl
    rw [chosen] at mor
    obtain ⟨⟨status', next'⟩, got, mor⟩ := (bind_eq_ok _ _ _).mp mor
    cases status' with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at mor
    | Ok u =>
      cases u
      simp [core.result.Result.Insts.CoreOpsTry.branch] at mor
      subst mor
      exact got

/-! ### The emission of `lift_get_map_elements` -/

/-- **The stages of `lift_get_map_elements`.** It reads the map (operand 1), reads the keys and
allocates the destinations (`read_map_keys`, starting from `[map]` and no destinations),
resolves the fail label (operand 0) through a trampoline, appends one `Prim` with the cloned
destination list and the fail block, and binds the destinations (`write_element_dsts`). -/
theorem get_map_stages {state after : FnLift} {input : LiftInput} {args : Slice beam.BeamArg}
    {index : Usize}
    (run : FnLift.lift_get_map_elements state input args index = ok (.Ok (), after)) :
    ∃ (fieldsArg mapArg failArg : beam.BeamArg) (fields : Slice beam.BeamArg) (mapId : ssa.ValId)
      (mapState keysState trampState emitted : FnLift) (operands dsts : alloc.vec.Vec ssa.ValId)
      (label : U32) (failBlock : ssa.BlockId),
      Slice.index_usize args 2#usize = ok fieldsArg ∧
      BeamcCore.Lift.ssa.lift.list_of fieldsArg = ok fields ∧
      Slice.index_usize args 1#usize = ok mapArg ∧
      FnLift.read state input mapArg index = ok (.Ok mapId, mapState) ∧
      FnLift.read_map_keys mapState input fields
        (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [mapId])))
        (alloc.vec.Vec.new ssa.ValId) index = ok (.Ok (), keysState, operands, dsts) ∧
      Slice.index_usize args 0#usize = ok failArg ∧
      BeamcCore.Lift.ssa.lift.label_of failArg = ok label ∧
      FnLift.trampoline keysState input label index = ok (.Ok failBlock, trampState) ∧
      FnLift.emit trampState (.Prim dsts .MapGetElements operands (some failBlock)) = ok emitted ∧
      FnLift.write_element_dsts emitted input fields (alloc.vec.Vec.deref dsts) index = ok (.Ok (), after) := by
  unfold FnLift.lift_get_map_elements at run
  obtain ⟨fieldsArg, fieldsAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fields, listed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mu, muRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mapArg, mapAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, mapState⟩, mapRead, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  | Ok mapId =>
    obtain ⟨cf, branched, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at branched
    obtain rfl := Result.ok_injective branched.symm
    simp only [alloc.boxed.BoxMaybeUninit.write, lift, bind_ok] at run
    obtain ⟨⟨r1, keysState, operands, dsts⟩, keysRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok u =>
      cases u
      obtain ⟨cf1, branched1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective branched1.symm
      simp only at run
      obtain ⟨failArg, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨label, labelled, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨r2, trampState⟩, tramp, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r2 with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
      | Ok failBlock =>
        obtain ⟨cf2, branched2, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain rfl := Result.ok_injective branched2.symm
        simp only at run
        obtain ⟨cloned, cloneRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have clonedEq : cloned = dsts := by
          obtain ⟨slice, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
            (Slice.clone_spec (s := dsts.slice) (clone := ssa.ValId.Insts.CoreCloneClone.clone)
              (fun _ _ => rfl))
          unfold alloc.vec.CloneVec.clone at cloneRun
          change Std.bind (Slice.clone ssa.ValId.Insts.CoreCloneClone.clone dsts.slice) _ = _ at cloneRun
          rw [copied, bind_ok] at cloneRun
          rw [← Result.ok_injective cloneRun, ← same]
        subst clonedEq
        obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
        exact ⟨fieldsArg, mapArg, failArg, fields, mapId, mapState, keysState, trampState, emitted,
          operands, cloned, label, failBlock, fieldsAt, listed, mapAt, mapRead, keysRun, failAt,
          labelled, tramp, emitRun, run⟩

end BeamcProofs.Top.LiftB0Map
