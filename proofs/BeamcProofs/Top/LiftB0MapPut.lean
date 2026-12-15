import BeamcProofs.Top.LiftB0Map

/-! The `put_map_assoc` (154) / `put_map_exact` (155) lift row (Front C, maps put): the dispatch and
the stages of `lift_map_or_record`'s put branch. -/

namespace BeamcProofs.Top.LiftB0MapPut

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

theorem extend_valId_val {v xs out : alloc.vec.Vec ssa.ValId}
    (h : alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone v xs.deref = ok out) :
    out.val = v.val ++ xs.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · simp only [bind_tc_eq] at h
    have hcl : List.clone ssa.ValId.Insts.CoreCloneClone.clone xs.deref.val = ok ⟨xs.deref.val, rfl⟩ := by
      have hgo : ∀ (l : List ssa.ValId),
          List.clone ssa.ValId.Insts.CoreCloneClone.clone l = ok ⟨l, rfl⟩ := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih =>
          unfold List.clone at ih ⊢
          simp only [List.mapM_with_length, bind_tc_eq]
          have ha : ssa.ValId.Insts.CoreCloneClone.clone a = ok a := rfl
          rw [ih, bind_ok, ha, bind_ok]; rfl
      exact hgo _
    rw [hcl, bind_ok] at h
    have houtEq := Result.ok_injective h
    rw [← houtEq]
    simp [alloc.vec.Vec.from, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  · simp at h

/-- **`put_map_assoc` / `put_map_exact`, the dispatch.** `lift_instr` hands the operands to
`lift_map_or_record` with the opcode; nothing is skipped. -/
theorem put_map_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {op : U16}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = op)
    (isPut : op = 154#u16 ∨ op = 155#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧
      FnLift.lift_map_or_record state input (alloc.vec.Vec.deref ins.args) op index = ok (.Ok (), after) := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have dispatched : FnLift.lift_instr state input index block = (do
      let (r, next) ← FnLift.lift_map_or_record state input (alloc.vec.Vec.deref ins.args) op index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame beamc_core.CompileError) residual
        ok (err, next)) := by
    rw [FnLift.lift_instr, indexed, bind_ok, opcode]
    rcases isPut with rfl | rfl <;> rfl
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
    exact ⟨skipEq.symm, mor⟩

/-- **The stages of the put branch.** It reads the map (operand 1) and the change list
(operand 4, keys and values interleaved), resolves the fail operand (operand 0) with `fail_edge`
(an exception edge for label 0, else a trampoline), allocates the result, appends the
`map_put_instr` row and binds the destination (operand 2). -/
theorem put_map_stages {state after : FnLift} {input : LiftInput} {args : Slice beam.BeamArg}
    {op : U16} {index : Usize} (isPut : op = 154#u16 ∨ op = 155#u16)
    (run : FnLift.lift_map_or_record state input args op index = ok (.Ok (), after)) :
    ∃ (mapArg changesArg failArg dstArg : beam.BeamArg) (changes : Slice beam.BeamArg) (mapId d : ssa.ValId)
      (mapState listState failState allocated emitted : FnLift) (values operands : alloc.vec.Vec ssa.ValId)
      (fail : Option ssa.BlockId) (instr : ssa.SsaInstr),
      Slice.index_usize args 1#usize = ok mapArg ∧
      FnLift.read state input mapArg index = ok (.Ok mapId, mapState) ∧
      Slice.index_usize args 4#usize = ok changesArg ∧
      BeamcCore.Lift.ssa.lift.list_of changesArg = ok changes ∧
      FnLift.read_list mapState input changes index = ok (.Ok values, listState) ∧
      operands.val = mapId :: values.val ∧
      Slice.index_usize args 0#usize = ok failArg ∧
      FnLift.fail_edge listState input failArg index = ok (.Ok fail, failState) ∧
      FnLift.new_val failState .Term = ok (d, allocated) ∧
      ssa.lift.map_put_instr d operands fail (op = beam.opcodes.OP_PUT_MAP_EXACT) = ok instr ∧
      FnLift.emit allocated instr = ok emitted ∧
      Slice.index_usize args 2#usize = ok dstArg ∧
      FnLift.write emitted input dstArg d index = ok (.Ok (), after) := by
  rcases isPut with rfl | rfl <;>
  · unfold FnLift.lift_map_or_record at run
    simp only at run
    obtain ⟨mu, _, run⟩ := (bind_eq_ok _ _ _).mp run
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
      obtain ⟨changesArg, changesAt, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨changes, listed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨r1, listState⟩, listRead, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r1 with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
      | Ok values =>
        obtain ⟨cf1, branched1, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain rfl := Result.ok_injective branched1.symm
        simp only at run
        obtain ⟨operands, extended, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨failArg, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨r2, failState⟩, failRun, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r2 with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
        | Ok fail =>
          obtain ⟨cf2, branched2, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain rfl := Result.ok_injective branched2.symm
          simp only at run
          obtain ⟨⟨d, allocated⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨instr, made, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨dstArg, dstAt, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨r3, written⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
          cases r3 with
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
          | Ok u =>
            cases u
            obtain ⟨cf3, branched3, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain rfl := Result.ok_injective branched3.symm
            simp only at run
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            have operandsVal : operands.val = mapId :: values.val := by
              rw [extend_valId_val extended]
              rfl
            exact ⟨mapArg, changesArg, failArg, dstArg, changes, mapId, d, mapState, listState, failState,
              allocated, emitted, values, operands, fail, instr, mapAt, mapRead, changesAt, listed, listRead,
              operandsVal, failAt, failRun, fresh, made, emitRun, dstAt, writeRun⟩

end BeamcProofs.Top.LiftB0MapPut
