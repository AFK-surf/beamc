import BeamcProofs.Top.LiftPrimDispatchSites

/-! Narrow first closure (F0 opcode allowlist), C3's sites: `move` (64), `return` (19) and
`call_ext_only` (78) at a frame placement, as `LiftMixed.LocalStepSite`s built from the production
dispatch. -/

set_option maxHeartbeats 800000

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (RegistersAgree RegistersSized Register)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

variable {World : Type}

/-- A successful `move` (64) dispatch: read the source operand, write its id to the destination,
no bytecode skipped. -/
theorem move_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 64#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ src dst value readState,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 0#usize = ok src ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 1#usize = ok dst ∧
      FnLift.read state input src index = ok (.Ok value, readState) ∧
      FnLift.write readState input dst value index = ok (.Ok (), after) := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rw [FnLift.lift_instr, indexed, bind_ok, opcode] at run
  change (do
    let source ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg)
      ins.args 0#usize
    let (readResult, readState) ← FnLift.read state input source index
    let readFlow ← core.result.Result.Insts.CoreOpsTry.branch readResult
    match readFlow with
    | .Continue value =>
      let destination ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg)
        ins.args 1#usize
      let (writeResult, writeState) ← FnLift.write readState input destination value index
      let writeFlow ← core.result.Result.Insts.CoreOpsTry.branch writeResult
      match writeFlow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, writeState)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, writeState)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame CompileError) residual
      ok (err, readState)) = _ at run
  obtain ⟨src, srcAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨readResult, readState⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases readResult with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (E := CompileError) value)) _ = _ at run
    rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨dst, dstAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨writeResult, written⟩, write, run⟩ := (bind_eq_ok _ _ _).mp run
    cases writeResult with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok unit =>
      cases unit
      simp [core.result.Result.Insts.CoreOpsTry.branch] at run
      obtain ⟨skipEq, rfl⟩ := run
      exact ⟨skipEq.symm, src, dst, value, readState, srcAt, dstAt, read, write⟩

/-- Reading an X register succeeds only on a bound register and emits nothing. -/
theorem read_x {state readState : FnLift} {input : LiftInput} {index : Usize} {r : U32}
    {value : ssa.ValId}
    (run : FnLift.read state input (.XReg r) index = ok (.Ok value, readState)) :
    readState = state ∧ state.regs.val[r.val]? = some (some value) := by
  unfold FnLift.read at run
  simp only [FnLift.rid, bind_ok] at run
  obtain ⟨result, valued, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨rfl, LiftReadPrefix.reg_val_binding valued⟩

/-- **`move` from an X register (narrow site).** The production dispatch binds `dst` to the
source register's id, and the source copies the register: a register-only step
(`RegisterStepSite.move`). -/
theorem move_register_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} {r : U32} {dst : Register} {value : FullVal} {skip stop : Usize}
    {after : FnLift}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 64#u16)
    (operands : ins.args.val = [.XReg r, dst.operand])
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec .move [.reg r.val] [dst.beamSlot])))
    (sourceRead : s.frame.regs r.val = some value)
    (srcRange : r.val < site.state.lay.nx.val) (dstRange : dst.inRange site.state)
    (aliasFree : dst.unaliased site.state)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    LocalStepSite runtime source program s t site (some 0) := by
  obtain ⟨_, src, _, id, readState, srcAt, _, read, _⟩ := move_parts found opcode dispatch
  have srcEq : src = .XReg r := by
    have := LiftRegisters.indexed_of_getElem? ins.args 0#usize (.XReg r) (by simp [operands])
    exact (Result.ok_injective (srcAt.symm.trans this))
  subst srcEq
  obtain ⟨_, binding⟩ := read_x read
  exact .registers (.move (src := .x r) found opcode operands sourceAt sourceRead srcRange dstRange aliasFree
    binding stopAt within offset)

end BeamcProofs.Top.LiftF0Sites
