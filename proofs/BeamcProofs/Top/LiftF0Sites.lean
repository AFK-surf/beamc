import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftPrimDispatchSites
import BeamcProofs.Top.LiftHopF0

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
          Usize (core.convert.FromSame beamc_core.CompileError) residual
        ok (err, writeState)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame beamc_core.CompileError) residual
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

/-- Writing a BEAM register in range binds its compiler slot and changes nothing else. -/
theorem write_register {state after : FnLift} {input : LiftInput} {index : Usize} {dst : Register}
    {id : ssa.ValId} (dstRange : dst.inRange state) (sized : RegistersSized state)
    (run : FnLift.write state input dst.operand id index = ok (.Ok (), after)) :
    after = { state with regs := after.regs } ∧
      after.regs.val = state.regs.val.set (dst.liftSlot state) (some id) := by
  have inside := sized.slot_inside dstRange
  cases dst with
  | x r =>
    obtain ⟨regs, write, shape⟩ := LiftRegisters.write_x_register state input index r id inside
    rw [show Register.operand (.x r) = .XReg r from rfl, write] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, shape⟩
  | y r =>
    have fits : state.lay.nx.val + r.val ≤ U32.max := by
      have := sized.2
      simp only [Register.liftSlot] at inside
      scalar_tac
    obtain ⟨slot, added, address⟩ := BeamcProofs.uadd_ok state.lay.nx r
      (by simpa only [UScalar.max_UScalarTy_U32_eq] using fits)
    obtain ⟨regs, write, shape⟩ := LiftFrame.write_y_register state input index id added
      (by simp only [Register.liftSlot] at inside; omega)
    rw [show Register.operand (.y r) = .YReg r from rfl, write] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨rfl, ?_⟩
    rw [shape, address]
    rfl

/-- A constant move at a live placement: the dispatch appended one constant row whose linked form
is `move [constant value]` into the fresh id's slot. Generalizes `small_literal_step` to any
constant row. -/
theorem constant_move_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop next : Usize} {after : FnLift} {nextRow : ssa.SsaBlock} {dst : ssa.ValId}
    {instruction : ssa.SsaInstr} {value : FullVal}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (step : next.val = site.bytecode.val + 1 + skip.val) (active : after.cur = some site.current)
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (appended : nextRow.instrs.val = site.prefixRow.instrs.val ++ [instruction])
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    (lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink core) =
        some (.prim ⟨.move, [.constant value], [CoreToFullSsa.slot site.entry.params.val dst], none⟩))
    {sourceDst : Nat}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .move [.lit value] [sourceDst])))
    (sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1))
    (registers : RegistersAgree after site.entry.params.val (s.frame.regs.write sourceDst value)
      (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) value))
    (registerWidth : RegistersSized after)
    (handlers : FrameHandlersAgree site.context after (s.advance.withRegs (s.frame.regs.write sourceDst value)).frame
      (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) value)).frame) :
    LocalStepSite runtime source program s t site (some 1) :=
  .literalMove sourceAt
    (site.appended_fetch projected unique fits stopAt within dispatch nextAt appended noEdge lowered)
    ⟨site.advance stopAt within dispatch step active nextAt sourcePc rfl
      (by simp [State.advance, State.atPc, State.withRegs, appended]) registers registerWidth handlers⟩

/-- **Named input (Front C, `LiftHopF0.f0_lowered`, with `f0_projects_reference`):** what the
reference front end lowers each F0 opcode to. Replaced by Front C's lemma when it lands. -/
def F0Lowered : Prop :=
  ∀ (ctx : Frontend.Context) (pc : Nat) (ins : beam.BeamInstr) (l : List LiftGuard.SourceInstruction),
    LiftF0Rows.F0Instr ins → LiftGuard.lowerSource ctx pc ins = some l →
    (ins.opcode.val ∈ [1, 3, 153] ∧ l = [.reference (.jump (pc + 1))]) ∨
    (ins.opcode.val = 2 ∧ l = [.reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil))]) ∨
    (ins.opcode.val = 19 ∧ ins.args.val = [] ∧ l = [.reference (.ret (.reg 0))]) ∨
    (ins.opcode.val = 64 ∧ ∃ a b src dst, ins.args.val = [a, b] ∧ ctx.src a = some src ∧
      Frontend.register b = some dst ∧ l = [.reference (.exec .move [src] [dst])]) ∨
    (ins.opcode.val = 78 ∧ ∃ (n i : U64) (m f : Nat), ins.args.val = [.Unsigned n, .Unsigned i] ∧
      ctx.import i.val = some (m, f, n.val) ∧
      l = [.reference (.callExt m f ((List.range n.val).map FullBeam.Src.reg) .tail)])

/-- **An F0 instruction in the `arith` family is a `move`.** -/
theorem f0_arith_lowered (lowering : F0Lowered) {ctx : Frontend.Context} {pc : Nat}
    {ins : beam.BeamInstr} {first : LiftGuard.SourceInstruction} {rest : List LiftGuard.SourceInstruction}
    (f0 : LiftF0Rows.F0Instr ins) (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest))
    (family : LiftHopGeneric.instrFamily first = .arith) :
    ins.opcode.val = 64 ∧ rest = [] ∧ ∃ a b src dst, ins.args.val = [a, b] ∧ ctx.src a = some src ∧
      Frontend.register b = some dst ∧ first = .reference (.exec .move [src] [dst]) := by
  rcases lowering ctx pc ins _ f0 lowered with ⟨_, shape⟩ | ⟨_, shape⟩ | ⟨_, _, shape⟩ | ⟨op, a, b, src, dst, args, srcOk, dstOk, shape⟩ |
      ⟨_, n, i, m, f, _, _, shape⟩ <;>
    obtain ⟨rfl, rfl⟩ := List.cons.inj shape <;>
    simp [LiftHopGeneric.instrFamily, LiftHopGeneric.primFamily] at family
  exact ⟨op, rfl, a, b, src, dst, args, srcOk, dstOk, rfl⟩

end BeamcProofs.Top.LiftF0Sites
