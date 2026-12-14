import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftPrimDispatchSites
import BeamcProofs.Top.LiftHopF0Lowered
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows
import BeamcProofs.Sim.BeamToSsa.LiftLinkedSites
import BeamcProofs.Sim.BeamToSsa.LiftCall
import BeamcProofs.Top.LiftHopF0Fetch
import BeamcProofs.Top.ImportResolvesExportTerm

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

open private return_lift_parts from BeamcProofs.Sim.BeamToSsa.LiftLiteral
open private tailTerm from BeamcProofs.Sim.BeamToSsa.LiftCall
open private directCall from BeamcProofs.Opt.Extracted.CoreToFullSsa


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
          Usize (core.convert.FromSame _) residual
        ok (err, writeState)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame _) residual
      ok (err, readState)) = _ at run
  obtain ⟨src, srcAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨readResult, readState⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases readResult with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (E := beamc_core.CompileError) value)) _ = _ at run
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
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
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
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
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

/-- **An F0 instruction in the `arith` family is a `move`.** -/
theorem f0_arith_lowered {ctx : Frontend.Context} {pc : Nat}
    {ins : beam.BeamInstr} {first : LiftGuard.SourceInstruction} {rest : List LiftGuard.SourceInstruction}
    (f0 : LiftF0Rows.F0Instr ins) (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest))
    (family : LiftHopGeneric.instrFamily first = .arith) :
    ins.opcode.val = 64 ∧ rest = [] ∧ ∃ a b src dst, ins.args.val = [a, b] ∧ ctx.src a = some src ∧
      Frontend.register b = some dst ∧ first = .reference (.exec .move [src] [dst]) := by
  rcases LiftHopGeneric.f0_lowered f0 lowered with ⟨_, shape⟩ | ⟨_, shape⟩ | ⟨_, _, shape⟩ | ⟨op, a, b, src, dst, args, srcOk, dstOk, shape⟩ |
      ⟨_, n, i, m, f, _, _, _, shape⟩ | ⟨_, n, lab, spc, _, _, _, shape⟩ | ⟨_, n, lab, spc, _, _, _, shape⟩ |
      ⟨_, _, _, _, _, _, shape⟩ <;>
    obtain ⟨rfl, rfl⟩ := List.cons.inj shape <;>
    simp [LiftHopGeneric.instrFamily, LiftHopGeneric.primFamily] at family
  exact ⟨op, rfl, a, b, src, dst, args, srcOk, dstOk, rfl⟩

open BeamcProofs.Top.LiftHopGeneric in
/-- The source image of a `move` is the `move` itself: record resolution, closure-name
canonicalization and the closure tail fold leave it unchanged. -/
theorem image_move {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core} {point : Point}
    {src : FullBeam.Src} {dst : Nat} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.exec .move [src] [dst])) instruction) :
    instruction = .reference (.exec .move [src] [dst]) := by
  rw [image]
  simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
    LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords]

/-- A source `move` that takes a continuing step read its source operand. -/
theorem move_read {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s s' : State World}
    {events : Trace} {src : FullBeam.Src} {dst : Nat}
    (fetched : source.fetch s.frame.point = some (.reference (.exec .move [src] [dst])))
    (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ value, src.read s.frame.regs = some value := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at moves
  cases read : src.read s.frame.regs with
  | none => simp [FullBeam.exec, read] at moves
  | some value => exact ⟨value, rfl⟩

/-- The decoded destination register of an F0 `move`. -/
theorem register_dst {b : beam.BeamArg} {slot : Nat} (decoded : Frontend.register b = some slot) :
    (∃ r : U32, b = .XReg r ∧ r.val < 1024 ∧ slot = r.val) ∨
    (∃ r : U32, b = .YReg r ∧ r.val < 1024 ∧ slot = 1024 + r.val) ∨
    (∃ r : U32, ∃ isY ty, b = .TypedReg r isY ty) := by
  cases b with
  | XReg r =>
    simp only [Frontend.register] at decoded
    split at decoded
    · exact .inl ⟨r, rfl, by assumption, (Option.some.inj decoded).symm⟩
    · cases decoded
  | YReg r =>
    simp only [Frontend.register] at decoded
    split at decoded
    · exact .inr (.inl ⟨r, rfl, by assumption, (Option.some.inj decoded).symm⟩)
    · cases decoded
  | TypedReg r isY ty => exact .inr (.inr ⟨r, isY, ty, rfl⟩)
  | _ => simp [Frontend.register] at decoded

open BeamcProofs.Top.LiftHopGeneric

/-- **Named input (Front C, F0 facts):** F0 functions keep no Y frame. F0 has no `allocate*`, so
`compute_layout` gives `ny = 0`. -/
def F0NoY : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded → F0Only real →
    (site : FramePlacement core s t) → site.state.lay.ny.val = 0

/-- **Named input (E1, narrow switch):** on an F0 program a `move` destination is a plain X or Y
register, never a typed register (the `F0Instr` move clause, `LiftF0Rows.F0Instr.moveDst`, with
`F0Placed`). -/
def MoveDstPlain : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame)
    (ins : beam.BeamInstr) (a b : beam.BeamArg),
    Setting runtime core real lifted folded → F0Only real →
    (site : FramePlacement core s t) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode.val = 64 →
    ins.args.val = [a, b] → ∀ r isY ty, b ≠ .TypedReg r isY ty

/-- **Named input (Front C, G3b layout, `CALL-ARITY-BELOW`):** a `call_ext_only` arity is inside
the X bank (`compute_layout` raises `mx` to `implicit_x`, the arity for the call family). -/
def CallArityBelow : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame)
    (ins : beam.BeamInstr) (n i : U64) (stop : Usize),
    Setting runtime core real lifted folded → F0Only real →
    (site : FramePlacement core s t) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode.val = 78 →
    ins.args.val = [.Unsigned n, .Unsigned i] → n.val ≤ 255 →
    site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
    n.val ≤ site.state.lay.nx.val

/-- **Named input (`IMPORT-RESOLVES-F0`, G4-try / L1; proved by `LiftF0Import.importResolvesF0`):**
the import a placed `call_ext_only` names resolves alike in the lifter, the source exports and the
target exports. In the narrow build (`F0TailBif`: `noApplyBif`, `OtpBifTable`,
`DirectImportsExported`, exports are no builtins) it is `Callee::Bif`, the name not
`erlang:apply/2,3` and a builtin of the runtime (both export tables check `link.builtin` first,
#1352), `Callee::Direct callee`, the program's export of that name (`ImportResolvesExport`), or
`Callee::Apply` of the entry's own linked names (a name outside the program, an override or a
deferred module; where that call goes is `APPLY-CALLEE-AGREE`). -/
def ImportResolvesF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame)
    (site : FramePlacement core s t) (ins : beam.BeamInstr) (n i : U64) (m f : Nat) (stop : Usize),
    Setting runtime core real lifted folded → F0Only real → F0TailBif real →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode.val = 78 →
    ins.args.val = [.Unsigned n, .Unsigned i] →
    site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
    site.context.import i.val = some (m, f, n.val) → n.val ≤ 255 →
    (∃ ma fa : U32, FnLift.import site.state site.lifted.input (.Unsigned i) = ok (.Bif ma fa) ∧
      ma.val = m ∧ fa.val = f ∧
      folded.tables.exports m f n.val = .builtin ∧ lifted.tables.exports m f n.val = .builtin) ∨
    (∃ (callee : ssa.FuncId) (sourcePc targetPc : Nat),
      FnLift.import site.state site.lifted.input (.Unsigned i) = ok (.Direct callee) ∧
      ImportResolvesExport core folded lifted m f n.val callee sourcePc targetPc) ∨
    (∃ ma fa : U32, FnLift.import site.state site.lifted.input (.Unsigned i) = ok (.Apply ma fa) ∧
      ma.val = m ∧ fa.val = f)

/-- **`APPLY-CALLEE-AGREE` at the agreeing pairs of one program** (`LiftMixed.ApplyCalleeAgree`, V5's
link contract): on a reachable agreeing pair whose source is at an external call `callExt m f args`
reading `values` and whose target, after a silent prefix, fetches `callApply` of the atoms `m`, `f`
and the same values, the two calls step to agreeing states with the same events beyond the
target's `evApply`. The narrow build gives it vacuously (`applyCallees_of_noApply`: no `callApply`
row); the switch that admits `apply` gives it from `LiftApplyF0.ApplyCalleeF0` (owner V5). -/
def ApplyCallees {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram)
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (lifted : LiftSsaExt.Program)
    (folded : LiftGuard.SourceProgram) (entry : State World) : Prop :=
  ∀ (s t ready : State World) (m f : Nat) (args : List FullBeam.Src) (mode : CallMode) (values : List FullVal)
    (modOp funOp : FullSsa.Operand) (operands : List FullSsa.Operand) (targetMode : CallMode),
    BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s →
    StatesAgree core lifted s t → LiftBranchTrace.Prefix runtime lifted t ready [] →
    folded.fetch s.frame.point = some (.reference (.callExt m f args mode)) →
    args.mapM (FullBeam.Src.read s.frame.regs) = some values →
    lifted.fetch ready.frame.point = some (.reference (.control (.callApply modOp funOp operands targetMode))) →
    operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values →
    modOp.read ready.frame.regs = some (.atom m) → funOp.read ready.frame.regs = some (.atom f) →
    ApplyCalleeAgree core runtime folded lifted s ready m f values

/-- The narrow build has no `callApply` row (`F0NoApply`), so `ApplyCallees` holds vacuously. -/
theorem applyCallees_of_noApply {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} (setting : Setting runtime core real lifted folded)
    (noApply : F0NoApply real) (entry : State World) : ApplyCallees runtime core lifted folded entry := by
  intro _ _ ready _ _ _ _ _ modOp funOp operands targetMode _ _ _ _ _ targetAt
  exact (noApply lifted setting.links ready.frame.point modOp funOp operands targetMode (.inl targetAt)).elim

/-- **Named input (proved by `LiftApplyF0.applyTailF0`):** a placed
external tail call (`call_ext_last` 8 / `call_ext_only` 78) whose import the lifter lowers to
`apply` is a continuing site, on a reachable agreeing pair. Stated here, proved over
`Top/LiftB0Apply` (which imports this file). -/
def ApplyTailSiteF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry s t s' : State World) (events : Trace) (site : FramePlacement core s.frame t.frame)
    (ins : beam.BeamInstr) (n i : U64) (ma fa : U32) (stop : Usize),
    Setting runtime core real lifted folded → F0Only real → ApplyCallees runtime core lifted folded entry →
    BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s → StatesAgree core lifted s t →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → (ins.opcode = 8#u16 ∨ ins.opcode = 78#u16) →
    ins.args.val[0]? = some (.Unsigned n) → ins.args.val[1]? = some (.Unsigned i) → n.val ≤ 255 →
    n.val ≤ site.state.lay.nx.val → site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
    FnLift.import site.state site.lifted.input (.Unsigned i) = ok (.Apply ma fa) →
    folded.fetch s.frame.point =
      some (.reference (.callExt ma.val fa.val ((List.range n.val).map FullBeam.Src.reg) .tail)) →
    LiftGuard.sourceStep runtime folded s = .next events s' →
    ∃ width, ContinuingSite runtime folded lifted core s t width

/-- **Named input (`CALLEE-ENTRY-F0`, L1; proved by `calleeEntry_f0`):** a call that enters an
export of the program both tables resolve alike (`ImportResolvesExport`) enters a callee entry:
the target's synthetic entry row lands on the pending label of the source's entry. -/
def CalleeEntryF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram),
    Setting runtime core real lifted folded → F0Only real → F0TailBif real →
    ∀ (m f a : Nat) (callee : ssa.FuncId) (sourcePc targetPc : Nat),
      ImportResolvesExport core folded lifted m f a callee sourcePc targetPc →
      ∀ values : List FullVal, values.length = a →
        CalleeEntry core lifted ⟨⟨m, sourcePc⟩, fun i => values[i]?, [], none⟩
          ⟨⟨m, targetPc⟩, fun i => values[i]?, [], none⟩

/-- **Named input (`X-ARGS-BELOW`, C2; proved by `LiftHopF0Layout.xArgsBelow_of`):** the X registers a
placement's dispatch collects (`x_args`, at most 255) lie inside the X bank. -/
def XArgsBelow : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame)
    (site : FramePlacement core s t) (n : U64) (ids : alloc.vec.Vec ssa.ValId),
    Setting runtime core real lifted folded → F0Only real →
    FnLift.x_args site.state site.lifted.input (UScalar.cast .U32 n) site.bytecode = ok (.Ok ids) →
    n.val ≤ 255 → n.val ≤ site.state.lay.nx.val

/-- **Named input (`LOCAL-ENTRY-F0`, C2; proved by `LiftCalleeEntry.localCalleeEntryF0`):** the
function a placed local call's label enters (`local_callee`) is linked as a boxed function of the
caller's module, and entering the source's decoded entry PC with as many values as the call's arity
is a callee entry of its linked entry. -/
def LocalCalleeEntryF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame)
    (site : FramePlacement core s t) (lab : U32) (callee : ssa.FuncId) (n : U64) (spc : Nat),
    Setting runtime core real lifted folded → F0Only real → F0CodeFits real →
    FnLift.local_callee site.state site.lifted.input lab site.bytecode = ok (.Ok callee) →
    LiftHopGeneric.LocalCallDecoded site.context n lab spc → n.val ≤ 255 →
    ∃ (g : ssa.SsaFunction) (tpc : Nat),
      (CoreToFullSsa.programLink core).callee callee = some (g, tpc) ∧ g.mod_atom.val = site.fn.mod_atom.val ∧
      g.conv = .Boxed ∧ g.param_types.val.length = n.val ∧
      ∀ values : List FullVal, values.length = n.val →
        CalleeEntry core lifted ⟨⟨site.fn.mod_atom.val, spc⟩, fun i => values[i]?, [], none⟩
          ⟨⟨site.fn.mod_atom.val, tpc⟩, fun i => values[i]?, [], none⟩

/-- **Named input (`LOCAL-CALL-F0`, C2; proved by `LiftLocalCallSite.localCallSiteF0_of`):** at a
placement of a reachable F0 state whose bytecode is a local non-tail `call` (4), lowered to
`callLocal … (.keep 0)`, a continuing source step is a continuing site: the linked row's
`CallDirect` against the source call, the callee entries paired, the callers saved alike. -/
def LocalCallSiteF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry s t s' : State World) (events : Trace) (site : FramePlacement core s.frame t.frame)
    (ins : beam.BeamInstr) (n : U64) (lab : U32) (spc : Nat),
    Setting runtime core real lifted folded → F0Only real → F0CodeFits real →
    entry.frame.handlers = [] → entry.frame.caught = none → entry.stack = [] →
    BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode.val = 4 →
    ins.args.val = [.Unsigned n, .Label lab] → LiftHopGeneric.LocalCallDecoded site.context n lab spc →
    n.val ≤ 255 →
    LiftGuard.lowerSource site.context s.frame.point.pc ins =
      some [.reference (.callLocal spc ((List.range n.val).map FullBeam.Src.reg) (.keep 0))] →
    folded.fetch s.frame.point = some (.reference (.callLocal spc ((List.range n.val).map FullBeam.Src.reg) (.keep 0))) →
    LiftGuard.sourceStep runtime folded s = .next events s' →
    ∃ width, ContinuingSite runtime folded lifted core s t width

/-- **`placement_inside` on F0 (Front C, G3b; P2 without `F0NoFallthrough`).** A placement on an
instruction other than `label` stands strictly inside its block (proved by `placementInsideF0`
from `FramePlacement.before_stop_of_not_label`, whatever falls into the next label). -/
def PlacementInsideF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World),
    Setting runtime core real lifted folded →
    (site : FramePlacement core s.frame t.frame) → ∀ ins : beam.BeamInstr,
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode ≠ beam.opcodes.OP_LABEL →
    ∃ stop, site.state.bend.val[site.block.val]? = some stop ∧ site.bytecode < stop

/-- **`FramePlacement.inBlock` on F0 (Front C, G3b).** `InBlock` for an F0 program: an
instruction that lowers to one piece advances the source PC by one. -/
def InBlockF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (ins : beam.BeamInstr) (first : LiftGuard.SourceInstruction),
    Setting runtime core real lifted folded → F0Only real →
    (site : FramePlacement core s.frame t.frame) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    LiftGuard.lowerSource site.context s.frame.point.pc ins = some [first] →
    site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)

/-- The named inputs of the narrow `arith` / `call` sites. -/
structure F0Inputs : Prop where
  placed : F0Placed
  inside : PlacementInsideF0
  inBlock : InBlockF0
  below : RegistersBelow
  noY : F0NoY
  dstPlain : MoveDstPlain
  uniqueIds : UniqueIds
  fits : PlacementFits
  wide : LayoutWide
  arity : CallArityBelow
  importResolves : ImportResolvesF0
  calleeEntry : CalleeEntryF0
  localEntry : LocalCalleeEntryF0
  xArgs : XArgsBelow
  localCall : LocalCallSiteF0
  applyTail : ApplyTailSiteF0

/-- **The narrow `move` site from an X register.** At a placement whose source instruction is an
`arith`-family instruction of an F0 program, when the `move` reads an X register. -/
theorem move_register_f0 (inputs : F0Inputs) (bridge : PlacementDecodesF0)
    {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t s' : State World}
    {events : Trace} {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (site : FramePlacement core s.frame t.frame)
    (fetched : folded.fetch s.frame.point = some instruction)
    (family : instrFamily instruction = .arith)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s')
    {ins : beam.BeamInstr} {r : U32} {b : beam.BeamArg} {src : FullBeam.Src} {dst : Nat}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 64)
    (args : ins.args.val = [.XReg r, b]) (srcOk : site.context.src (.XReg r) = some src)
    (dstOk : Frontend.register b = some dst)
    (lowered : LiftGuard.lowerSource site.context s.frame.point.pc ins =
      some [.reference (.exec .move [src] [dst])])
    (isMove : instruction = .reference (.exec .move [src] [dst])) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have opcode16 : ins.opcode = 64#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  have srcEq : src = .reg r.val := by
    simp only [Frontend.Context.src, Frontend.source, Frontend.register] at srcOk
    split at srcOk <;> simp_all [Frontend.immediate]
  subst srcEq
  obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t setting site ins found (by rw [opcode16]; with_unfolding_all decide)
  have regs := inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
  have srcRange : r.val < site.state.lay.nx.val := regs (.XReg r) (by simp [args])
  have dstBelow : RegisterBelow site.state.lay b := regs b (by simp [args])
  have offset := inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  rw [isMove] at fetched
  obtain ⟨value, sourceRead⟩ := move_read fetched moves
  have noY := inputs.noY runtime core real lifted folded s.frame t.frame setting allowed site
  rcases register_dst dstOk with ⟨d, rfl, small, rfl⟩ | ⟨d, rfl, _, rfl⟩ | ⟨d, isY, ty, rfl⟩
  · refine ⟨some 0, .placed site ?_⟩
    exact move_register_site (dst := .x d) site found opcode16 args dispatch fetched sourceRead srcRange
      dstBelow ⟨Or.inl small, by omega⟩ stopAt within offset
  · exfalso
    simp only [RegisterBelow, noY] at dstBelow
    omega
  · exact absurd rfl (inputs.dstPlain runtime core real lifted folded s.frame t.frame ins _ _ setting allowed site
      found opcode args d isY ty)

/-- Reading an F0 immediate (`[]`, a small integer, an atom) emits one constant row. -/
theorem read_constant {state readState : FnLift} {input : LiftInput} {index : Usize} {a : beam.BeamArg}
    {id : ssa.ValId} (src : LiftF0Rows.F0Src a) (immediate : ∀ r, a ≠ .XReg r)
    (run : FnLift.read state input a index = ok (.Ok id, readState)) :
    ∃ constant, FnLift.emit_constant state constant = ok (id, readState) ∧
      (a = .Nil → constant = .Nil) ∧ (∀ v, a = .LiteralInt v → constant = .Small v) ∧
      (∀ i, a = .Atom i → ∃ g, input.mc.atom_map.val[i.val]? = some g ∧ constant = .Atom g) := by
  unfold FnLift.read at run
  cases a <;> simp only [LiftF0Rows.F0Src] at src
  · -- LiteralInt
    rename_i v
    simp only [FnLift.rid, bind_ok] at run
    obtain ⟨⟨vi, s1⟩, smallRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨idEq, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    cases core.result.Result.Ok.inj idEq
    unfold FnLift.const_small at smallRun
    rw [src, bind_ok, if_pos rfl] at smallRun
    exact ⟨.Small v, smallRun, by simp, by simp, by simp⟩
  · -- Atom
    rename_i i
    simp only [FnLift.rid, bind_ok, lift] at run
    obtain ⟨g, gAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨vi, s1⟩, atomRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨idEq, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    cases core.result.Result.Ok.inj idEq
    obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ gAt
    refine ⟨.Atom _, atomRun, by simp, by simp, ?_⟩
    rintro j ⟨⟩
    exact ⟨_, by simp [BeamcProofs.Ssa.cast_usize], rfl⟩
  · exact absurd rfl (immediate _)
  · -- Nil
    simp only [FnLift.rid, bind_ok] at run
    obtain ⟨⟨vi, s1⟩, nilRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨idEq, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    cases core.result.Result.Ok.inj idEq
    exact ⟨.Nil, nilRun, by simp, by simp, by simp⟩

/-- **Named inputs (F-A Keeps PR, E1 bounds, READ-BIND-ALLOC, DECODE-LIT) for constant moves.** -/
structure ConstInputs : Prop where
  /-- F-A `typesKept` (READ-KEPT): a value type allocated by the dispatch is the function's. -/
  kept : ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded → (site : FramePlacement core s t) →
    ∀ stop, site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
    ∀ skip after, FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
    ∀ (id : ssa.ValId) ty, after.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty
  /-- E1 `lengths_fit_of_lift_function` + `typesKept` (READ-WIDTH). -/
  valuesFit : ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded → (site : FramePlacement core s t) →
    site.state.val_types.val.length < 2 ^ 32
  /-- F-A READ-BIND-ALLOC (`BindingsAllocated`). -/
  bound : ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded → (site : FramePlacement core s t) →
    LiftReadPrefix.RegistersBelow site.state
  /-- DECODE-LIT (`ImmediatesLinked.atoms`): the lifter's global atom is the decoder's atom id. -/
  atoms : ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded → (site : FramePlacement core s t) →
    ∀ (i : Nat) (g : U32), site.lifted.input.mc.atom_map.val[i]? = some g →
      Frontend.atomId site.context.link site.context.module i = some g.val

/-- **A `move` of a constant into an X register at a placement**, the shared core of the constant
moves: the operand's read emits the constant row of `constant` (`constantRead`), whose linked form
is `move [constant value]` (`lowered`); the dispatch binds the destination to the fresh id. The
immediates of F0 (`move_literal_f0`) and the module literals (`LiftB0Literal.move_literal_ref`) are
its instances. -/
theorem move_constant_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fitsRows : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (valuesFit : site.state.val_types.val.length < 2 ^ 32)
    (bound : LiftReadPrefix.RegistersBelow site.state)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (kept : ∀ skip after, FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
      ∀ (id : ssa.ValId) ty, after.val_types.val[id.val]? = some ty → site.fn.val_types.val[id.val]? = some ty)
    {ins : beam.BeamInstr} {a : beam.BeamArg} {d : U32}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode16 : ins.opcode = 64#u16)
    (args : ins.args.val = [a, .XReg d]) (small : d.val < 1024) (dstRange : (Register.x d).inRange site.state)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    {constant : ssa.lift.TermConstant} {value : FullVal}
    (constantRead : ∀ id readState, FnLift.read site.state site.lifted.input a site.bytecode = ok (.Ok id, readState) →
      FnLift.emit_constant site.state constant = ok (id, readState))
    (lowered : ∀ (id : ssa.ValId) instruction, ssa.lift.constant_instr id constant = ok instruction →
      site.fn.val_types.val[id.val]? = some .Term →
      CoreToFullSsa.instr site.fn site.base site.entry.params.val instruction (CoreToFullSsa.programLink core) =
        some (.prim ⟨.move, [.constant value], [CoreToFullSsa.slot site.entry.params.val id], none⟩))
    (fetched : source.fetch s.frame.point = some (.reference (.exec .move [.lit value] [d.val]))) :
    LocalStepSite runtime source program s t site (some 1) := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, a', b', id, readState, aAt, bAt, read, write⟩ := move_parts found opcode16 dispatch
  have aEq : a' = a := Result.ok_injective
    (aAt.symm.trans (LiftRegisters.indexed_of_getElem? ins.args 0#usize a (by simp [args])))
  have bEq : b' = .XReg d := Result.ok_injective
    (bAt.symm.trans (LiftRegisters.indexed_of_getElem? ins.args 1#usize (.XReg d) (by simp [args])))
  subst a' b'
  have emitRun := constantRead id readState read
  obtain ⟨made, readRow, built, shape, types, idEq, rowAt, appended⟩ :=
    LiftReadPrefix.emit_constant_shape emitRun valuesFit site.active site.prefixAt
  have sameRegs : readState.regs = site.state.regs := by rw [shape]
  have sameLay : readState.lay = site.state.lay := by rw [shape]
  have dstRangeRead : (Register.x d).inRange readState := by
    simpa only [Register.inRange, sameLay] using dstRange
  have sizedRead : RegistersSized readState := by
    obtain ⟨exact, small'⟩ := site.registerWidth
    exact ⟨by rw [sameRegs, sameLay]; exact exact, by rw [sameRegs]; exact small'⟩
  obtain ⟨afterShape, written⟩ := write_register (dst := .x d) dstRangeRead sizedRead write
  have afterBlocks : after.blocks = readState.blocks := by rw [afterShape]
  have afterCur : after.cur = some site.current := by rw [afterShape, shape]; exact site.active
  have nextAt : after.blocks.val[site.current.val]? = some readRow := by rw [afterBlocks]; exact rowAt
  have writtenSite : after.regs.val = site.state.regs.val.set ((Register.x d).liftSlot site.state) (some id) := by
    rw [written, sameRegs]; rfl
  have layout : after.lay = site.state.lay := by rw [afterShape, shape]
  have stack : after.hstack = site.state.hstack := by rw [afterShape, shape]
  obtain ⟨next, width, _⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1) := by
    rw [width, skipZero]; simpa using offset
  have registers := LiftPrimDispatchSites.registers_write_fresh (value := value) (entry := site.entry.params.val)
    (source := s.frame.regs) (target := t.frame.regs) (dst := .x d) dstRange ⟨Or.inl small, by omega⟩ layout writtenSite
    site.registerWidth bound (le_of_eq idEq.symm) site.registers
  have registerWidth := LiftPrimDispatchSites.registers_sized_write site.registerWidth layout (by rw [writtenSite, List.length_set])
  have handlers := LiftPrimDispatchSites.handlers_advance (sourceRegs := s.frame.regs.write d.val value)
    (targetRegs := t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val id) value) site.handlers stack
  have noEdge := LiftReadPrefix.constant_no_edge built
  have typed : site.fn.val_types.val[id.val]? = some .Term := by
    apply kept skip after dispatch
    rw [afterShape, types, idEq]
    simp
  exact constant_move_step site projected unique fitsRows stopAt within dispatch width afterCur nextAt appended
    noEdge (lowered id made built typed) fetched sourcePc registers registerWidth handlers

/-- **The narrow `move` site from an immediate** (`[]`, a small integer, an atom): the dispatch
appends one constant row and binds the destination to its fresh id; a literal move
(`move_constant_site`). -/
theorem move_literal_f0 (inputs : F0Inputs) (consts : ConstInputs)
    {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t s' : State World}
    {events : Trace} {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (site : FramePlacement core s.frame t.frame)
    (fetched : folded.fetch s.frame.point = some instruction)
    (family : instrFamily instruction = .arith)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s')
    {ins : beam.BeamInstr} {a b : beam.BeamArg} {src : FullBeam.Src} {dst : Nat}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 64)
    (args : ins.args.val = [a, b]) (f0src : LiftF0Rows.F0Src a) (immediate : ∀ r, a ≠ .XReg r)
    (srcOk : site.context.src a = some src) (dstOk : Frontend.register b = some dst)
    (lowered : LiftGuard.lowerSource site.context s.frame.point.pc ins =
      some [.reference (.exec .move [src] [dst])])
    (isMove : instruction = .reference (.exec .move [src] [dst])) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have opcode16 : ins.opcode = 64#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t setting site ins found (by rw [opcode16]; with_unfolding_all decide)
  have offset := inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, a', b', id, readState, aAt, bAt, read, _⟩ := move_parts found opcode16 dispatch
  have aEq : a' = a := Result.ok_injective
    (aAt.symm.trans (LiftRegisters.indexed_of_getElem? ins.args 0#usize a (by simp [args])))
  subst a'
  obtain ⟨constant, emitRun, isNil, isSmall, isAtom⟩ := read_constant f0src immediate read
  have constantRead : ∀ id' readState', FnLift.read site.state site.lifted.input a site.bytecode =
      ok (.Ok id', readState') → FnLift.emit_constant site.state constant = ok (id', readState') := by
    intro id' readState' again
    have same := Result.ok_injective (read.symm.trans again)
    obtain ⟨idSame, rfl⟩ := Prod.mk.inj same
    obtain rfl := Aeneas.Std.core.result.Result.Ok.inj idSame
    exact emitRun
  have fits := consts.valuesFit runtime core real lifted folded s.frame t.frame setting site
  have regs := inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
  have dstBelow : RegisterBelow site.state.lay b := regs b (by simp [args])
  have noY := inputs.noY runtime core real lifted folded s.frame t.frame setting allowed site
  rcases register_dst dstOk with ⟨d, rfl, small, rfl⟩ | ⟨d, rfl, _, rfl⟩ | ⟨d, isY, ty, rfl⟩
  rotate_left
  · exfalso
    simp only [RegisterBelow, noY] at dstBelow
    omega
  · exact absurd rfl (inputs.dstPlain runtime core real lifted folded s.frame t.frame ins _ _ setting allowed site
      found opcode args d isY ty)
  have dstRange : (Register.x d).inRange site.state := dstBelow
  have kept := consts.kept runtime core real lifted folded s.frame t.frame setting site stop stopAt within
  have bound := consts.bound runtime core real lifted folded s.frame t.frame setting site
  have projected := setting.links
  have unique := inputs.uniqueIds core real
  have fitsRows := inputs.fits runtime core real lifted folded s.frame t.frame setting site
  rw [isMove] at fetched
  refine ⟨some 1, .placed site ?_⟩
  cases a with
  | LiteralInt v =>
    obtain rfl := isSmall v rfl
    have srcEq : src = .lit (.int v.val) := by
      simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate] at srcOk
      exact srcOk.symm
    subst srcEq
    exact move_constant_site site projected unique fitsRows fits bound stopAt within kept found opcode16 args
      small dstRange offset constantRead
      (fun _ _ built typed => by
        simp only [ssa.lift.constant_instr] at built
        obtain rfl := (Result.ok_injective built).symm
        exact CoreToFullSsa.instr_term_small typed) fetched
  | Atom i =>
    obtain ⟨g, gAt, rfl⟩ := isAtom i rfl
    have linkedAtom := consts.atoms runtime core real lifted folded s.frame t.frame setting site i.val g gAt
    have srcEq : src = .lit (.atom g.val) := by
      simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, linkedAtom] at srcOk
      exact srcOk.symm
    subst srcEq
    exact move_constant_site site projected unique fitsRows fits bound stopAt within kept found opcode16 args
      small dstRange offset constantRead
      (fun _ _ built _ => by
        simp only [ssa.lift.constant_instr] at built
        obtain rfl := (Result.ok_injective built).symm
        rfl) fetched
  | Nil =>
    obtain rfl := isNil rfl
    have srcEq : src = .lit .nil := by
      simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate] at srcOk
      exact srcOk.symm
    subst srcEq
    exact move_constant_site site projected unique fitsRows fits bound stopAt within kept found opcode16 args
      small dstRange offset constantRead
      (fun _ _ built _ => by
        simp only [ssa.lift.constant_instr] at built
        obtain rfl := (Result.ok_injective built).symm
        rfl) fetched
  | XReg r => exact absurd rfl (immediate r)
  | _ => simp [LiftF0Rows.F0Src] at f0src

/-- A non-`move` F0 lowering is not in the `arith` family once imaged. -/
private theorem image_family {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core} {point : Point}
    {i : FullBeam.Instr} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference i) instruction)
    (shape : (∃ pc, i = .jump pc) ∨ i = .raise .error (.lit (.atom atomFunctionClause)) (.lit .nil) ∨
      i = .ret (.reg 0) ∨ (∃ m f args, i = .callExt m f args .tail) ∨ ∃ pc args mode, i = .callLocal pc args mode) :
    instrFamily instruction ≠ .arith := by
  rw [image]
  rcases shape with ⟨pc, rfl⟩ | rfl | rfl | ⟨m, f, args, rfl⟩ | ⟨pc, args, mode, rfl⟩ <;>
    simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.resolveRecords, instrFamily]

/-- **`FamilySitesF0 .arith`** (C3): on an F0 program the only `arith` instruction is `move`;
its sites are the register move (`move_register_f0`) and the constant move (`move_literal_f0`). -/
theorem arith_f0 (inputs : F0Inputs) (consts : ConstInputs) (placedOrLabel : F0PlacedOrLabel) :
    FamilySitesF0 .arith := by
  intro bridge pending World runtime core _inst real lifted folded entry linkedEntry setting allowed noApply _tailBif _codeFits noHandlers
    uncaught empty _safe entryAgree s t s' events instruction reached _targetReached fetched family agree moves
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
    empty entryAgree s t reached agree with placed | label
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      bridge runtime core real lifted folded s t instruction setting allowed site fetched
    have f0 := inputs.placed runtime core real lifted folded s.frame t.frame ins setting allowed site found
    rcases f0_lowered f0 lowered with ⟨_, shape⟩ | ⟨_, shape⟩ | ⟨_, _, shape⟩ |
        ⟨op, a, b, src, dst, args, srcOk, dstOk, shape⟩ | ⟨_, n, i, m, f, _, _, _, shape⟩ |
        ⟨_, n, lab, spc, _, _, _, shape⟩ | ⟨_, n, lab, spc, _, _, _, shape⟩ |
        ⟨_, _, _, _, _, _, shape⟩
    rotate_right
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [LiftHopGeneric.image_gcSafepoint image] at family
      simp [LiftHopGeneric.instrFamily, LiftHopGeneric.primFamily] at family
    rotate_right 2
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      exact absurd family (image_family image (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      exact absurd family (image_family image (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      exact absurd family (image_family image (.inl ⟨_, rfl⟩))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      exact absurd family (image_family image (.inr (.inl rfl)))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      exact absurd family (image_family image (.inr (.inr (.inl rfl))))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      have isMove := image_move image
      rw [← shape] at lowered
      have f0src : LiftF0Rows.F0Src a := f0.moveSrc (UScalar.eq_of_val_eq (by simpa using op)) a (by simp [args])
      by_cases register : ∃ r, a = .XReg r
      · obtain ⟨r, rfl⟩ := register
        exact move_register_f0 inputs bridge setting allowed site fetched family moves found op args srcOk dstOk
          lowered isMove
      · exact move_literal_f0 inputs consts setting allowed site fetched family moves found op args f0src
          (fun r same => register ⟨r, same⟩) srcOk dstOk lowered isMove
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      exact absurd family (image_family image (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))
  · have jumpFamily := pendingBlockLabel_familyF0 pending setting allowed label fetched
    rw [family] at jumpFamily
    cases jumpFamily

/-- A `return` (19) dispatch reads X0's binding and closes the active row with `Return [X0]`. -/
theorem return_closes {input : LiftInput} {before after : FnLift} {block index skip : Usize}
    {current : U32} {row : ssa.SsaBlock} {ins : beam.BeamInstr}
    (bytecode : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 19#u16)
    (run : FnLift.lift_instr before input index block = ok (.Ok skip, after))
    (active : before.cur = some current) (found : before.blocks.val[current.val]? = some row) :
    ∃ (id : ssa.ValId) (values : alloc.vec.Vec ssa.ValId), before.regs.val[0]? = some (some id) ∧
      values.val = [id] ∧ after.cur = none ∧
      after.blocks.val[current.val]? = some { row with term := .Return values } := by
  obtain ⟨id, values, read, packed, closed, _⟩ := return_lift_parts bytecode opcode run
  have binding := LiftReadPrefix.reg_val_binding read
  have valuesEq : values.val = [id] := (BeamcProofs.Ssa.push_ok _ _ _ packed).trans rfl
  have inside : current.val < before.blocks.slice.val.length := (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨out, terminate, shape⟩ :=
    LiftEmission.terminate_block_spec before.blocks.slice current (.Return values) inside
  have closedShape : FnLift.terminate before (.Return values) =
      ok { before with blocks := ⟨out⟩, cur := none } := by
    simp [FnLift.terminate, lift, bind_ok, alloc.vec.Vec.deref_mut, active, terminate]
  obtain rfl := Result.ok_injective (closedShape.symm.trans closed)
  refine ⟨id, values, binding, valuesEq, rfl, ?_⟩
  change out.val[current.val]? = _
  rw [shape, List.getElem?_set_self inside]
  have atRow : before.blocks.slice.val[current.val] = row := (List.getElem?_eq_some_iff.mp found).2
  rw [atRow]

/-- **A closing dispatch at a placement.** When the dispatch at the placement closes the active
row with terminator `term`, the row survives emission and compaction with that terminator, and
the placement's target point (the row's end) fetches the linked terminator. -/
theorem closed_target {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop : Usize} {after : FnLift} {term : ssa.SsaTerm}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (finished : after.cur = none)
    (closedAt : after.blocks.val[site.current.val]? = some { site.prefixRow with term := term })
    (fixed : ∀ map : Slice U32, ssa.verify.remap_term term map = ok term) :
    ∃ tail, LiftSsaExt.termBlock site.fn site.base site.entry.params.val term (CoreToFullSsa.programLink core) =
        some tail ∧ program.fetch t.point = some tail := by
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by rw [finished]; nofun) (List.getElem?_eq_some_iff.mp closedAt).1 bounded
  rw [← final, site.originalAt] at closedAt
  have rawEq := Option.some.inj closedAt
  have rawBody : site.original.instrs = site.prefixRow.instrs := by rw [rawEq]
  have rawTerm : site.original.term = term := by rw [rawEq]
  obtain ⟨visited, _, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, mapped, final, header, _, rank, remap, finalAt, _, _, termAt, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  rw [denseEq, site.rowAt] at finalAt
  obtain rfl := Option.some.inj finalAt
  have keepTerm := remap.2.2.2
  rw [rawTerm, fixed] at keepTerm
  have termEq : site.row.term = term := termAt.trans (Result.ok_injective keepTerm).symm
  obtain ⟨entry, tail, entryAt, lowered, fetched, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed
      (LiftSsaExt.module_function_at_of_callee unique site.linked) site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  rw [termEq] at lowered
  have offsetEq : site.offset = site.row.instrs.val.length := by
    have := site.offsetEq
    have lower := site.widthLower
    rw [rawBody] at lower
    rw [rawBody] at this
    omega
  refine ⟨tail, lowered, ?_⟩
  rw [site.targetPc, offsetEq]
  exact fetched

/-- **The linked `return` at a placement.** The placement's target point fetches `retMany [X0]`. -/
theorem return_target {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {skip stop : Usize} {after : FnLift}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 19#u16)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after)) :
    ∃ id, site.state.regs.val[0]? = some (some id) ∧
      program.fetch t.point = some (.reference (.control (.retMany [CoreToFullSsa.operand site.entry.params.val id]))) := by
  obtain ⟨id, values, binding, single, finished, closedAt⟩ :=
    return_closes found opcode dispatch site.active site.prefixAt
  obtain ⟨tail, lowered, fetched⟩ :=
    closed_target site projected unique fits stopAt within dispatch finished closedAt (fun _ => rfl)
  have shape : tail = .reference (.control (.retMany [CoreToFullSsa.operand site.entry.params.val id])) := by
    simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, single] at lowered
    exact lowered.symm
  exact ⟨id, binding, shape ▸ fetched⟩

open BeamcProofs.Top.LiftHopGeneric in
/-- The source image of `return` is `return` itself. -/
theorem image_ret {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core} {point : Point}
    {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.ret (.reg 0))) instruction) :
    instruction = .reference (.ret (.reg 0)) := by
  rw [image]
  simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction, LiftSourceNames.resolveRecords]

/-- A source `return` that takes a continuing step read X0 and had a caller. -/
theorem return_read {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s s' : State World}
    {events : Trace}
    (fetched : source.fetch s.frame.point = some (.reference (.ret (.reg 0))))
    (returns : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ value, s.frame.regs 0 = some value ∧ s.stack ≠ [] := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at returns
  cases read : s.frame.regs 0 with
  | none => simp [FullBeam.exec, FullBeam.Src.read, read] at returns
  | some value =>
    refine ⟨value, rfl, ?_⟩
    intro empty
    simp [FullBeam.exec, FullBeam.Src.read, read, returnValue, returnValues, empty] at returns

/-- **The narrow `return` site.** At a placement whose source instruction is `return` (19), the
linked row ends in `retMany [X0]` and the step is `LocalStepSite.returning`. -/
theorem return_f0 (inputs : F0Inputs)
    {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t s' : State World}
    {events : Trace}
    (setting : Setting runtime core real lifted folded)
    (site : FramePlacement core s.frame t.frame)
    (fetched : folded.fetch s.frame.point = some (.reference (.ret (.reg 0))))
    (returns : LiftGuard.sourceStep runtime folded s = .next events s')
    {ins : beam.BeamInstr}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 19) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have opcode16 : ins.opcode = 19#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t setting site ins found (by rw [opcode16]; with_unfolding_all decide)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨id, binding, targetAt⟩ := return_target site setting.links (inputs.uniqueIds core real)
    (inputs.fits runtime core real lifted folded s.frame t.frame setting site) found opcode16 stopAt within
    dispatch
  obtain ⟨value, sourceRead, caller⟩ := return_read fetched returns
  have wide := inputs.wide runtime core real lifted folded s.frame t.frame setting site
  exact ⟨some 1, .placed site (.returning binding (by omega) fetched targetAt sourceRead caller)⟩

/-- A `call_ext_only` (78) dispatch that succeeds read its arguments: `x_args` returned them. -/
theorem call_ext_only_args {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {n i : U64}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 78#u16)
    (operands : ins.args.val = [.Unsigned n, .Unsigned i])
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ ids, FnLift.x_args state input (UScalar.cast .U32 n) index = ok (.Ok ids) := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]
  have readArity : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, operands]
  unfold FnLift.lift_instr at run
  rw [indexed, bind_ok, opcode] at run
  change (do
    let (r, next) ← FnLift.lift_named_call state input (alloc.vec.Vec.deref ins.args) 78#u16 index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch r
    match flow with
    | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame _) residual
      ok (err, next)) = _ at run
  obtain ⟨⟨r, next⟩, named, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.lift_named_call at named
  simp only [readArity, BeamcCore.Lift.ssa.lift.uval, bind_ok, lift] at named
  obtain ⟨result, xr, named⟩ := (bind_eq_ok _ _ _).mp named
  cases result with
  | Ok ids => exact ⟨ids, xr⟩
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at named
    obtain ⟨rfl, rfl⟩ := named
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

/-- **A `call_ext_only` (78) dispatch to a direct or builtin import closes the row** with the tail
call terminator over the arguments `x_args` read. -/
theorem call_ext_only_closes {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {n i : U64} {callee : ssa.program.Callee} {current : U32} {row : ssa.SsaBlock}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 78#u16)
    (operands : ins.args.val = [.Unsigned n, .Unsigned i])
    (imported : FnLift.import state input (.Unsigned i) = ok callee)
    (notApply : ∀ m f, callee ≠ .Apply m f)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after))
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ ids, FnLift.x_args state input (UScalar.cast .U32 n) index = ok (.Ok ids) ∧ after.cur = none ∧
      after.blocks.val[current.val]? = some { row with term :=
        match callee with
        | .Direct fid => .TailCallDirect fid ids
        | .Bif m f => .TailCallBif m f ids
        | .Apply m f => .TailCallApply m f ids } := by
  obtain ⟨ids, readArgs⟩ := call_ext_only_args found opcode operands run
  have selected : FnLift.call_target state callee =
      ok (match callee with
        | .Direct fid => .Direct fid
        | .Bif m f => .Import m f
        | .Apply m f => .Apply m f, state) := by
    cases callee with
    | Direct fid => rfl
    | Bif m f => rfl
    | Apply m f => exact absurd rfl (notApply m f)
  obtain ⟨after', ran, closed, outputAt, -⟩ :=
    LiftCall.external_tail_dispatch state state input index block found (.inr opcode)
      (by simp [operands]) (by simp [operands]) readArgs imported selected active rowAt
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans ran))
  refine ⟨ids, readArgs, closed, ?_⟩
  cases callee <;> simpa only [tailTerm] using outputAt

/-- Unwinding through frames and continuations without handlers exits. -/
theorem unwind_done (process : Process World) (exc : Exception) :
    ∀ (stack : List Continuation) (frame : Frame), frame.handlers = [] →
      (∀ c ∈ stack, c.callHandler = none ∧ c.frame.handlers = []) →
      ∃ tr final, unwind process exc frame stack = .done tr final
  | [], frame, clear, _ => by
    rw [unwind]
    simp [clear]
  | caller :: rest, frame, clear, stackClear => by
    rw [unwind]
    have ⟨noCall, callerClear⟩ := stackClear caller (by simp)
    simp only [clear, noCall]
    exact unwind_done process exc rest caller.frame callerClear
      (fun c inside => stackClear c (by simp [inside]))

/-- A list read through `mapM` keeps its length. -/
theorem mapM_some_length {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM g = some r → r.length = l.length
  | [], r, h => by
    simp at h
    subst h
    rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ga : g a with
    | none => simp [ga] at h
    | some b =>
      cases gl : l.mapM g with
      | none => simp [ga, gl] at h
      | some bs =>
        simp [ga, gl] at h
        subst h
        simp [mapM_some_length gl]

/-- A prepended step continues only if the step continues. -/
theorem prepend_next {α : Type} {x : TracedStep α} {initial tr : Trace} {a : α}
    (step : x.prepend initial = .next tr a) : ∃ tr', x = .next tr' a := by
  cases x <;> simp [TracedStep.prepend] at step
  exact ⟨_, by rw [step.2]⟩

/-- Raising on a state without handlers or protected continuations exits. -/
theorem raise_exits {s s' : State World} {exc : Exception} {tr : Trace}
    (clear : s.frame.handlers = []) (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (step : s.raise exc = .next tr s') : False := by
  obtain ⟨_, _, exits⟩ := unwind_done s.process exc s.stack s.frame clear stackClear
  rw [State.raise, exits] at step
  cases step

/-- **A tail call to a builtin on an unhandled state that continues returned.** A raising BIF
unwinds to the exit. -/
theorem tail_builtin_returned {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s s' : State World} {events : Trace} {m f : Nat} {values : List FullVal}
    (beam : LiftGuard.sourceStep runtime source s =
      ((invokeExport runtime source.tables.exports (s.charge runtime 1).2 m f values .tail).prepend []).prepend
        (s.charge runtime 1).1)
    (builtin : source.tables.exports m f values.length = .builtin)
    (clear : s.frame.handlers = []) (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (step : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ value world trace, runtime.bifStep s.process.world s.currentModule m f values =
      (.returned value, world, trace) := by
  rw [beam] at step
  obtain ⟨_, step⟩ := prepend_next step
  obtain ⟨_, step⟩ := prepend_next step
  cases invoked : runtime.bifStep s.process.world s.currentModule m f values with
  | mk outcome rest =>
    obtain ⟨world, trace⟩ := rest
    cases outcome with
    | returned value => exact ⟨value, world, trace, rfl⟩
    | raised exc =>
      exfalso
      have callResult : runtime.callBif (s.charge runtime 1).2.process (s.charge runtime 1).2.currentModule m f values =
          (.raised exc, { (s.charge runtime 1).2.process with world }, trace) :=
        Runtime.callBif_of_bifStep invoked
      simp only [invokeExport, builtin, callResult] at step
      obtain ⟨_, step⟩ := prepend_next step
      exact raise_exits (s := { (s.charge runtime 1).2 with process := { (s.charge runtime 1).2.process with world } })
        clear stackClear step

/-- An undefined import on an unhandled state exits: it takes no continuing step. -/
theorem undefined_exits {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s s' : State World} {events : Trace} {m f : Nat} {values : List FullVal}
    (beam : LiftGuard.sourceStep runtime source s =
      ((invokeExport runtime source.tables.exports (s.charge runtime 1).2 m f values .tail).prepend []).prepend
        (s.charge runtime 1).1)
    (undefined : source.tables.exports m f values.length = .undefined)
    (clear : s.frame.handlers = []) (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (step : LiftGuard.sourceStep runtime source s = .next events s') : False := by
  rw [beam] at step
  obtain ⟨_, step⟩ := prepend_next step
  obtain ⟨_, step⟩ := prepend_next step
  simp only [invokeExport, undefined] at step
  exact raise_exits (s := (s.charge runtime 1).2) clear stackClear step

/-- **The narrow `call_ext_only` (78) site.** At a placement whose source instruction is the tail
`callExt` of an F0 program, on a state without handlers: a builtin that returns is
`importTailBuiltin`; a function of the caller's module is `CallSite.selfImport`, of another module
`CallSite.resolved`; a raising builtin and an undefined import exit, so they take no continuing
step. -/
theorem call_ext_f0 (inputs : F0Inputs)
    {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t s' : State World}
    {events : Trace} (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (tailBif : F0TailBif real) (site : FramePlacement core s.frame t.frame)
    {entry : State World} (callees : ApplyCallees runtime core lifted folded entry)
    (reached : BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s)
    (agree : StatesAgree core lifted s t)
    {ins : beam.BeamInstr} {n i : U64} {m f : Nat}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 78)
    (operands : ins.args.val = [.Unsigned n, .Unsigned i])
    (imports : site.context.import i.val = some (m, f, n.val)) (byte : n.val ≤ 255)
    (fetched : folded.fetch s.frame.point =
      some (.reference (.callExt m f ((List.range n.val).map FullBeam.Src.reg) .tail)))
    (clear : s.frame.handlers = []) (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (step : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have opcode16 : ins.opcode = 78#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t setting site ins found (by rw [opcode16]; with_unfolding_all decide)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have sourceAt := fetched
  obtain ⟨values, sourceRead⟩ : ∃ values,
      ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values := by
    have continues := step
    rw [LiftGuard.source_fetch_reference runtime folded s fetched] at continues
    cases read : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) with
    | none => simp [FullBeam.exec, read] at continues
    | some values => exact ⟨values, rfl⟩
  have beam := import_tail_source (runtime := runtime) sourceAt sourceRead
  have width : values.length = n.val := by
    rw [mapM_some_length sourceRead]
    simp
  have arity := inputs.arity runtime core real lifted folded s.frame t.frame ins n i stop setting allowed site found
    opcode operands byte stopAt within
  have sameModule : s.currentModule = t.currentModule :=
    site.sourceMod.trans (site.functionMod.trans (congrArg Point.modAtom site.targetPc).symm)
  have projected := setting.links
  have unique := inputs.uniqueIds core real
  have fitsRows := inputs.fits runtime core real lifted folded s.frame t.frame setting site
  rcases inputs.importResolves runtime core real lifted folded s.frame t.frame site ins n i m f stop setting allowed
      tailBif found opcode operands stopAt within imports byte with
    ⟨ma, fa, imported, rfl, rfl, sourceBuiltin, targetBuiltin⟩ | ⟨callee, spc, tpc, imported, resolves⟩ |
      ⟨ma, fa, imported, rfl, rfl⟩
  pick_goal 3
  · -- a name the lifter lowers to `apply`: `APPLY-TAIL-F0`
    exact inputs.applyTail runtime core real lifted folded entry s t s' events site ins n i ma fa stop setting allowed
      callees reached agree found (.inr opcode16) (by simp [operands]) (by simp [operands]) byte arity stopAt within imported
      fetched step
  rotate_left
  · -- a function of the program: a direct tail call to its entry, or an import of its export
    obtain ⟨ids, readArgs, finished, closedAt⟩ := call_ext_only_closes found opcode16 operands imported
      (fun _ _ => nofun) dispatch site.active site.prefixAt
    obtain ⟨tail, lowered, targetAt⟩ :=
      closed_target site projected unique fitsRows stopAt within dispatch finished closedAt (fun _ => rfl)
    simp only [LiftSsaExt.termBlock, LiftSsaExt.term, Option.map_eq_some_iff] at lowered
    obtain ⟨ft, lowerTerm, rfl⟩ := lowered
    have targetRead := (LiftReachableFrames.collected_reads (LiftReachableFrames.collected_args readArgs)
      site.registers byte arity).trans sourceRead
    have entered := inputs.calleeEntry runtime core real lifted folded setting allowed tailBif m f n.val callee spc tpc
      resolves values width
    obtain ⟨_, ⟨g, calleeAt, gMod, gFun⟩, sourceExport, targetExport⟩ := resolves
    obtain ⟨gAt, -, -⟩ := programLink_callee_parts calleeAt
    have boxed := function_boxed_of_lift real.lifts gAt
    rw [← width] at sourceExport targetExport
    rcases term_tailCallDirect_boxed calleeAt boxed lowerTerm with ⟨same, rfl⟩ | ⟨other, rfl⟩
    · have here : t.currentModule = m := by
        change t.frame.point.modAtom = m
        rw [site.targetPc]
        exact same.symm.trans gMod
      exact ⟨none, .placed site (.call (.selfImport m f) (sourcePc := spc) (targetPc := tpc) sourceAt targetAt
        sourceRead targetRead ⟨sourceExport, here⟩ .tail entered)⟩
    · rw [gMod, gFun] at targetAt
      exact ⟨none, .placed site (.call (.resolved m f) (sourcePc := spc) (targetPc := tpc) sourceAt targetAt
        sourceRead targetRead ⟨sourceExport, targetExport⟩ .tail entered)⟩
  obtain ⟨ids, readArgs, finished, closedAt⟩ := call_ext_only_closes found opcode16 operands imported
    (fun _ _ => nofun) dispatch site.active site.prefixAt
  obtain ⟨tail, lowered, targetAt⟩ :=
    closed_target site projected unique fitsRows stopAt within dispatch finished closedAt (fun _ => rfl)
  have shape : tail = .reference (.control
      (.callImport ma.val fa.val (ids.val.map (CoreToFullSsa.operand site.entry.params.val)) .tail)) := by
    simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term] at lowered
    exact lowered.symm
  rw [shape] at targetAt
  have targetRead := (LiftReachableFrames.collected_reads (LiftReachableFrames.collected_args readArgs)
    site.registers byte arity).trans sourceRead
  rw [← width] at sourceBuiltin targetBuiltin
  obtain ⟨value, world, trace, invoked⟩ := tail_builtin_returned beam sourceBuiltin clear stackClear step
  exact ⟨none, .importTailBuiltin sourceAt sourceRead targetAt targetRead sourceBuiltin targetBuiltin
    sameModule invoked⟩

open BeamcProofs.Top.LiftHopGeneric in
/-- The source image of a local call is the call itself. -/
theorem image_callLocal {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core} {point : Point}
    {pc : Nat} {args : List FullBeam.Src} {mode : CallMode} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.callLocal pc args mode)) instruction) :
    instruction = .reference (.callLocal pc args mode) := by
  rw [image]
  simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction, LiftSourceNames.resolveRecords]

/-- **A local tail call (`call_last` 5 / `call_only` 6) dispatch closes the row** with a direct tail
call to the function its label enters, over the arguments `x_args` read. -/
theorem local_tail_closes {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {n : U64} {lab current : U32} {row : ssa.SsaBlock}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 5#u16 ∨ ins.opcode = 6#u16)
    (arg0 : ins.args.val[0]? = some (.Unsigned n)) (arg1 : ins.args.val[1]? = some (.Label lab))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after))
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ callee ids, FnLift.local_callee state input lab index = ok (.Ok callee) ∧
      FnLift.x_args state input (UScalar.cast .U32 n) index = ok (.Ok ids) ∧ after.cur = none ∧
      after.blocks.val[current.val]? = some { row with term := .TailCallDirect callee ids } := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, found]
  have readArity : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, arg0]
  have readLabel : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.Label lab) := by
    simp [Slice.index_usize, arg1]
  obtain ⟨callee, ids, resolved, collected⟩ : ∃ callee ids,
      FnLift.local_callee state input lab index = ok (.Ok callee) ∧
      FnLift.x_args state input (UScalar.cast .U32 n) index = ok (.Ok ids) := by
    unfold FnLift.lift_instr at run
    rw [indexed, bind_ok] at run
    rcases opcode with op | op <;> rw [op] at run <;>
    · change (do
        let (r, next) ← FnLift.lift_named_call state input (alloc.vec.Vec.deref ins.args) _ index
        let flow ← core.result.Result.Insts.CoreOpsTry.branch r
        match flow with
        | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
        | .Break residual =>
          let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Usize (core.convert.FromSame _) residual
          ok (err, next)) = _ at run
      obtain ⟨⟨r, next⟩, named, run⟩ := (bind_eq_ok _ _ _).mp run
      unfold FnLift.lift_named_call at named
      simp only [readArity, readLabel, BeamcCore.Lift.ssa.lift.uval, BeamcCore.Lift.ssa.lift.label_of,
        bind_ok, lift] at named
      obtain ⟨rc, resolvedRun, named⟩ := (bind_eq_ok _ _ _).mp named
      cases rc with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at named
        obtain ⟨rfl, rfl⟩ := named
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok callee =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at named
        obtain ⟨rx, xRun, named⟩ := (bind_eq_ok _ _ _).mp named
        cases rx with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at named
          obtain ⟨rfl, rfl⟩ := named
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok ids => exact ⟨callee, ids, resolvedRun, xRun⟩
  have inside := (List.getElem?_eq_some_iff.mp rowAt).1
  obtain ⟨after', output, ran, closed, outAt, _, outRow⟩ := LiftRegisters.local_tail_dispatch state input index
    block found opcode arg0 rfl arg1 active inside resolved collected
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans ran))
  refine ⟨callee, ids, resolved, collected, closed, ?_⟩
  rw [outAt, outRow row rowAt]

/-- **The F0 site of a local tail call (`call_last` 5 / `call_only` 6).** The source enters the
function its label names (`callLocal` of the decoded entry PC); the lifter closed the placed row
with a direct tail call to the function `local_callee` resolves, linked as `callDirect` of its
entry (same module); entering it is a callee entry (`LOCAL-ENTRY-F0`). -/
theorem local_tail_f0 (inputs : F0Inputs)
    {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t s' : State World}
    {events : Trace} (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (codeFits : F0CodeFits real) (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} {n : U64} {lab : U32} {spc : Nat}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode.val = 5 ∨ ins.opcode.val = 6)
    (operands : ins.args.val = [.Unsigned n, .Label lab] ∨ ∃ z, ins.args.val = [.Unsigned n, .Label lab, .Unsigned z])
    (decoded : LiftHopGeneric.LocalCallDecoded site.context n lab spc) (byte : n.val ≤ 255)
    (fetched : folded.fetch s.frame.point =
      some (.reference (.callLocal spc ((List.range n.val).map FullBeam.Src.reg) .tail)))
    (step : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have opcode16 : ins.opcode = 5#u16 ∨ ins.opcode = 6#u16 := by
    rcases opcode with h | h
    · exact .inl (UScalar.eq_of_val_eq (by simpa using h))
    · exact .inr (UScalar.eq_of_val_eq (by simpa using h))
  obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t setting site ins found
    (by rcases opcode16 with h | h <;> rw [h] <;> with_unfolding_all decide)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have arg0 : ins.args.val[0]? = some (.Unsigned n) := by
    rcases operands with h | ⟨z, h⟩ <;> simp [h]
  have arg1 : ins.args.val[1]? = some (.Label lab) := by
    rcases operands with h | ⟨z, h⟩ <;> simp [h]
  obtain ⟨callee, ids, resolved, collected, finished, closedAt⟩ :=
    local_tail_closes found opcode16 arg0 arg1 dispatch site.active site.prefixAt
  have projected := setting.links
  have unique := inputs.uniqueIds core real
  have fitsRows := inputs.fits runtime core real lifted folded s.frame t.frame setting site
  obtain ⟨tail, lowered, targetAt⟩ :=
    closed_target site projected unique fitsRows stopAt within dispatch finished closedAt (fun _ => rfl)
  simp only [LiftSsaExt.termBlock, LiftSsaExt.term, Option.map_eq_some_iff] at lowered
  obtain ⟨ft, lowerTerm, rfl⟩ := lowered
  obtain ⟨g, tpc, calleeAt, gMod, boxed, _, entered⟩ := inputs.localEntry runtime core real lifted folded
    s.frame t.frame site lab callee n spc setting allowed codeFits resolved decoded byte
  obtain ⟨values, sourceRead⟩ : ∃ values,
      ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values := by
    have continues := step
    rw [LiftGuard.source_fetch_reference runtime folded s fetched] at continues
    cases read : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) with
    | none => simp [FullBeam.exec, read] at continues
    | some values => exact ⟨values, rfl⟩
  have width : values.length = n.val := by
    rw [mapM_some_length sourceRead]
    simp
  have arity := inputs.xArgs runtime core real lifted folded s.frame t.frame site n ids setting allowed collected byte
  have targetRead := (LiftReachableFrames.collected_reads (LiftReachableFrames.collected_args collected)
    site.registers byte arity).trans sourceRead
  rcases term_tailCallDirect_boxed calleeAt boxed lowerTerm with ⟨_, rfl⟩ | ⟨other, _⟩
  · have sMod : s.currentModule = site.fn.mod_atom.val := site.sourceMod.trans site.functionMod
    have tMod : t.currentModule = site.fn.mod_atom.val := by
      change t.frame.point.modAtom = _
      rw [site.targetPc]
    have entry : CalleeEntry core lifted ⟨⟨s.currentModule, spc⟩, fun i => values[i]?, [], none⟩
        ⟨⟨t.currentModule, tpc⟩, fun i => values[i]?, [], none⟩ := by
      rw [sMod, tMod]; exact entered values width
    exact ⟨none, .placed site (.call .direct (sourcePc := spc) (targetPc := tpc) fetched targetAt
      sourceRead targetRead trivial .tail entry)⟩
  · exact absurd gMod other

open BeamcProofs.Top.LiftHopGeneric in
/-- The source image of an imported tail call is the call itself. -/
theorem image_callExt {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core} {point : Point}
    {m f : Nat} {args : List FullBeam.Src} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.callExt m f args .tail)) instruction) :
    instruction = .reference (.callExt m f args .tail) := by
  rw [image]
  simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction, LiftSourceNames.resolveRecords]

open BeamcProofs.Top.LiftHopGeneric in
/-- A jump, raise or move F0 lowering is not in the `call` family once imaged. -/
theorem image_not_call {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {real : RealLift core} {point : Point}
    {i : FullBeam.Instr} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference i) instruction)
    (shape : (∃ pc, i = .jump pc) ∨ i = .raise .error (.lit (.atom atomFunctionClause)) (.lit .nil) ∨
      ∃ src dst, i = .exec .move [src] [dst]) :
    instrFamily instruction ≠ .call := by
  rw [image]
  rcases shape with ⟨pc, rfl⟩ | rfl | ⟨src, dst, rfl⟩ <;>
    simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords, instrFamily, primFamily]

/-- **`FamilySitesF0 .call`** (C3): on an F0 program the `call` family is `return` (19) and the tail
`call_ext_only` (78); every reachable state is handler-free (`f0Unhandled`). -/
theorem call_f0 (inputs : F0Inputs) (placedOrLabel : F0PlacedOrLabel) : FamilySitesF0 .call := by
  intro bridge pending World runtime core _inst real lifted folded entry linkedEntry setting allowed noApply tailBif _codeFits noHandlers
    uncaught empty _safe entryAgree s t s' events instruction reached _targetReached fetched family agree step
  obtain ⟨clear, stackClear⟩ :=
    f0Unhandled runtime core real lifted folded entry setting allowed noHandlers empty s reached
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
    empty entryAgree s t reached agree with placed | label
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      bridge runtime core real lifted folded s t instruction setting allowed site fetched
    have f0 := inputs.placed runtime core real lifted folded s.frame t.frame ins setting allowed site found
    rcases f0_lowered f0 lowered with ⟨_, shape⟩ | ⟨_, shape⟩ | ⟨op, _, shape⟩ |
        ⟨_, a, b, src, dst, _, _, _, shape⟩ | ⟨op, n, i, m, f, args, imports, byte, shape⟩ |
        ⟨op, n, lab, spc, args, decoded, byte, shape⟩ | ⟨op, n, lab, spc, args, decoded, byte, shape⟩ |
        ⟨_, _, _, _, _, _, shape⟩
    rotate_right
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [LiftHopGeneric.image_gcSafepoint image] at family
      simp [LiftHopGeneric.instrFamily, LiftHopGeneric.primFamily] at family
    rotate_right 2
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [image_callLocal image] at fetched
      exact local_tail_f0 inputs setting allowed tailBif.codeFits site found op args decoded byte fetched step
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [image_callLocal image] at fetched
      exact inputs.localCall runtime core real lifted folded entry s t s' events site ins n lab spc setting allowed
        tailBif.codeFits noHandlers uncaught empty reached found op args decoded byte lowered fetched step
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      exact absurd family (image_not_call image (.inl ⟨_, rfl⟩))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      exact absurd family (image_not_call image (.inr (.inl rfl)))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [image_ret image] at fetched
      exact return_f0 inputs setting site fetched step found op
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      exact absurd family (image_not_call image (.inr (.inr ⟨_, _, rfl⟩)))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rw [image_callExt image] at fetched
      exact call_ext_f0 inputs setting allowed tailBif site (applyCallees_of_noApply setting noApply entry) reached
        agree found op args imports byte fetched clear
        stackClear step
  · have jumpFamily := pendingBlockLabel_familyF0 pending setting allowed label fetched
    rw [family] at jumpFamily
    cases jumpFamily

end BeamcProofs.Top.LiftF0Sites
