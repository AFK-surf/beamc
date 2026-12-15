import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0Funs
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
import BeamcProofs.Top.LiftB0Test
import BeamcProofs.Top.LiftHopF0Fallthrough

/-! # funs/apply widening, item C: the closure call site (`call_fun` 75, non-tail)

A non-tail `call_fun n` reads the closure from `x[n]` and the arguments `x[0..n)` (no row emitted),
takes the exception edge, allocates the result, appends `CallFun` and binds `x0`
(`LiftB0Funs.fun_call_parts`, `CallRowEmission`). Outside a `try` the linked row is the reference
`callClosure` on the same operands, and the site is `LocalStepSite.indirectCall`: the call pair
(`CallPair.closure`), the resume (`call_resume`, `CallContinuationsAgree.resumeSingle`), and where
the closure goes, the inputs `sourceResolves` / `targetResolves` / `calleeEntry` (the FunT agreement
of item F and the callee entry). -/

namespace BeamcProofs.Top.LiftB0FunCalls

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

variable {World : Type}

/-- **The `call_fun` / `call_fun2` dispatch**: a successful `lift_instr` there is a successful
`lift_fun_call`. -/
theorem fun_call_dispatch {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 75#u16 ∨ ins.opcode = 178#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    FnLift.lift_fun_call state input (alloc.vec.Vec.deref ins.args) ins.opcode index block =
      ok (.Ok skip, after) := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rw [FnLift.lift_instr, indexed, bind_ok] at run
  rcases opcode with h | h <;> rw [h] at run ⊢ <;> exact run

/-- The closure call row's place in the compacted row, and its linked block at the placement. -/
theorem installed_closure_call {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {dst closure : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length]? = some (.CallFun dst closure args none)) :
    ∃ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.CallFun dst closure args none) (CoreToFullSsa.programLink core) = some body ∧
      program.fetch t.point = some body := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    exact LiftMixed.reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
      fun i => (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  obtain ⟨movedWidth, rewritten⟩ := LiftLiteral.edge_remap_rows remapped.2.2.1
  obtain ⟨updated, movedAt, operation⟩ := rewritten _ _ emitted
  have updatedEq : updated = .CallFun dst closure args none := (Result.ok_injective operation).symm
  subst updatedEq
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions, finalEq] at kept finalWidth
  have position : site.prefixRow.instrs.val.length + shift = site.offset := by
    rw [site.offsetEq, finalWidth, movedWidth]
    omega
  rw [position] at kept
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  exact ⟨body, translated, by rw [site.targetPc]; exact fetched⟩

/-- The `apply` call row's place in the compacted row, and its linked block at the placement. -/
theorem installed_apply_call {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {dst modV funV : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length]? = some (.CallApply dst modV funV args none)) :
    ∃ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.CallApply dst modV funV args none) (CoreToFullSsa.programLink core) = some body ∧
      program.fetch t.point = some body := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    exact LiftMixed.reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
      fun i => (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  obtain ⟨movedWidth, rewritten⟩ := LiftLiteral.edge_remap_rows remapped.2.2.1
  obtain ⟨updated, movedAt, operation⟩ := rewritten _ _ emitted
  have updatedEq : updated = .CallApply dst modV funV args none := (Result.ok_injective operation).symm
  subst updatedEq
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions, finalEq] at kept finalWidth
  have position : site.prefixRow.instrs.val.length + shift = site.offset := by
    rw [site.offsetEq, finalWidth, movedWidth]
    omega
  rw [position] at kept
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  exact ⟨body, translated, by rw [site.targetPc]; exact fetched⟩

/-- The linked block of an unprotected `apply` call: the reference `callApply` on the same
operands, keeping the result in its slot. -/
theorem lowered_apply_call {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {dst modV funV : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr names f base entry (.CallApply dst modV funV args none) link = some body) :
    body = .reference (.control (.callApply (CoreToFullSsa.operand entry modV) (CoreToFullSsa.operand entry funV)
      (args.val.map (CoreToFullSsa.operand entry)) (.keep (CoreToFullSsa.slot entry dst)))) := by
  cases program <;>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr] at lowered <;>
    exact lowered.symm

theorem installed_closure_call_any {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {dst closure : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {handler : Option ssa.BlockId}
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length]? = some (.CallFun dst closure args handler)) :
    ∃ installed body, (installed = none ↔ handler = none) ∧
      site.row.instrs.val[site.offset]? = some (.CallFun dst closure args installed) ∧
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.CallFun dst closure args installed) (CoreToFullSsa.programLink core) = some body ∧
      program.fetch t.point = some body := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    exact LiftMixed.reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
      fun i => (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  obtain ⟨movedWidth, rewritten⟩ := LiftLiteral.edge_remap_rows remapped.2.2.1
  obtain ⟨updated, movedAt, operation⟩ := rewritten _ _ emitted
  obtain ⟨installed, protection, rfl⟩ : ∃ installed, (installed = none ↔ handler = none) ∧
      updated = .CallFun dst closure args installed := by
    cases handler with
    | none => exact ⟨none, Iff.rfl, (Result.ok_injective operation).symm⟩
    | some edge =>
      simp only [ssa.verify.set_instr_edge, lift, bind_ok] at operation
      obtain ⟨next, _, finished⟩ := (bind_eq_ok _ _ _).mp operation
      exact ⟨some next, by simp, (Result.ok_injective finished).symm⟩
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions, finalEq] at kept finalWidth
  have position : site.prefixRow.instrs.val.length + shift = site.offset := by
    rw [site.offsetEq, finalWidth, movedWidth]
    omega
  rw [position] at kept
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  exact ⟨installed, body, protection, kept, translated, by rw [site.targetPc]; exact fetched⟩

/-- The linked block of a closure call inside a `try`: a caught `callClosure` on the same operands
with the handler's exception target. -/
theorem lowered_caught_closure_call {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {dst closure : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {edge : ssa.BlockId} {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr names f base entry (.CallFun dst closure args (some edge)) link = some body) :
    ∃ target, LiftSsaExt.exceptionTarget f base edge = some target ∧
      body = .caughtCall (.callClosure (CoreToFullSsa.operand entry closure)
        (args.val.map (CoreToFullSsa.operand entry)) (.keep (CoreToFullSsa.slot entry dst))) target := by
  cases program with
  | reference => simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr] at lowered
  | extended =>
    change (match LiftSsaExt.exceptionTarget f base edge with
      | some handler => do
        let .control call ← CoreToFullSsa.instr f base entry (.CallFun dst closure args none) link
          | none
        return LiftSsaExt.Block.caughtCall call handler
      | none => (CoreToFullSsa.bifFailure f base entry (.CallFun dst closure args none) edge).map
          LiftSsaExt.Block.reference) = _ at lowered
    cases found : LiftSsaExt.exceptionTarget f base edge with
    | none =>
      rw [found] at lowered
      first
        | cases lowered
        | (simp [CoreToFullSsa.bifFailure] at lowered; done)
    | some target =>
      rw [found] at lowered
      simp [CoreToFullSsa.instr] at lowered
      exact ⟨target, rfl, lowered.symm⟩

/-- The linked block of an unprotected closure call: the reference `callClosure` on the same
operands, keeping the result in its slot. -/
theorem lowered_closure_call {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {dst closure : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr names f base entry (.CallFun dst closure args none) link = some body) :
    body = .reference (.control (.callClosure (CoreToFullSsa.operand entry closure)
      (args.val.map (CoreToFullSsa.operand entry)) (.keep (CoreToFullSsa.slot entry dst)))) := by
  cases program <;>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr] at lowered <;>
    exact lowered.symm

set_option maxHeartbeats 1600000 in
/-- **C: a non-tail `call_fun` (75) outside a `try`, at a frame placement.** The lifter reads the
closure `x[n]` and the arguments `x[0..n)`, appends `CallFun` and binds `x0`; the linked row is the
reference `callClosure` on the same operands. Where the closure goes on each side is the input
(`sourceResolves`, `targetResolves`: the FunT agreement, item F; `calleeEntry`). -/
theorem closure_call_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {n : U64}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 75#u16)
    (args : ins.args.val = [.Unsigned n]) (byte : n.val ≤ 255)
    (xBank : n.val < site.state.lay.nx.val)
    (sourceAt : source.fetch s.frame.point = some (.reference
      (.callFun (.reg n.val) ((List.range n.val).map FullBeam.Src.reg) (.keep 0))))
    (resumePc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (nonTail : ∀ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail →
      ¬ 0#usize < tail)
    (plain : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    {fn : FullVal} (fnRead : s.frame.regs n.val = some fn)
    {values : List FullVal}
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values)
    {entry targetEntry : Point} {passed : List FullVal}
    (sourceResolves : LiftIndirect.Resolution source.tables.exports source.tables.funs values (.closure fn)
      (.enter entry passed))
    (targetResolves : LiftIndirect.Resolution program.tables.exports program.tables.funs values (.closure fn)
      (.enter targetEntry passed))
    (calleeEntry : CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
      ⟨targetEntry, fun i => passed[i]?, [], none⟩) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have call := fun_call_dispatch found (.inl opcode) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, tailCase⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨_, argAt, regRead, rfl⟩ | ⟨bad, _⟩
  swap
  · exact absurd bad (by decide)
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  obtain ⟨tail, tailRun, tailCase⟩ := tailCase
  rcases tailCase with ⟨pos, _⟩ | ⟨_, skipZero, handler, exceptional, allocated, emitted, clobbered, d, row,
    edge, fresh, rowRun, emit, clobber, width, finish⟩
  · exact absurd pos (nonTail tail tailRun)
  subst skipZero
  have rowEq : row = .CallFun d closure vals handler := by
    unfold ssa.lift.call_instr at rowRun
    exact (Result.ok_injective rowRun).symm
  subst rowEq
  let run : CallRowEmission site.state after site.lifted.input (.CallFun d closure vals handler) :=
    ⟨handler, d, exceptional, allocated, emitted, clobbered, ⟨_, edge⟩, fresh, emit, clobber, width, finish⟩
  have retained := site.lifted.emitsIn_retained site.emission
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  obtain ⟨active, hstack, layout, widthR, ⟨nextRow, nextAt, nextBody⟩, xRegs, yRegs, newer, protection⟩ :=
    run.effects rowsFit valuesFit site.active site.prefixAt
  -- outside a `try` the call takes no exception edge
  have handlerNone : handler = none := by
    have act := site.handlers.1
    rw [uncaught, plain] at act
    exact protection.mpr (List.reverse_eq_nil_iff.mp (List.forall₂_nil_left_iff.mp act))
  subst handlerNone
  obtain ⟨next, step, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have kept : nextRow.instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have emittedAt : site.original.instrs.val[site.prefixRow.instrs.val.length]? =
      some (.CallFun d closure vals none) := by
    obtain ⟨rest, complete⟩ := kept
    rw [← complete, nextBody]
    simp
  obtain ⟨body, lowered, fetched⟩ := installed_closure_call site projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits emittedAt
  rw [lowered_closure_call lowered] at fetched
  -- the operands read the same values
  have collected := collected_args xArgs
  rw [← castEq] at collected
  have reads := collected_reads collected site.registers byte (by omega)
  have bound := LiftReadPrefix.reg_val_binding regRead
  have nVal : n32.val = n.val := by rw [← castEq]; exact arity_cast byte
  rw [nVal] at bound
  have funRead : (CoreToFullSsa.operand site.entry.params.val closure).read t.frame.regs = some fn := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val closure) = some fn
    rw [← site.registers.1 n.val xBank closure bound]
    exact fnRead
  have pair : LiftIndirect.CallPair source s t values (.keep 0)
      (.keep (CoreToFullSsa.slot site.entry.params.val d)) (.closure fn)
      (.callClosure (CoreToFullSsa.operand site.entry.params.val closure)
        (vals.val.map (CoreToFullSsa.operand site.entry.params.val))
        (.keep (CoreToFullSsa.slot site.entry.params.val d))) :=
    .closure sourceAt (by simpa [FullBeam.Src.read] using fnRead) funRead valuesRead (reads.trans valuesRead)
  -- the resumed frames
  have clear := site.handlers.2.1
  have resume (value : FullVal) :=
    call_resume site (pre := []) (regs := t.frame.regs) (by simpa using step) emission active hstack layout
      widthR nextAt (by simpa using nextBody) kept xRegs yRegs newer resumePc (by omega) (fun _ _ => rfl) value
  have saved : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
      ⟨t.advance.frame, CoreToFullSsa.slot site.entry.params.val d, none, none⟩ := by
    refine ⟨CoreToFullSsa.slot site.entry.params.val d, rfl, rfl, rfl, ?_, .unprotected plain clear rfl rfl⟩
    intro value
    rw [LiftSsaExt.Program.returnCaller_clear program _ clear]
    exact resume value
  exact ⟨none, .placed site (.indirectCall pair fetched sourceResolves targetResolves (.resumeSingle _ saved)
    calleeEntry)⟩

set_option maxHeartbeats 1600000 in
/-- **C: a non-tail `call_fun2` (178) on an X register outside a `try`, at a frame placement.** The
lifter reads the closure `x[r]` and the arguments `x[0..n)`, appends `CallFun` and binds `x0`; the linked row is the
reference `callClosure` on the same operands. Where the closure goes on each side is the input
(`sourceResolves`, `targetResolves`: the FunT agreement, item F; `calleeEntry`). -/
theorem closure2_call_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {tag : beam.BeamArg} {n : U64} {r : U32}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 178#u16)
    (args : ins.args.val = [tag, .Unsigned n, .XReg r]) (byte : n.val ≤ 255)
    (xBank : n.val ≤ site.state.lay.nx.val) (rBank : r.val < site.state.lay.nx.val)
    (sourceAt : source.fetch s.frame.point = some (.reference
      (.callFun (.reg r.val) ((List.range n.val).map FullBeam.Src.reg) (.keep 0))))
    (resumePc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (nonTail : ∀ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail →
      ¬ 0#usize < tail)
    (plain : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    {fn : FullVal} (fnRead : s.frame.regs r.val = some fn)
    {values : List FullVal}
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values)
    {entry targetEntry : Point} {passed : List FullVal}
    (sourceResolves : LiftIndirect.Resolution source.tables.exports source.tables.funs values (.closure fn)
      (.enter entry passed))
    (targetResolves : LiftIndirect.Resolution program.tables.exports program.tables.funs values (.closure fn)
      (.enter targetEntry passed))
    (calleeEntry : CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
      ⟨targetEntry, fun i => passed[i]?, [], none⟩) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have call := fun_call_dispatch found (.inr opcode) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, tailCase⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨bad, _⟩ | ⟨_, argAt, closureArg, closureAt, readRun⟩
  · exact absurd bad (by decide)
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have closureIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok (.XReg r) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (closureAt.symm.trans closureIs)
  obtain ⟨rfl, bound⟩ := LiftB0Test.read_x readRun
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  obtain ⟨tail, tailRun, tailCase⟩ := tailCase
  rcases tailCase with ⟨pos, _⟩ | ⟨_, skipZero, handler, exceptional, allocated, emitted, clobbered, d, row,
    edge, fresh, rowRun, emit, clobber, width, finish⟩
  · exact absurd pos (nonTail tail tailRun)
  subst skipZero
  have rowEq : row = .CallFun d closure vals handler := by
    unfold ssa.lift.call_instr at rowRun
    exact (Result.ok_injective rowRun).symm
  subst rowEq
  let run : CallRowEmission site.state after site.lifted.input (.CallFun d closure vals handler) :=
    ⟨handler, d, exceptional, allocated, emitted, clobbered, ⟨_, edge⟩, fresh, emit, clobber, width, finish⟩
  have retained := site.lifted.emitsIn_retained site.emission
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  obtain ⟨active, hstack, layout, widthR, ⟨nextRow, nextAt, nextBody⟩, xRegs, yRegs, newer, protection⟩ :=
    run.effects rowsFit valuesFit site.active site.prefixAt
  -- outside a `try` the call takes no exception edge
  have handlerNone : handler = none := by
    have act := site.handlers.1
    rw [uncaught, plain] at act
    exact protection.mpr (List.reverse_eq_nil_iff.mp (List.forall₂_nil_left_iff.mp act))
  subst handlerNone
  obtain ⟨next, step, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have kept : nextRow.instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have emittedAt : site.original.instrs.val[site.prefixRow.instrs.val.length]? =
      some (.CallFun d closure vals none) := by
    obtain ⟨rest, complete⟩ := kept
    rw [← complete, nextBody]
    simp
  obtain ⟨body, lowered, fetched⟩ := installed_closure_call site projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits emittedAt
  rw [lowered_closure_call lowered] at fetched
  -- the operands read the same values
  have collected := collected_args xArgs
  rw [← castEq] at collected
  have reads := collected_reads collected site.registers byte xBank
  have funRead : (CoreToFullSsa.operand site.entry.params.val closure).read t.frame.regs = some fn := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val closure) = some fn
    rw [← site.registers.1 r.val rBank closure bound]
    exact fnRead
  have pair : LiftIndirect.CallPair source s t values (.keep 0)
      (.keep (CoreToFullSsa.slot site.entry.params.val d)) (.closure fn)
      (.callClosure (CoreToFullSsa.operand site.entry.params.val closure)
        (vals.val.map (CoreToFullSsa.operand site.entry.params.val))
        (.keep (CoreToFullSsa.slot site.entry.params.val d))) :=
    .closure sourceAt (by simpa [FullBeam.Src.read] using fnRead) funRead valuesRead (reads.trans valuesRead)
  -- the resumed frames
  have clear := site.handlers.2.1
  have resume (value : FullVal) :=
    call_resume site (pre := []) (regs := t.frame.regs) (by simpa using step) emission active hstack layout
      widthR nextAt (by simpa using nextBody) kept xRegs yRegs newer resumePc (by omega) (fun _ _ => rfl) value
  have saved : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
      ⟨t.advance.frame, CoreToFullSsa.slot site.entry.params.val d, none, none⟩ := by
    refine ⟨CoreToFullSsa.slot site.entry.params.val d, rfl, rfl, rfl, ?_, .unprotected plain clear rfl rfl⟩
    intro value
    rw [LiftSsaExt.Program.returnCaller_clear program _ clear]
    exact resume value
  exact ⟨none, .placed site (.indirectCall pair fetched sourceResolves targetResolves (.resumeSingle _ saved)
    calleeEntry)⟩

set_option maxHeartbeats 1600000 in
/-- **D: a non-tail `apply` (112) outside a `try`, at a frame placement.** The lifter reads the
arguments `x[0..n)`, the module `x[n]` and the function `x[n+1]`, appends `CallApply` and binds
`x0`; the linked row is the reference `callApply` on the same operands. Where the call goes on each
side is the input (`sourceResolves`, `targetResolves`, `calleeEntry`). -/
theorem apply_call_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {n : U64}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 112#u16)
    (args : ins.args.val = [.Unsigned n]) (byte : n.val ≤ 255)
    (xBank : n.val + 1 < site.state.lay.nx.val)
    (sourceAt : source.fetch s.frame.point = some (.reference
      (.apply (.reg n.val) (.reg (n.val + 1)) ((List.range n.val).map FullBeam.Src.reg) (.keep 0))))
    (resumePc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (plain : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    {m f : FullVal} (mRead : s.frame.regs n.val = some m) (fRead : s.frame.regs (n.val + 1) = some f)
    {values : List FullVal}
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values)
    {entry targetEntry : Point} {passed : List FullVal}
    (sourceResolves : LiftIndirect.Resolution source.tables.exports source.tables.funs values (.apply m f)
      (.enter entry passed))
    (targetResolves : LiftIndirect.Resolution program.tables.exports program.tables.funs values (.apply m f)
      (.enter targetEntry passed))
    (calleeEntry : CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
      ⟨targetEntry, fun i => passed[i]?, [], none⟩) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, call⟩ := LiftB0Funs.apply_or_make_fun_dispatch found (.inl opcode) dispatch
  subst skipZero
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, n1, vals, modV, funV, d, handler, exceptional, allocated, emitted, clobbered,
    argAt, uvalRun, castEq, xArgs, modRun, next1, funRun, edge, fresh, emit, clobber, width, finish⟩ :=
    LiftB0Funs.apply_parts call
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  let run : CallRowEmission site.state after site.lifted.input (.CallApply d modV funV vals handler) :=
    ⟨handler, d, exceptional, allocated, emitted, clobbered, ⟨_, edge⟩, fresh, emit, clobber, width, finish⟩
  have retained := site.lifted.emitsIn_retained site.emission
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  obtain ⟨active, hstack, layout, widthR, ⟨nextRow, nextAt, nextBody⟩, xRegs, yRegs, newer, protection⟩ :=
    run.effects rowsFit valuesFit site.active site.prefixAt
  have handlerNone : handler = none := by
    have act := site.handlers.1
    rw [uncaught, plain] at act
    exact protection.mpr (List.reverse_eq_nil_iff.mp (List.forall₂_nil_left_iff.mp act))
  subst handlerNone
  obtain ⟨next, step, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have kept : nextRow.instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have emittedAt : site.original.instrs.val[site.prefixRow.instrs.val.length]? =
      some (.CallApply d modV funV vals none) := by
    obtain ⟨rest, complete⟩ := kept
    rw [← complete, nextBody]
    simp
  obtain ⟨body, lowered, fetched⟩ := installed_apply_call site projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits emittedAt
  rw [lowered_apply_call lowered] at fetched
  -- the operands read the same values
  have collected := collected_args xArgs
  rw [← castEq] at collected
  have reads := collected_reads collected site.registers byte (by omega)
  have nVal : n32.val = n.val := by rw [← castEq]; exact arity_cast byte
  have n1Val : n1.val = n.val + 1 := by
    have := UScalar.add_equiv n32 1#u32
    rw [next1] at this
    simp at this
    omega
  have modBound := LiftReadPrefix.reg_val_binding modRun
  have funBound := LiftReadPrefix.reg_val_binding funRun
  rw [nVal] at modBound
  rw [n1Val] at funBound
  have modRead' : (CoreToFullSsa.operand site.entry.params.val modV).read t.frame.regs = some m := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val modV) = some m
    rw [← site.registers.1 n.val (by omega) modV modBound]
    exact mRead
  have funRead' : (CoreToFullSsa.operand site.entry.params.val funV).read t.frame.regs = some f := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val funV) = some f
    rw [← site.registers.1 (n.val + 1) xBank funV funBound]
    exact fRead
  have pair : LiftIndirect.CallPair source s t values (.keep 0)
      (.keep (CoreToFullSsa.slot site.entry.params.val d)) (.apply m f)
      (.callApply (CoreToFullSsa.operand site.entry.params.val modV) (CoreToFullSsa.operand site.entry.params.val funV)
        (vals.val.map (CoreToFullSsa.operand site.entry.params.val))
        (.keep (CoreToFullSsa.slot site.entry.params.val d))) :=
    .applied sourceAt (by simpa [FullBeam.Src.read] using mRead) (by simpa [FullBeam.Src.read] using fRead)
      modRead' funRead' valuesRead (reads.trans valuesRead)
  have clear := site.handlers.2.1
  have resume (value : FullVal) :=
    call_resume site (pre := []) (regs := t.frame.regs) (by simpa using step) emission active hstack layout
      widthR nextAt (by simpa using nextBody) kept xRegs yRegs newer resumePc (by omega) (fun _ _ => rfl) value
  have saved : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
      ⟨t.advance.frame, CoreToFullSsa.slot site.entry.params.val d, none, none⟩ := by
    refine ⟨CoreToFullSsa.slot site.entry.params.val d, rfl, rfl, rfl, ?_, .unprotected plain clear rfl rfl⟩
    intro value
    rw [LiftSsaExt.Program.returnCaller_clear program _ clear]
    exact resume value
  exact ⟨none, .placed site (.indirectCall pair fetched sourceResolves targetResolves (.resumeSingle _ saved)
    calleeEntry)⟩

/-- **The tail call a placement's dispatch closes its row with.** When the dispatch at the placement
terminates the active row with a tail call `term` (no edges, kept by the renumbering), the placement
fetches its linked terminator. -/
theorem tail_term_fetch {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop : Usize} {after : FnLift} {term : ssa.SsaTerm}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (terminated : FnLift.terminate site.state term = ok after)
    (kept : ∀ ids out, ssa.verify.remap_term term ids = ok out → out = term)
    {tail : LiftSsaExt.Block}
    (lowered : LiftSsaExt.termBlock site.fn site.base site.entry.params.val term
      (CoreToFullSsa.programLink core) = some tail) :
    program.fetch t.point = some tail := by
  obtain ⟨rowOut, closedOut, _, _⟩ := terminate_row terminated site.active site.prefixAt
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by rw [closedOut]; exact nofun) (List.getElem?_eq_some_iff.mp rowOut).1 bounded
  have closedAt := rowOut
  rw [← final, site.originalAt] at closedAt
  have shape := Option.some.inj closedAt
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final', header, _, rank, remapped, row, _, _, finalTerm, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have finalEq : final' = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  subst finalEq
  have termEq : site.original.term = term := by rw [shape]
  have remappedTerm := remapped.2.2.2
  rw [termEq] at remappedTerm
  have sameTerm := kept _ _ remappedTerm
  obtain ⟨entry, tail', entryAt, translated, fetched, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed
      (LiftSsaExt.module_function_at_of_callee unique site.linked) site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  rw [finalTerm, sameTerm, lowered] at translated
  obtain rfl := Option.some.inj translated
  have instrsEq : site.original.instrs = site.prefixRow.instrs := by rw [shape]
  have offset : site.offset = site.row.instrs.val.length := by
    have lower := site.widthLower
    rw [site.offsetEq, instrsEq]
    rw [instrsEq] at lower
    omega
  rw [site.targetPc, offset]
  exact fetched

set_option maxHeartbeats 1600000 in
/-- **D: `apply_last` (113) at a frame placement.** The lifter reads the arguments, the module `x[n]`
and the function `x[n+1]`, and closes the row with `TailCallApply`; the linked terminator is the
reference tail `callApply` on the same operands. Where the call goes on each side is the input. -/
theorem apply_last_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {n frameSize : U64}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 113#u16)
    (args : ins.args.val = [.Unsigned n, .Unsigned frameSize]) (byte : n.val ≤ 255)
    (xBank : n.val + 1 < site.state.lay.nx.val)
    (sourceAt : source.fetch s.frame.point = some (.reference
      (.apply (.reg n.val) (.reg (n.val + 1)) ((List.range n.val).map FullBeam.Src.reg) .tail)))
    {m f : FullVal} (mRead : s.frame.regs n.val = some m) (fRead : s.frame.regs (n.val + 1) = some f)
    {values : List FullVal}
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values)
    {entry targetEntry : Point} {passed : List FullVal}
    (sourceResolves : LiftIndirect.Resolution source.tables.exports source.tables.funs values (.apply m f)
      (.enter entry passed))
    (targetResolves : LiftIndirect.Resolution program.tables.exports program.tables.funs values (.apply m f)
      (.enter targetEntry passed))
    (calleeEntry : CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
      ⟨targetEntry, fun i => passed[i]?, [], none⟩) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, call⟩ := LiftB0Funs.apply_or_make_fun_dispatch found (.inr (.inl opcode)) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, n1, vals, modV, funV, argAt, uvalRun, castEq, xArgs, modRun, next1, funRun,
    terminated⟩ := LiftB0Funs.apply_last_parts call
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  have fetched := tail_term_fetch site projected unique fits stopAt within dispatch terminated
    (fun ids out run => by simp [ssa.verify.remap_term] at run; exact run.symm)
    (tail := .reference (.control (.callApply (CoreToFullSsa.operand site.entry.params.val modV)
      (CoreToFullSsa.operand site.entry.params.val funV)
      (vals.val.map (CoreToFullSsa.operand site.entry.params.val)) .tail)))
    (by simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term])
  -- the operands read the same values
  have collected := collected_args xArgs
  rw [← castEq] at collected
  have reads := collected_reads collected site.registers byte (by omega)
  have nVal : n32.val = n.val := by rw [← castEq]; exact arity_cast byte
  have n1Val : n1.val = n.val + 1 := by
    have := UScalar.add_equiv n32 1#u32
    rw [next1] at this
    simp at this
    omega
  have modBound := LiftReadPrefix.reg_val_binding modRun
  have funBound := LiftReadPrefix.reg_val_binding funRun
  rw [nVal] at modBound
  rw [n1Val] at funBound
  have modRead' : (CoreToFullSsa.operand site.entry.params.val modV).read t.frame.regs = some m := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val modV) = some m
    rw [← site.registers.1 n.val (by omega) modV modBound]
    exact mRead
  have funRead' : (CoreToFullSsa.operand site.entry.params.val funV).read t.frame.regs = some f := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val funV) = some f
    rw [← site.registers.1 (n.val + 1) xBank funV funBound]
    exact fRead
  have pair : LiftIndirect.CallPair source s t values .tail .tail (.apply m f)
      (.callApply (CoreToFullSsa.operand site.entry.params.val modV) (CoreToFullSsa.operand site.entry.params.val funV)
        (vals.val.map (CoreToFullSsa.operand site.entry.params.val)) .tail) :=
    .applied sourceAt (by simpa [FullBeam.Src.read] using mRead) (by simpa [FullBeam.Src.read] using fRead)
      modRead' funRead' valuesRead (reads.trans valuesRead)
  exact ⟨none, .placed site (.indirectCall pair fetched sourceResolves targetResolves .tail calleeEntry)⟩

set_option maxHeartbeats 1600000 in
/-- **C: `call_fun` (75) in tail position, at a frame placement.** Before a `return`
(`tail_after > 0`) the lifter closes the row with `TailCallFun` and skips the return; the source
projection folds the pair into one `tailClosure`. The linked terminator is the reference tail
`callClosure` on the same operands. Where the closure goes on each side is the input. -/
theorem closure_tail_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {n : U64}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 75#u16)
    (args : ins.args.val = [.Unsigned n]) (byte : n.val ≤ 255)
    (xBank : n.val < site.state.lay.nx.val)
    (sourceAt : source.fetch s.frame.point = some (.tailClosure (.reg n.val)
      ((List.range n.val).map FullBeam.Src.reg)))
    (isTail : ∀ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail →
      0#usize < tail)
    (plain : s.frame.handlers = [])
    {fn : FullVal} (fnRead : s.frame.regs n.val = some fn)
    {values : List FullVal}
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values)
    {entry targetEntry : Point} {passed : List FullVal}
    (sourceResolves : LiftIndirect.Resolution source.tables.exports source.tables.funs values (.closure fn)
      (.enter entry passed))
    (targetResolves : LiftIndirect.Resolution program.tables.exports program.tables.funs values (.closure fn)
      (.enter targetEntry passed))
    (calleeEntry : CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
      ⟨targetEntry, fun i => passed[i]?, [], none⟩) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have call := fun_call_dispatch found (.inl opcode) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, tailCase⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨_, argAt, regRead, rfl⟩ | ⟨bad, _⟩
  swap
  · exact absurd bad (by decide)
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  obtain ⟨tail, tailRun, tailCase⟩ := tailCase
  rcases tailCase with ⟨_, _, blocks, cur, finished, afterEq⟩ | ⟨notPos, _⟩
  swap
  · exact absurd (isTail tail tailRun) notPos
  have terminated : FnLift.terminate site.state (.TailCallFun closure vals) = ok after := by
    unfold ssa.lift.finish_tail_call at finished
    simp only [bind_ok] at finished
    unfold FnLift.terminate
    simp [lift, alloc.vec.Vec.deref_mut, finished, afterEq]
  have fetched := tail_term_fetch site projected unique fits stopAt within dispatch terminated
    (fun ids out run => by simp [ssa.verify.remap_term] at run; exact run.symm)
    (tail := .reference (.control (.callClosure (CoreToFullSsa.operand site.entry.params.val closure)
      (vals.val.map (CoreToFullSsa.operand site.entry.params.val)) .tail)))
    (by simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term])
  have collected := collected_args xArgs
  rw [← castEq] at collected
  have reads := collected_reads collected site.registers byte (by omega)
  have bound := LiftReadPrefix.reg_val_binding regRead
  have nVal : n32.val = n.val := by rw [← castEq]; exact arity_cast byte
  rw [nVal] at bound
  have funRead : (CoreToFullSsa.operand site.entry.params.val closure).read t.frame.regs = some fn := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val closure) = some fn
    rw [← site.registers.1 n.val xBank closure bound]
    exact fnRead
  have pair : LiftIndirect.CallPair source s t values .tail .tail (.closure fn)
      (.callClosure (CoreToFullSsa.operand site.entry.params.val closure)
        (vals.val.map (CoreToFullSsa.operand site.entry.params.val)) .tail) :=
    .foldedClosure sourceAt plain rfl (by simpa [FullBeam.Src.read] using fnRead) funRead valuesRead
      (reads.trans valuesRead)
  exact ⟨none, .placed site (.indirectCall pair fetched sourceResolves targetResolves .tail calleeEntry)⟩

set_option maxHeartbeats 1600000 in
/-- **C: `call_fun2` (178) on an X register in tail position, at a frame placement.** Before a `return`
(`tail_after > 0`) the lifter closes the row with `TailCallFun` and skips the return; the source
projection folds the pair into one `tailClosure`. The linked terminator is the reference tail
`callClosure` on the same operands. Where the closure goes on each side is the input. -/
theorem closure2_tail_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {tag : beam.BeamArg} {n : U64} {r : U32}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 178#u16)
    (args : ins.args.val = [tag, .Unsigned n, .XReg r]) (byte : n.val ≤ 255)
    (xBank : n.val ≤ site.state.lay.nx.val) (rBank : r.val < site.state.lay.nx.val)
    (sourceAt : source.fetch s.frame.point = some (.tailClosure (.reg r.val)
      ((List.range n.val).map FullBeam.Src.reg)))
    (isTail : ∀ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail →
      0#usize < tail)
    (plain : s.frame.handlers = [])
    {fn : FullVal} (fnRead : s.frame.regs r.val = some fn)
    {values : List FullVal}
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values)
    {entry targetEntry : Point} {passed : List FullVal}
    (sourceResolves : LiftIndirect.Resolution source.tables.exports source.tables.funs values (.closure fn)
      (.enter entry passed))
    (targetResolves : LiftIndirect.Resolution program.tables.exports program.tables.funs values (.closure fn)
      (.enter targetEntry passed))
    (calleeEntry : CalleeEntry core program ⟨entry, fun i => passed[i]?, [], none⟩
      ⟨targetEntry, fun i => passed[i]?, [], none⟩) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have call := fun_call_dispatch found (.inr opcode) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, tailCase⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨bad, _⟩ | ⟨_, argAt, closureArg, closureAt, readRun⟩
  · exact absurd bad (by decide)
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have closureIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok (.XReg r) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (closureAt.symm.trans closureIs)
  obtain ⟨rfl, bound⟩ := LiftB0Test.read_x readRun
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  obtain ⟨tail, tailRun, tailCase⟩ := tailCase
  rcases tailCase with ⟨_, _, blocks, cur, finished, afterEq⟩ | ⟨notPos, _⟩
  swap
  · exact absurd (isTail tail tailRun) notPos
  have terminated : FnLift.terminate site.state (.TailCallFun closure vals) = ok after := by
    unfold ssa.lift.finish_tail_call at finished
    simp only [bind_ok] at finished
    unfold FnLift.terminate
    simp [lift, alloc.vec.Vec.deref_mut, finished, afterEq]
  have fetched := tail_term_fetch site projected unique fits stopAt within dispatch terminated
    (fun ids out run => by simp [ssa.verify.remap_term] at run; exact run.symm)
    (tail := .reference (.control (.callClosure (CoreToFullSsa.operand site.entry.params.val closure)
      (vals.val.map (CoreToFullSsa.operand site.entry.params.val)) .tail)))
    (by simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term])
  have collected := collected_args xArgs
  rw [← castEq] at collected
  have reads := collected_reads collected site.registers byte xBank
  have funRead : (CoreToFullSsa.operand site.entry.params.val closure).read t.frame.regs = some fn := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val closure) = some fn
    rw [← site.registers.1 r.val rBank closure bound]
    exact fnRead
  have pair : LiftIndirect.CallPair source s t values .tail .tail (.closure fn)
      (.callClosure (CoreToFullSsa.operand site.entry.params.val closure)
        (vals.val.map (CoreToFullSsa.operand site.entry.params.val)) .tail) :=
    .foldedClosure sourceAt plain rfl (by simpa [FullBeam.Src.read] using fnRead) funRead valuesRead
      (reads.trans valuesRead)
  exact ⟨none, .placed site (.indirectCall pair fetched sourceResolves targetResolves .tail calleeEntry)⟩

set_option maxHeartbeats 1600000 in
/-- **C: a non-tail `call_fun` (75) of a local closure inside a `try`, at a frame placement.** The
call row carries the handler's exception edge; the linked row is the caught `callClosure`, and the
site is `ContinuingSite.protectedCall` (`ProtectedCallSite.localClosure`). The closure's FunT entry on
each side (`sourceEntryAt`, `targetEntryAt`: item F) and the callee entry are the inputs. -/
theorem closure_call_caught_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {n : U64}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 75#u16)
    (args : ins.args.val = [.Unsigned n]) (byte : n.val ≤ 255)
    (xBank : n.val < site.state.lay.nx.val)
    (sourceAt : source.fetch s.frame.point = some (.reference
      (.callFun (.reg n.val) ((List.range n.val).map FullBeam.Src.reg) (.keep 0))))
    (resumePc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (nonTail : ∀ tail, FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail →
      ¬ 0#usize < tail)
    {handler : Handler} {outer : List Handler} (handlers : s.frame.handlers = handler :: outer)
    (uncaught : s.frame.caught = none)
    (landing : ∀ edge (target : LiftSsaExt.ExceptionTarget),
      LiftSsaExt.exceptionTarget site.fn site.base edge = some target → handler.kind = target.kind)
    {m index : Nat} {captures : List FullVal} {values : List FullVal}
    (fnRead : s.frame.regs n.val = some (.fn (.local m index values.length) captures))
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values)
    {sourcePc targetPc : Nat}
    (sourceEntryAt : source.tables.funs m index = some ⟨sourcePc, ⟨values.length, captures.length⟩⟩)
    (targetEntryAt : program.tables.funs m index = some ⟨targetPc, ⟨values.length, captures.length⟩⟩)
    (calleeEntry : CalleeEntry core program ⟨⟨m, sourcePc⟩, fun i => (values ++ captures)[i]?, [], none⟩
      ⟨⟨m, targetPc⟩, fun i => (values ++ captures)[i]?, [], none⟩) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have call := fun_call_dispatch found (.inl opcode) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, tailCase⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨_, argAt, regRead, rfl⟩ | ⟨bad, _⟩
  swap
  · exact absurd bad (by decide)
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  obtain ⟨tail, tailRun, tailCase⟩ := tailCase
  rcases tailCase with ⟨pos, _⟩ | ⟨_, skipZero, edgeOpt, exceptional, allocated, emitted, clobbered, d, row,
    edgeRun, fresh, rowRun, emit, clobber, width, finish⟩
  · exact absurd pos (nonTail tail tailRun)
  subst skipZero
  have rowEq : row = .CallFun d closure vals edgeOpt := by
    unfold ssa.lift.call_instr at rowRun
    exact (Result.ok_injective rowRun).symm
  subst rowEq
  let run : CallRowEmission site.state after site.lifted.input (.CallFun d closure vals edgeOpt) :=
    ⟨edgeOpt, d, exceptional, allocated, emitted, clobbered, ⟨_, edgeRun⟩, fresh, emit, clobber, width, finish⟩
  have retained := site.lifted.emitsIn_retained site.emission
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  obtain ⟨active, hstack, layout, widthR, ⟨nextRow, nextAt, nextBody⟩, xRegs, yRegs, newer, protection⟩ :=
    run.effects rowsFit valuesFit site.active site.prefixAt
  obtain ⟨next, step, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have kept : nextRow.instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have emittedAt : site.original.instrs.val[site.prefixRow.instrs.val.length]? =
      some (.CallFun d closure vals edgeOpt) := by
    obtain ⟨rest, complete⟩ := kept
    rw [← complete, nextBody]
    simp
  obtain ⟨installed, body, installation, _, lowered, fetched⟩ := installed_closure_call_any site projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits emittedAt
  -- inside a `try` the call carries an exception edge
  obtain ⟨edge, rfl⟩ : ∃ edge, installed = some edge := by
    cases installed with
    | some edge => exact ⟨edge, rfl⟩
    | none =>
      exfalso
      have act := site.handlers.1
      rw [uncaught, handlers] at act
      have empty := protection.mp (installation.mp rfl)
      rw [empty] at act
      cases act
  obtain ⟨target, targetAt, rfl⟩ := lowered_caught_closure_call lowered
  -- the operands read the same values
  have collected := collected_args xArgs
  rw [← castEq] at collected
  have reads := collected_reads collected site.registers byte (by omega)
  have bound := LiftReadPrefix.reg_val_binding regRead
  have nVal : n32.val = n.val := by rw [← castEq]; exact arity_cast byte
  rw [nVal] at bound
  have funRead : (CoreToFullSsa.operand site.entry.params.val closure).read t.frame.regs =
      some (.fn (.local m index values.length) captures) := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val closure) = _
    rw [← site.registers.1 n.val xBank closure bound]
    exact fnRead
  have clear := site.handlers.2.1
  have callSite : ProtectedCallSite source program s t target (values ++ captures) ⟨m, sourcePc⟩ ⟨m, targetPc⟩
      (CoreToFullSsa.slot site.entry.params.val d) none
      [.evFunCall (.local m index values.length) values] [.evFunCall (.local m index values.length) values] :=
    .localClosure m index sourcePc targetPc _ sourceAt fetched valuesRead (reads.trans valuesRead)
      (by simpa [FullBeam.Src.read] using fnRead) funRead sourceEntryAt targetEntryAt
  have resume (value : FullVal) :=
    call_resume site (pre := []) (regs := t.frame.regs) (by simpa using step) emission active hstack layout
      widthR nextAt (by simpa using nextBody) kept xRegs yRegs newer resumePc (by omega) (fun _ _ => rfl) value
  have saved : SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
      (LiftSsaExt.protectedContinuation t target (CoreToFullSsa.slot site.entry.params.val d) none) := by
    refine ⟨CoreToFullSsa.slot site.entry.params.val d, rfl, rfl, rfl, ?_,
      .guarded handler target.handler outer handlers rfl (landing _ _ targetAt) rfl rfl⟩
    intro value
    rw [LiftSsaExt.returnCaller_protected program t _ none fetched clear]
    exact resume value
  exact ⟨none, .protectedCall callSite clear saved calleeEntry⟩

/-- **The `apply` (112) dispatch allocates its result**: the dispatch's values grow by one at least. -/
theorem apply_values_grow {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {ins : beam.BeamInstr} {skip : Usize} {after : FnLift}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 112#u16)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after)) :
    site.state.val_types.val.length + 1 ≤ after.val_types.val.length := by
  obtain ⟨skipZero, call⟩ := LiftB0Funs.apply_or_make_fun_dispatch found (.inl opcode) dispatch
  subst skipZero
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, n1, vals, modV, funV, d, handler, exceptional, allocated, emitted, clobbered,
    argAt, uvalRun, castEq, xArgs, modRun, next1, funRun, edge, fresh, emit, clobber, width, finish⟩ :=
    LiftB0Funs.apply_parts call
  let run : CallRowEmission site.state after site.lifted.input (.CallApply d modV funV vals handler) :=
    ⟨handler, d, exceptional, allocated, emitted, clobbered, ⟨_, edge⟩, fresh, emit, clobber, width, finish⟩
  have retained := site.lifted.emitsIn_retained site.emission
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  exact run.values_grow rowsFit

set_option maxHeartbeats 1600000 in
/-- **PR-D: a non-tail BEAM `apply` (112) outside a `try`, as a step-agreement site**
(`LocalStepSite.applyOp`). The same lift as `apply_call_site`; where the call goes is the one named
row `APPLY-CALLEE-AGREE` in its `apply` form (`ApplyOpCalleeAgree`: the source `apply` emits
`evApply` too). -/
theorem apply_op_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {n : U64}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 112#u16)
    (args : ins.args.val = [.Unsigned n]) (byte : n.val ≤ 255)
    (xBank : n.val + 1 < site.state.lay.nx.val)
    (sourceAt : source.fetch s.frame.point = some (.reference
      (.apply (.reg n.val) (.reg (n.val + 1)) ((List.range n.val).map FullBeam.Src.reg) (.keep 0))))
    (plain : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    {m f : Nat} (mRead : s.frame.regs n.val = some (.atom m)) (fRead : s.frame.regs (n.val + 1) = some (.atom f))
    {values : List FullVal}
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values)
    (agree : StatesAgree core program s t)
    (callee : ∀ (modOp funOp : FullSsa.Operand) (operands : List FullSsa.Operand) (targetMode : CallMode),
      program.fetch t.frame.point = some (.reference (.control (.callApply modOp funOp operands targetMode))) →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      modOp.read t.frame.regs = some (.atom m) → funOp.read t.frame.regs = some (.atom f) →
      ApplyOpCalleeAgree core runtime source program s t m f values) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, call⟩ := LiftB0Funs.apply_or_make_fun_dispatch found (.inl opcode) dispatch
  subst skipZero
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, n1, vals, modV, funV, d, handler, exceptional, allocated, emitted, clobbered,
    argAt, uvalRun, castEq, xArgs, modRun, next1, funRun, edge, fresh, emit, clobber, width, finish⟩ :=
    LiftB0Funs.apply_parts call
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  let run : CallRowEmission site.state after site.lifted.input (.CallApply d modV funV vals handler) :=
    ⟨handler, d, exceptional, allocated, emitted, clobbered, ⟨_, edge⟩, fresh, emit, clobber, width, finish⟩
  have retained := site.lifted.emitsIn_retained site.emission
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  obtain ⟨active, hstack, layout, widthR, ⟨nextRow, nextAt, nextBody⟩, xRegs, yRegs, newer, protection⟩ :=
    run.effects rowsFit valuesFit site.active site.prefixAt
  have handlerNone : handler = none := by
    have act := site.handlers.1
    rw [uncaught, plain] at act
    exact protection.mpr (List.reverse_eq_nil_iff.mp (List.forall₂_nil_left_iff.mp act))
  subst handlerNone
  obtain ⟨next, step, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have kept : nextRow.instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have emittedAt : site.original.instrs.val[site.prefixRow.instrs.val.length]? =
      some (.CallApply d modV funV vals none) := by
    obtain ⟨rest, complete⟩ := kept
    rw [← complete, nextBody]
    simp
  obtain ⟨body, lowered, fetched⟩ := installed_apply_call site projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits emittedAt
  rw [lowered_apply_call lowered] at fetched
  -- the operands read the same values
  have collected := collected_args xArgs
  rw [← castEq] at collected
  have reads := collected_reads collected site.registers byte (by omega)
  have nVal : n32.val = n.val := by rw [← castEq]; exact arity_cast byte
  have n1Val : n1.val = n.val + 1 := by
    have := UScalar.add_equiv n32 1#u32
    rw [next1] at this
    simp at this
    omega
  have modBound := LiftReadPrefix.reg_val_binding modRun
  have funBound := LiftReadPrefix.reg_val_binding funRun
  rw [nVal] at modBound
  rw [n1Val] at funBound
  have modRead' : (CoreToFullSsa.operand site.entry.params.val modV).read t.frame.regs = some (.atom m) := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val modV) = some (.atom m)
    rw [← site.registers.1 n.val (by omega) modV modBound]
    exact mRead
  have funRead' : (CoreToFullSsa.operand site.entry.params.val funV).read t.frame.regs = some (.atom f) := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val funV) = some (.atom f)
    rw [← site.registers.1 (n.val + 1) xBank funV funBound]
    exact fRead
  exact ⟨none, .placed site (.applyOp sourceAt mRead fRead (LiftBranchTrace.Prefix.refl runtime program t) fetched
    valuesRead (reads.trans valuesRead) modRead' funRead' agree
    (callee _ _ _ _ fetched (reads.trans valuesRead) modRead' funRead'))⟩

set_option maxHeartbeats 1600000 in
/-- **PR-D: `apply_last` (113) as a step-agreement site** (`LocalStepSite.applyOp`), the tail form of
`apply_op_site`. -/
theorem apply_last_op_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {n frameSize : U64}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 113#u16)
    (args : ins.args.val = [.Unsigned n, .Unsigned frameSize]) (byte : n.val ≤ 255)
    (xBank : n.val + 1 < site.state.lay.nx.val)
    (sourceAt : source.fetch s.frame.point = some (.reference
      (.apply (.reg n.val) (.reg (n.val + 1)) ((List.range n.val).map FullBeam.Src.reg) .tail)))
    {m f : Nat} (mRead : s.frame.regs n.val = some (.atom m)) (fRead : s.frame.regs (n.val + 1) = some (.atom f))
    {values : List FullVal}
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values)
    (agree : StatesAgree core program s t)
    (callee : ∀ (modOp funOp : FullSsa.Operand) (operands : List FullSsa.Operand) (targetMode : CallMode),
      program.fetch t.frame.point = some (.reference (.control (.callApply modOp funOp operands targetMode))) →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      modOp.read t.frame.regs = some (.atom m) → funOp.read t.frame.regs = some (.atom f) →
      ApplyOpCalleeAgree core runtime source program s t m f values) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, call⟩ := LiftB0Funs.apply_or_make_fun_dispatch found (.inr (.inl opcode)) dispatch
  rw [opcode] at call
  obtain ⟨arityArg, i, n32, n1, vals, modV, funV, argAt, uvalRun, castEq, xArgs, modRun, next1, funRun,
    terminated⟩ := LiftB0Funs.apply_last_parts call
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  have fetched := tail_term_fetch site projected unique fits stopAt within dispatch terminated
    (fun ids out run => by simp [ssa.verify.remap_term] at run; exact run.symm)
    (tail := .reference (.control (.callApply (CoreToFullSsa.operand site.entry.params.val modV)
      (CoreToFullSsa.operand site.entry.params.val funV)
      (vals.val.map (CoreToFullSsa.operand site.entry.params.val)) .tail)))
    (by simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term])
  -- the operands read the same values
  have collected := collected_args xArgs
  rw [← castEq] at collected
  have reads := collected_reads collected site.registers byte (by omega)
  have nVal : n32.val = n.val := by rw [← castEq]; exact arity_cast byte
  have n1Val : n1.val = n.val + 1 := by
    have := UScalar.add_equiv n32 1#u32
    rw [next1] at this
    simp at this
    omega
  have modBound := LiftReadPrefix.reg_val_binding modRun
  have funBound := LiftReadPrefix.reg_val_binding funRun
  rw [nVal] at modBound
  rw [n1Val] at funBound
  have modRead' : (CoreToFullSsa.operand site.entry.params.val modV).read t.frame.regs = some (.atom m) := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val modV) = some (.atom m)
    rw [← site.registers.1 n.val (by omega) modV modBound]
    exact mRead
  have funRead' : (CoreToFullSsa.operand site.entry.params.val funV).read t.frame.regs = some (.atom f) := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val funV) = some (.atom f)
    rw [← site.registers.1 (n.val + 1) xBank funV funBound]
    exact fRead
  exact ⟨none, .placed site (.applyOp sourceAt mRead fRead (LiftBranchTrace.Prefix.refl runtime program t) fetched
    valuesRead (reads.trans valuesRead) modRead' funRead' agree
    (callee _ _ _ _ fetched (reads.trans valuesRead) modRead' funRead'))⟩

end BeamcProofs.Top.LiftB0FunCalls
