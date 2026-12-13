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
theorem fetch_edge_instruction {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame}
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


/-- Any instruction at a placement (with or without an edge): compaction remaps only its edge, and the
installed row is fetched at the emission prefix plus the reduction header. -/
theorem fetch_placed_instruction {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {instruction : ssa.SsaInstr} {i : Nat}
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length + i]? = some instruction) :
    ∃ (ids : alloc.vec.Vec U32) (updated : ssa.SsaInstr) (body : LiftSsaExt.Block),
      ssa.verify.set_instr_edge instruction (alloc.vec.Vec.deref ids) = ok updated ∧
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        updated (CoreToFullSsa.programLink core) = some body ∧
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
  refine ⟨ids, updated, body, operation, translated, ?_⟩
  rw [site.targetPc]
  simpa only [Nat.add_assoc] using fetched


open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- A `CheckTimeout` primitive (any failure edge) lowers to an extended primitive row or a caught one. -/
theorem check_lowered {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {args : alloc.vec.Vec ssa.ValId}
    {tv : ssa.ValId} {fail : Option ssa.BlockId} {body : LiftSsaExt.Block}
    (single : args.val = [tv])
    (lowered : program.lowerInstr names f base entry (.Prim (alloc.vec.Vec.new ssa.ValId) .CheckTimeout args fail) link =
      some body) :
    (∃ failure, body = .primitive .checkTimeout [CoreToFullSsa.operand entry tv] [] failure) ∨
      ∃ handler, body = .caughtPrimitive .checkTimeout [CoreToFullSsa.operand entry tv] [] handler := by
  cases program with
  | reference =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr,
      CoreToFullSsa.prim, LiftSsaExt.prim, primitiveBlock, single] at lowered
    split at lowered
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp lowered
      exact .inr ⟨_, (Option.some.inj h).symm⟩
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp lowered
      exact .inl ⟨_, (Option.some.inj h).symm⟩

open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- A `CheckTimeout` without a failure edge lowers to the plain extended primitive row. -/
theorem check_lowered_none {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {args : alloc.vec.Vec ssa.ValId}
    {tv : ssa.ValId} {body : LiftSsaExt.Block} (single : args.val = [tv])
    (lowered : program.lowerInstr names f base entry (.Prim (alloc.vec.Vec.new ssa.ValId) .CheckTimeout args none) link =
      some body) :
    body = .primitive .checkTimeout [CoreToFullSsa.operand entry tv] [] none := by
  cases program with
  | reference =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr,
      CoreToFullSsa.prim, LiftSsaExt.prim, primitiveBlock, single, CoreToFullSsa.Internal.continuation,
      LiftSsaExt.rawFailure] at lowered
    first | exact lowered.symm | exact lowered

open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- A `CheckTimeout` whose failure edge reaches a handler lowers to the caught primitive row. -/
theorem check_lowered_caught {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {args : alloc.vec.Vec ssa.ValId}
    {tv : ssa.ValId} {edge : ssa.BlockId} {handler : LiftSsaExt.ExceptionTarget} {body : LiftSsaExt.Block}
    (single : args.val = [tv])
    (lowered : program.lowerInstr names f base entry (.Prim (alloc.vec.Vec.new ssa.ValId) .CheckTimeout args (some edge))
      link = some body)
    (target : LiftSsaExt.exceptionTarget f base edge = some handler) :
    body = .caughtPrimitive .checkTimeout [CoreToFullSsa.operand entry tv] [] handler := by
  cases program with
  | reference =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr,
      CoreToFullSsa.prim, LiftSsaExt.prim, primitiveBlock, single, LiftSsaExt.rawFailure, target] at lowered
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp lowered
    exact (Option.some.inj h).symm

/-- A timed `RecvWait` lowers to the fused `recvWait` row on its operand. -/
theorem timed_wait_lowered {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {tv : ssa.ValId} {c : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr names f base entry (.RecvWait (some tv) (some c)) link = some body) :
    ∃ timedOut, body = .recvWait (CoreToFullSsa.operand entry tv) timedOut := by
  cases program with
  | reference =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr] at lowered
  | extended =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr] at lowered
    cases h : CoreToFullSsa.edge f base entry c [] with
    | none => simp [h] at lowered
    | some e =>
      simp [h] at lowered
      exact ⟨_, lowered.symm⟩

open BeamcProofs.Sim.BeamToSsa.LiftLiteral (MessageOpcode messageOpcode)
open private prefix_get from BeamcProofs.Sim.BeamToSsa.LiftRecvSites in
open private message_dispatch_parts lowerTimedWait jumpToLabel from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg in
open private terminate_fields from BeamcProofs.Sim.BeamToSsa.LiftLiteral in
open private new_block_row from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites in
/-- **The target of `wait_timeout` (26).** After the operand read (a silent prefix), the linked
program has the `CheckTimeout` row, the fused `recvWait` row on the same operand, and the `goto`;
the row is closed mid-block (`closed_row_final`, the cursor on the timeout block). -/
theorem wait_timeout_target {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = messageOpcode .timedWait)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : ReadInputs site after)
    {timeoutArg : beam.BeamArg} (argAt : ins.args.val[1]? = some timeoutArg)
    {src : FullBeam.Src} (decoded : site.context.src timeoutArg = some src)
    {x : FullVal} (value : src.read s.frame.regs = some x)
    (caughtKind : ∀ (handler : Handler) (outer : List Handler), s.frame.handlers = handler :: outer →
      ∀ (k : Nat) (dsts : alloc.vec.Vec ssa.ValId) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
        (edge : ssa.BlockId),
        site.row.instrs.val[site.offset + k]? = some (.Prim dsts op args (some edge)) →
        (∃ r, after.blocks.val[site.current.val]? = some r ∧
          site.prefixRow.instrs.val.length + k < r.instrs.val.length) →
        ∃ target, LiftSsaExt.exceptionTarget site.fn site.base edge = some target ∧ handler.kind = target.kind) :
    ∃ (ready : State World) (events : Trace) (op : FullSsa.Operand) (check : LiftSsaExt.Block)
      (timedOut : Nat) (edge : FullSsa.Edge),
      LiftBranchTrace.Prefix runtime program t ready events ∧
      op.read ready.frame.regs = some x ∧
      program.fetch ready.frame.point = some check ∧
      ((∃ failure, check = .primitive .checkTimeout [op] [] failure) ∨
        ∃ handler, check = .caughtPrimitive .checkTimeout [op] [] handler) ∧
      program.fetch ready.advance.frame.point = some (.recvWait op timedOut) ∧
      program.fetch ready.advance.advance.frame.point =
        some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) ∧
      (s.frame.handlers = [] → s.frame.caught = none → check = .primitive .checkTimeout [op] [] none) ∧
      (∀ handler outer, s.frame.handlers = handler :: outer →
        ∃ target, check = .caughtPrimitive .checkTimeout [op] [] target ∧ handler.kind = target.kind) := by
  have dispatch0 := dispatch
  obtain ⟨body, rfl⟩ := message_dispatch_parts (kind := .timedWait) bytecode opcode dispatch
  replace body : lowerTimedWait site.state site.lifted.input ins.args.deref site.bytecode = ok (.Ok (), after) := body
  unfold lowerTimedWait at body
  obtain ⟨arg1, idx1, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  have argEq : arg1 = timeoutArg := by
    obtain ⟨hi, hx⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ idx1
    have h2 : ins.args.deref.val[1]? = some timeoutArg := by
      simpa [BeamcProofs.Ssa.deref_val] using argAt
    have h3 := List.getElem?_eq_getElem hi
    simp only [show (1#usize : Usize).val = 1 from rfl] at h3 hx
    rw [h3] at h2
    rw [hx]
    exact Option.some.inj h2
  subst argEq
  obtain ⟨tv, readState, readRun, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨edgeOpt, edgeState, edgeRun, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨argsSlice, sliced, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨validated, checkRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨⟨cont, allocated⟩, allocRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  simp only [ssa.lift.receive_wait_instr, bind_ok] at body
  obtain ⟨emitted, emitRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨_, _, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨label, _, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  unfold jumpToLabel at body
  obtain ⟨⟨tgt, targs⟩, ready2, targeted, body⟩ := LiftLiteral.lift_continue_success body
  unfold LiftLiteral.checkedStep at targeted
  obtain ⟨_, _, targeted⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp targeted
  obtain ⟨-, hready2⟩ := Prod.mk.inj (Result.ok_injective targeted)
  obtain ⟨closed, closeRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  simp only at body
  obtain ⟨-, hafter⟩ := Prod.mk.inj (Result.ok_injective body)
  rw [← hready2] at closeRun
  have argsVal : (alloc.slice.Slice.into_vec argsSlice).val = [tv] := by
    simp only [lift, Std.Array.to_slice, ok.injEq] at sliced
    subst sliced
    rfl
  -- the rows: read, exception edge, check, fresh timeout block, wait, goto
  have readMono := BeamcProofs.Top.LiftReadPrefix.read_mono readRun site.active
  obtain ⟨readRegs, readLay, readCur, readBend, readHstack, readLitBase⟩ := readMono.fields
  obtain ⟨readRow, readAt, prefixToRead⟩ := readMono.row site.prefixRow site.prefixAt
  have readActive : readState.cur = some site.current := readCur.trans site.active
  obtain ⟨edgeShape, edgeTypes, _, edgeRows, edgeLen, edgeNone⟩ := exc_edge_grows edgeRun
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  simp only [FnLift.prim0, ssa.lift.effect_primitive, bind_ok] at checkRun
  obtain ⟨checkShape, checkBlocks⟩ := LiftLiteral.emit_fields checkRun
  have edgeActive : edgeState.cur = some site.current := by rw [edgeShape]; exact readActive
  rw [edgeActive] at checkBlocks
  obtain ⟨edgeRow, instrs1, edgeAt, updated1, appended1⟩ := checkBlocks
  have validatedActive : validated.cur = some site.current := by rw [checkShape]; exact edgeActive
  -- every intermediate state is below the final emitted rows
  have afterLen : after.blocks.val.length ≤ site.lifted.emitted.blocks.val.length := by
    obtain ⟨_, _, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch0
    exact (site.lifted.emitsIn_retained emission).length_le
  obtain ⟨allocShape, freshRow, allocBlocks⟩ : allocated = { validated with blocks := allocated.blocks } ∧
      ∃ row, allocated.blocks.val = validated.blocks.val ++ [row] := by
    unfold FnLift.new_block at allocRun
    simp only [lift, bind_ok] at allocRun
    obtain ⟨blocks, pushed, allocRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp allocRun
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective allocRun)
    exact ⟨rfl, _, BeamcProofs.Ssa.push_ok _ _ _ pushed⟩
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields emitRun
  have allocActive : allocated.cur = some site.current := by rw [allocShape]; exact validatedActive
  rw [allocActive] at emittedBlocks
  obtain ⟨allocRow, instrs2, allocAt, updated2, appended2⟩ := emittedBlocks
  have emittedActive : emitted.cur = some site.current := by rw [emittedShape]; exact allocActive
  have validatedInside : site.current.val < validated.blocks.val.length := by
    rw [updated1, List.length_set]; exact (List.getElem?_eq_some_iff.mp edgeAt).1
  have emittedInside : site.current.val < emitted.blocks.val.length := by
    rw [updated2, List.length_set, allocBlocks, List.length_append]; omega
  obtain ⟨closedShape, closedBlocks⟩ := terminate_fields emittedActive emittedInside closeRun
  have afterBlocks : after.blocks = closed.blocks := by rw [← hafter]
  have afterCur : after.cur = some cont := by rw [← hafter]
  have lengths : validated.blocks.val.length + 1 = after.blocks.val.length := by
    rw [afterBlocks, closedBlocks, List.length_set, updated2, List.length_set, allocBlocks, List.length_append,
      List.length_singleton]
  have validatedFits : validated.blocks.val.length < 2 ^ 32 := by omega
  have contVal : cont.val = validated.blocks.val.length := by
    unfold FnLift.new_block at allocRun
    simp only [lift, bind_ok] at allocRun
    obtain ⟨blocks, pushed, allocRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp allocRun
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective allocRun)
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt validatedFits
  -- the rows at the current position
  have readFits : readState.blocks.val.length < 2 ^ 32 := by
    have := edgeLen
    rw [show validated.blocks.val.length = edgeState.blocks.val.length by rw [updated1, List.length_set]] at lengths
    omega
  have edgeRead := edgeRows readFits _ _ readAt
  rw [edgeAt] at edgeRead
  obtain rfl := Option.some.inj edgeRead
  have validatedRow : validated.blocks.val[site.current.val]? = some { edgeRow with instrs := instrs1 } := by
    rw [updated1]; simp [(List.getElem?_eq_some_iff.mp edgeAt).1]
  have allocRow' : allocated.blocks.val[site.current.val]? = some { edgeRow with instrs := instrs1 } := by
    rw [allocBlocks, List.getElem?_append_left validatedInside]; exact validatedRow
  rw [allocRow'] at allocAt
  obtain rfl := Option.some.inj allocAt
  have emittedElem : emitted.blocks.val[site.current.val]'emittedInside =
      { { edgeRow with instrs := instrs1 } with instrs := instrs2 } := by
    have h : emitted.blocks.val[site.current.val]? = some { { edgeRow with instrs := instrs1 } with instrs := instrs2 } := by
      rw [updated2]; simp [(List.getElem?_eq_some_iff.mp allocRow').1]
    rw [List.getElem?_eq_getElem emittedInside] at h
    exact Option.some.inj h
  have afterRow : after.blocks.val[site.current.val]? =
      some { { { edgeRow with instrs := instrs1 } with instrs := instrs2 } with term := .Jump tgt targs } := by
    rw [afterBlocks, closedBlocks, List.getElem?_set_self emittedInside, emittedElem]
  have movedOff : after.cur ≠ some site.current := by
    rw [afterCur]
    intro same
    have := congrArg (fun x : Option U32 => x.map (·.val)) same
    simp only [Option.map_some] at this
    have eq := Option.some.inj this
    omega
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch0
    movedOff (List.getElem?_eq_some_iff.mp afterRow).1 bounded
  rw [afterRow, site.originalAt] at final
  have originalEq := Option.some.inj final
  have originalInstrs : site.original.instrs.val = edgeRow.instrs.val ++
      [.Prim (alloc.vec.Vec.new ssa.ValId) .CheckTimeout (alloc.slice.Slice.into_vec argsSlice) edgeOpt,
       .RecvWait (some tv) (some cont)] := by
    rw [originalEq]
    simp [appended2, appended1]
  -- the operand read on the target
  have afterTypes : after.val_types = edgeState.val_types := by
    rw [← hafter]
    show closed.val_types = _
    rw [closedShape]
    show emitted.val_types = _
    rw [emittedShape]
    show allocated.val_types = _
    rw [allocShape]
    show validated.val_types = _
    rw [checkShape]
  have afterLits : after.new_lits = readState.new_lits := by
    rw [← hafter]
    show closed.new_lits = _
    rw [closedShape]
    show emitted.new_lits = _
    rw [emittedShape]
    show allocated.new_lits = _
    rw [allocShape]
    show validated.new_lits = _
    rw [checkShape, edgeShape]
  have readTypes : readState.val_types.val <+: after.val_types.val := by rw [afterTypes]; exact edgeTypes
  have later : edgeRow.instrs.val <+: site.original.instrs.val := by
    rw [originalInstrs]; exact ⟨_, rfl⟩
  obtain ⟨ready, events, prefixRun, done, operandRead⟩ :=
    BeamcProofs.Top.LiftReadPrefix.read_prefix (runtime := runtime) site projected unique fits readRun decoded value
      (reads.inRange ins _ bytecode (List.mem_of_getElem? argAt)) reads.below reads.linked
      (by rw [← afterLits]; exact reads.lits) readAt later
      (fun id ty typed => reads.types id ty (prefix_get readTypes typed)) reads.leaves reads.encodings reads.litsFit
      (by have := readTypes.length_le; have := reads.valuesFit; omega)
  have longer := done.grows.length_le
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  -- the check row
  have checkAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (edgeRow.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim (alloc.vec.Vec.new ssa.ValId) .CheckTimeout (alloc.slice.Slice.into_vec argsSlice) edgeOpt) := by
    rw [Nat.add_sub_cancel' longer, originalInstrs]
    simp
  obtain ⟨_, checkInstr, checkBody, checkEdge, checkLowered, checkFetched⟩ :=
    fetch_placed_instruction site projected located fits checkAt
  obtain ⟨fail', rfl⟩ : ∃ fail', checkInstr =
      .Prim (alloc.vec.Vec.new ssa.ValId) .CheckTimeout (alloc.slice.Slice.into_vec argsSlice) fail' := by
    cases edgeOpt with
    | none => exact ⟨none, (Result.ok_injective checkEdge).symm⟩
    | some e =>
      simp only [ssa.verify.set_instr_edge, lift, bind_ok] at checkEdge
      obtain ⟨n, _, finished⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp checkEdge
      exact ⟨some n, (Result.ok_injective finished).symm⟩
  have checkShapeBody := check_lowered argsVal checkLowered
  -- the wait row
  have waitAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      ((edgeRow.instrs.val.length - site.prefixRow.instrs.val.length) + 1)]? =
      some (.RecvWait (some tv) (some cont)) := by
    rw [← Nat.add_assoc, Nat.add_sub_cancel' longer, originalInstrs]
    simp
  obtain ⟨_, waitInstr, waitBody, waitEdge, waitLowered, waitFetched⟩ :=
    fetch_placed_instruction site projected located fits waitAt
  obtain ⟨c', rfl⟩ : ∃ c', waitInstr = .RecvWait (some tv) (some c') := by
    simp only [ssa.verify.set_instr_edge, lift, bind_ok] at waitEdge
    obtain ⟨n, _, finished⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp waitEdge
    exact ⟨n, (Result.ok_injective finished).symm⟩
  obtain ⟨timedOut, rfl⟩ := timed_wait_lowered waitLowered
  -- the goto
  obtain ⟨visited, _, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, row, header, _, rank, remapped, rowAt, _, _, rowTerm, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside0 := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have rowEq : row = site.row := by
    rw [denseEq, site.rowAt] at rowAt
    exact (Option.some.inj rowAt).symm
  subst rowEq
  have movedTerm := remapped.2.2.2
  rw [originalEq] at movedTerm
  obtain ⟨newId, _, newTerm⟩ := LiftEdges.remap_jump movedTerm
  obtain ⟨entry, tail, _, translated, gotoFetched, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val _ site.rowAt
  rw [rowTerm, newTerm] at translated
  obtain ⟨edge, rfl⟩ := termBlock_jump translated
  have originalWidth : site.original.instrs.val.length = edgeRow.instrs.val.length + 2 := by
    rw [originalInstrs]; simp
  have lower := site.widthLower
  have readyPc : ready.frame.point = { t.frame.point with pc := t.frame.point.pc +
      (edgeRow.instrs.val.length - site.prefixRow.instrs.val.length) } := done.point
  have unprotected : s.frame.handlers = [] → s.frame.caught = none →
      checkBody = .primitive .checkTimeout [CoreToFullSsa.operand site.entry.params.val tv] [] none := by
    intro clear uncaught
    have empty := hstack_empty_of_clear site.handlers clear uncaught
    have noEdge : edgeOpt = none := edgeNone.mpr (by rw [readHstack]; exact empty)
    subst noEdge
    have failNone : fail' = none := by
      have := Result.ok_injective checkEdge
      cases this; rfl
    subst failNone
    exact check_lowered_none argsVal checkLowered
  have protectedCase : ∀ handler outer, s.frame.handlers = handler :: outer →
      ∃ target, checkBody = .caughtPrimitive .checkTimeout [CoreToFullSsa.operand site.entry.params.val tv] [] target ∧
        handler.kind = target.kind := by
    intro handler outer hs
    cases edgeOpt with
    | none =>
      exfalso
      have empty : site.state.hstack.val = [] := by rw [← readHstack]; exact edgeNone.mp rfl
      have paired := site.handlers.1
      rw [hs, empty] at paired
      simp at paired
    | some e =>
      obtain ⟨installed, body', rowAt, lowered', fetched'⟩ := fetch_edge_instruction site projected located fits checkAt
      rw [checkFetched] at fetched'
      obtain rfl := Option.some.inj fetched'
      obtain ⟨target, targetAt, kindEq⟩ := caughtKind handler outer hs _ _ _ _ _ rowAt
        ⟨_, afterRow, by simp [appended2, appended1]; omega⟩
      exact ⟨target, check_lowered_caught argsVal lowered' targetAt, kindEq⟩
  refine ⟨ready, events, CoreToFullSsa.operand site.entry.params.val tv, checkBody, timedOut, edge, prefixRun,
    operandRead, ?_, checkShapeBody, ?_, ?_, unprotected, protectedCase⟩
  · rw [readyPc]; exact checkFetched
  · rw [show ready.advance.frame.point = { t.frame.point with pc := t.frame.point.pc +
      ((edgeRow.instrs.val.length - site.prefixRow.instrs.val.length) + 1) } by
        simp [State.advance, State.atPc, readyPc, Nat.add_assoc]]
    exact waitFetched
  · have position : t.frame.point.pc + ((edgeRow.instrs.val.length - site.prefixRow.instrs.val.length) + 2) =
        CoreToFullSsa.blockPc site.fn site.base site.dense.val + site.row.instrs.val.length := by
      rw [site.targetPc, site.offsetEq]
      simp only
      omega
    rw [show ready.advance.advance.frame.point = ⟨site.fn.mod_atom.val,
        CoreToFullSsa.blockPc site.fn site.base site.dense.val + site.row.instrs.val.length⟩ by
      rw [← position]
      simp [State.advance, State.atPc, readyPc, Nat.add_assoc, site.targetPc]]
    exact gotoFetched

open private execPrimitive from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- A passing `CheckTimeout` row (either form) advances with the registers kept. -/
theorem check_step {runtime : Runtime World} {program : LiftSsaExt.Program} {r : State World}
    {op : FullSsa.Operand} {check : LiftSsaExt.Block} {x : FullVal}
    (fetched : program.fetch r.frame.point = some check)
    (shape : (∃ failure, check = .primitive .checkTimeout [op] [] failure) ∨
      ∃ handler, check = .caughtPrimitive .checkTimeout [op] [] handler)
    (read : op.read r.frame.regs = some x) (valid : (timeoutValue runtime x).isSome) :
    LiftSsaExt.step runtime program r = .next [] (r.advance.withRegs r.frame.regs) := by
  rw [LiftSsaExt.step_of_fetch runtime program r fetched]
  rcases shape with ⟨failure, rfl⟩ | ⟨handler, rfl⟩ <;>
    simp [LiftSsaExt.exec, execPrimitive, read, LiftSsaExt.Primitive.eval, valid, FullSsa.bindResults] <;> rfl

/-- **`wait_timeout` (26) with a valid timeout at a placed pair.** The operand read and the passing
`CheckTimeout` row are the silent prefix; then the fused wait (`wait_step_simulate`). The resume
landing and the timeout block are the named single-edge premises `landing` / `expiry`. -/
theorem wait_timeout_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t s' : State World} {tr : Trace} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = messageOpcode .timedWait)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : ReadInputs site after)
    {timeoutArg : beam.BeamArg} (argAt : ins.args.val[1]? = some timeoutArg)
    {src : FullBeam.Src} (decoded : site.context.src timeoutArg = some src)
    {x : FullVal} (value : src.read s.frame.regs = some x) (valid : (timeoutValue runtime x).isSome)
    (caughtKind : ∀ (handler : Handler) (outer : List Handler), s.frame.handlers = handler :: outer →
      ∀ (k : Nat) (dsts : alloc.vec.Vec ssa.ValId) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
        (edge : ssa.BlockId),
        site.row.instrs.val[site.offset + k]? = some (.Prim dsts op args (some edge)) →
        (∃ r, after.blocks.val[site.current.val]? = some r ∧
          site.prefixRow.instrs.val.length + k < r.instrs.val.length) →
        ∃ target, LiftSsaExt.exceptionTarget site.fn site.base edge = some target ∧ handler.kind = target.kind)
    {resume : Nat} (sourceAt : source.fetch s.frame.point = some (.reference (.waitTimeout resume src)))
    (landing : ∀ (r : State World) (ev : Trace) (edge : FullSsa.Edge), LiftBranchTrace.Prefix runtime program t r ev →
      program.fetch r.advance.frame.point = some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) →
      ∃ writes landing count,
        edge.arguments.mapM (fun (slot, v) => (v.read r.frame.regs).map (slot, ·)) = some writes ∧
        LandingPrefixAt program ((r.withRegs (writes.foldl (fun rs (slot, v) => rs.write slot v)
          r.frame.regs)).atPc edge.target).frame landing count ∧
        (FrameSite core (s.atPc resume).frame landing ∨ PendingBlockLabel core (s.atPc resume).frame landing))
    (expiry : ∀ (r : State World) (ev : Trace) (op : FullSsa.Operand) (target : Nat),
      LiftBranchTrace.Prefix runtime program t r ev → program.fetch r.frame.point = some (.recvWait op target) →
      FrameSite core s.advance.frame (r.advance.atPc target).frame)
    (agreement : StatesAgree core program s t)
    (step : LiftGuard.sourceStep runtime source s = .next tr s') :
    ∃ raw t', ObservedSteps core runtime source program s t tr raw s' t' ∧
      LocalSpan source (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' := by
  obtain ⟨ready, events, op, check, timedOut, edge, prefixRun, read, checkAt, shape, waitAt, gotoAt, -, -⟩ :=
    wait_timeout_target (runtime := runtime) site projected unique fits bytecode opcode dispatch stopAt within reads
      argAt decoded value caughtKind
  let waiting := ready.advance.withRegs ready.frame.regs
  have checked : LiftBranchTrace.Prefix runtime program ready waiting [] :=
    ⟨.next (check_step checkAt shape read valid) (.refl _), rfl, rfl,
      by change ready.process = { ready.process with reds := ready.process.reds }; cases ready.process; rfl, rfl, rfl⟩
  have setup := prefixRun.append checked
  have waitAt' : program.fetch waiting.frame.point = some (.recvWait op timedOut) := waitAt
  have gotoAt' : program.fetch waiting.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) := gotoAt
  obtain ⟨writes, finish, count, arguments, path, destination⟩ := landing waiting _ edge setup gotoAt'
  exact wait_step_simulate (timedOut := some timedOut) (.inr ⟨src, sourceAt, value⟩) valid setup waitAt'
    (.inl ⟨op, timedOut, rfl, read, rfl⟩) gotoAt' arguments path destination
    (fun target linked => by
      cases linked
      exact expiry waiting _ op timedOut setup waitAt') agreement step

/-- **`wait_timeout` (26) with an invalid timeout at a placed pair.** The source raises
`{timeout_value, Value}` (`RaiseSource.waitTimeout`); the target reads the operand (a silent
prefix) and its `CheckTimeout` row raises the same exception, unprotected or along the exception
edge to the active handler. -/
theorem wait_timeout_invalid_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = messageOpcode .timedWait)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : ReadInputs site after)
    {timeoutArg : beam.BeamArg} (argAt : ins.args.val[1]? = some timeoutArg)
    {src : FullBeam.Src} (decoded : site.context.src timeoutArg = some src)
    {x : FullVal} (value : src.read s.frame.regs = some x) (invalid : timeoutValue runtime x = none)
    (uncaught : s.frame.caught = none)
    (caughtKind : ∀ (handler : Handler) (outer : List Handler), s.frame.handlers = handler :: outer →
      ∀ (k : Nat) (dsts : alloc.vec.Vec ssa.ValId) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
        (edge : ssa.BlockId),
        site.row.instrs.val[site.offset + k]? = some (.Prim dsts op args (some edge)) →
        (∃ r, after.blocks.val[site.current.val]? = some r ∧
          site.prefixRow.instrs.val.length + k < r.instrs.val.length) →
        ∃ target, LiftSsaExt.exceptionTarget site.fn site.base edge = some target ∧ handler.kind = target.kind)
    {resume : Nat} (sourceAt : source.fetch s.frame.point = some (.reference (.waitTimeout resume src))) :
    ContinuingSite runtime source program core s t := by
  obtain ⟨ready, events, op, check, timedOut, edge, prefixRun, read, checkAt, _, _, _, unprotected, protectedCase⟩ :=
    wait_timeout_target (runtime := runtime) site projected unique fits bytecode opcode dispatch stopAt within reads
      argAt decoded value caughtKind
  have reads1 : [op].mapM (FullSsa.Operand.read ready.frame.regs) = some [x] := by simp [read]
  have failed : LiftSsaExt.Primitive.eval runtime ready.currentModule ready.process .checkTimeout [x] =
      .failed ⟨.error, .tuple [.atom runtime.timeoutValueAtom, x], .nil⟩ ready.process [] := by
    simp [LiftSsaExt.Primitive.eval, invalid]
  refine .raiseSite (.waitTimeout sourceAt value invalid) ?_
  cases hs : s.frame.handlers with
  | nil =>
    have shape := unprotected hs uncaught
    subst shape
    exact .saved prefixRun hs site.handlers.2.1 (.primitive checkAt (.extended _ _ _ _) reads1 failed)
  | cons handler outer =>
    obtain ⟨target, rfl, kindEq⟩ := protectedCase handler outer hs
    exact .current prefixRun hs site.handlers.2.1 (.caught checkAt reads1 failed) kindEq

end BeamcProofs.Sim.BeamToSsa.LiftRecv
