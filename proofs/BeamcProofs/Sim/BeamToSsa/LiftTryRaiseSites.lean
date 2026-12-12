import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftReadPrefix
import BeamcProofs.Sim.BeamToSsa.LiftBranchSites
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows
import BeamcProofs.Sim.BeamToSsa.LiftLinkedSites
import BeamcProofs.Lift.AtomTable

/-! Raising members of the `try` family at a placed pair (G4 `try`, `raises`).

The production lifter emits the reason of a fixed raise (`badmatch`, `if_end`, `case_end`,
`try_case_end`, `badrecord`; `LiftBranchSites.production_fixed_raise_paths`) into the active row and
then closes the row with a `Raise` terminator (no handler) or a caught `Raise` primitive (inside a
handler). On the linked target the reads run silently (`LiftReadPrefix.read_prefix`), the tuple row
builds the reason, and the terminator throws it (`RaiseTarget`). -/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.BeamToSsa.LiftTryRaise

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open LiftMixed LiftBranchTrace
open BeamcProofs.Top.LiftReadPrefix (ReadDone)
open private terminate_fields from BeamcProofs.Sim.BeamToSsa.LiftLiteral

variable {World : Type}

/-- A placed row closed by a `Raise` terminator throws from the end of its linked block. -/
theorem placement_raise_terminal {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {tag : U64} {reason : ssa.ValId} {cls : ExcClass}
    (term : site.original.term = .Raise tag reason) (kind : LiftSsaExt.exceptionClass tag = some cls) :
    program.fetch ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base site.dense.val +
      site.row.instrs.val.length⟩ =
      some (.reference (.control (.throwException cls (CoreToFullSsa.operand site.entry.params.val reason)
        (.constant .nil)))) := by
  obtain ⟨visited, _, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, _, _, rank, remapped, row, _, _, finalTerm, _⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  subst finalEq
  have same : ∀ ids, ssa.verify.remap_term site.original.term ids = ok site.original.term := by
    intro ids
    rw [term]
    rfl
  have unchanged := Result.ok_injective (remapped.2.2.2.symm.trans (same _))
  have rowTerm : site.row.term = .Raise tag reason := by rw [finalTerm, unchanged, term]
  obtain ⟨entry, tail, entryAt, translated, fetched, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed
      (LiftSsaExt.module_function_at_of_callee unique site.linked) site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  rw [rowTerm] at translated
  simp [LiftSsaExt.termBlock, LiftSsaExt.term, kind] at translated
  subst translated
  exact fetched

/-- **An uncaught tagged fixed raise on the target.** After the reads (`reads`, `done`: the value
and the tag atom), the tuple row builds the reason and the closed row throws it. -/
theorem tagged_raise_uncaught {runtime : Runtime World} {core : ssa.SsaProgram} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {atomState : FnLift} {row : ssa.SsaBlock} {u : State World} {events : Trace}
    (reads : Prefix runtime program t u events) (done : ReadDone site atomState row u)
    {atom value : ssa.ValId} {a x : FullVal}
    (atomRead : (CoreToFullSsa.operand site.entry.params.val atom).read u.frame.regs = some a)
    (valueRead : (CoreToFullSsa.operand site.entry.params.val value).read u.frame.regs = some x)
    {reason : ssa.ValId} {allocated ready : FnLift}
    (fresh : FnLift.new_val atomState .Term = ok (reason, allocated))
    (bundled : FnLift.emit allocated (.MakeTuple reason
      (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [atom, value]))) false) = ok ready)
    (closes : FnLift.terminate ready (.Raise abi.EXC_ERROR reason) = ok after)
    (valuesFit : atomState.val_types.val.length < 2 ^ 32)
    (sourceClear : s.frame.handlers = []) :
    RaiseTarget runtime program s t ⟨.error, .tuple [a, x], .nil⟩ := by
  have active : atomState.cur = some site.current := by rw [done.frame.1]; exact site.active
  obtain ⟨allocatedEq, _, _⟩ := BeamcProofs.Top.LiftReadPrefix.new_val_shape fresh valuesFit
  have allocatedActive : allocated.cur = some site.current := by rw [allocatedEq]; exact active
  have allocatedRow : allocated.blocks.val[site.current.val]? = some row := by
    rw [allocatedEq]; exact done.rowAt
  obtain ⟨readyEq, readyBlocks⟩ := LiftLiteral.emit_fields bundled
  rw [allocatedActive] at readyBlocks
  obtain ⟨original, instrs, found, updated, appended⟩ := readyBlocks
  rw [allocatedRow] at found
  obtain rfl := Option.some.inj found
  have rowInside := (List.getElem?_eq_some_iff.mp allocatedRow).1
  have readyActive : ready.cur = some site.current := by rw [readyEq]; exact allocatedActive
  have readyInside : site.current.val < ready.blocks.val.length := by
    rw [updated, List.length_set]; exact rowInside
  obtain ⟨afterEq, afterBlocks⟩ := terminate_fields readyActive readyInside closes
  have closed : after.cur = none := by rw [afterEq]
  have afterRow : after.blocks.val[site.current.val]? =
      some { row with instrs, term := .Raise abi.EXC_ERROR reason } := by
    have readyRow : ready.blocks.val[site.current.val]? = some { row with instrs } := by
      rw [updated]
      simp [rowInside]
    have element : ready.blocks.val[site.current.val]'readyInside = { row with instrs } := by
      rw [List.getElem?_eq_getElem readyInside] at readyRow
      exact Option.some.inj readyRow
    rw [afterBlocks, List.getElem?_set_self readyInside, element]
  obtain ⟨next, following, suffix⟩ :=
    site.lifted.emitsIn_terminator site.emission site.active stopAt within dispatch closed
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have afterInside : site.current.val < after.blocks.val.length := (List.getElem?_eq_some_iff.mp afterRow).1
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active dispatch closed
    afterInside following suffix bounded
  rw [afterRow, site.originalAt] at final
  have originalEq := Option.some.inj final
  -- The tuple row.
  have longer := done.grows.length_le
  have tupleAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (row.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.MakeTuple reason
        (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [atom, value]))) false) := by
    rw [Nat.add_sub_cancel' longer, originalEq]
    simp [appended]
  obtain ⟨body, translated, fetched⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits tupleAt
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl)
  have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.MakeTuple reason (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [atom, value]))) false)
      (CoreToFullSsa.programLink core) =
      some (.prim ⟨.makeTuple, [CoreToFullSsa.operand site.entry.params.val atom, CoreToFullSsa.operand site.entry.params.val value],
        [CoreToFullSsa.slot site.entry.params.val reason], none⟩) := rfl
  rw [LiftSsaExt.Program.lower_reference lowered (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl)] at translated
  obtain rfl := Option.some.inj translated
  have atCode : program.fetch u.frame.point = some (.reference
      (.prim ⟨.makeTuple, [CoreToFullSsa.operand site.entry.params.val atom, CoreToFullSsa.operand site.entry.params.val value],
        [CoreToFullSsa.slot site.entry.params.val reason], none⟩)) := by
    rw [done.point]
    exact fetched
  have tupled := Prefix.primitive (runtime := runtime) (values := [a, x]) (results := [.tuple [a, x]]) atCode (.reference _ _ _ _)
    (regs := u.frame.regs.write (CoreToFullSsa.slot site.entry.params.val reason) (.tuple [a, x]))
    (by simp [atomRead, valueRead]) rfl (by simp [FullSsa.bindResults])
  let thrown := u.advance.withRegs (u.frame.regs.write (CoreToFullSsa.slot site.entry.params.val reason) (.tuple [a, x]))
  -- The terminator.
  have originalTerm : site.original.term = .Raise abi.EXC_ERROR reason := by rw [originalEq]
  have errorClass : LiftSsaExt.exceptionClass abi.EXC_ERROR = some .error := by
    first | rfl | decide | simp [CoreToFullSsa.exceptionClass, abi.EXC_ERROR]
  have throwAt := placement_raise_terminal site projected unique fits originalTerm (cls := .error) errorClass
  have originalLength : site.original.instrs.val.length = row.instrs.val.length + 1 := by
    rw [originalEq]; simp [appended]
  have lower := site.widthLower
  have point : thrown.frame.point = ⟨site.fn.mod_atom.val,
      CoreToFullSsa.blockPc site.fn site.base site.dense.val + site.row.instrs.val.length⟩ := by
    have here : thrown.frame.point = { u.frame.point with pc := u.frame.point.pc + 1 } := rfl
    have offset := site.offsetEq
    have target := site.targetPc
    rw [here, done.point, target]
    first
      | (simp only [Point.mk.injEq, true_and]; omega)
      | (congr 1; simp only; omega)
      | (simp; omega)
  have raised : RaiseInstruction runtime program thrown ⟨.error, .tuple [a, x], .nil⟩ none := by
    refine .terminal (reason := CoreToFullSsa.operand site.entry.params.val reason)
      (stacktrace := .constant .nil) ?_ ?_ ?_
    · rw [point]; exact throwAt
    · simp [thrown, State.withRegs, CoreToFullSsa.operand, FullSsa.Operand.read, RegFile.write]
    · rfl
  exact .saved (reads.append tupled) sourceClear site.handlers.2.1 raised

open private completed_raise from BeamcProofs.Sim.BeamToSsa.LiftBranchSites

/-- The four tagged fixed raises (`badmatch`, `case_end`, `try_case_end`, `badrecord`): the
production emitter reads operand 0, materializes the tag atom, builds the tuple, and raises it. -/
theorem tagged_fixed_paths {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr} {kind : LiftLiteral.RaiseKind}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = LiftLiteral.raiseOpcode kind)
    (dispatch : FnLift.lift_instr state input index block = ok (.Ok skip, after))
    (tagged : kind ≠ .ifEnd) :
    ∃ tag arg value readState atom atomState reason allocated bundled edge next,
      LiftLiteral.raiseTag input.extra kind = ok tag ∧
      Slice.index_usize ins.args.deref 0#usize = ok arg ∧
      FnLift.read state input arg index = ok (.Ok value, readState) ∧
      FnLift.const_atom_g readState tag = ok (atom, atomState) ∧
      FnLift.new_val atomState .Term = ok (reason, allocated) ∧
      FnLift.emit allocated (.MakeTuple reason
        (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [atom, value]))) false) = ok bundled ∧
      FnLift.exc_edge bundled input index = ok (.Ok edge, next) ∧
      match edge with
      | none => FnLift.terminate next (.Raise abi.EXC_ERROR reason) = ok after
      | some target =>
        ∃ raised, FnLift.prim0 next (.Raise abi.EXC_ERROR)
          (LiftGuard.singletonArgument reason) (some target) = ok raised ∧
          FnLift.terminate raised .Unreachable = ok after := by
  obtain ⟨emitted, _⟩ := LiftLiteral.raise_dispatch_parts found opcode dispatch
  unfold LiftLiteral.raiseBody at emitted
  obtain ⟨tag, tagAt, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp emitted
  cases kind with
  | ifEnd => exact absurd rfl tagged
  | badMatch | caseEnd | tryCaseEnd | badRecord =>
    obtain ⟨arg, indexed, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
    obtain ⟨value, readState, atom, atomState, reason, allocated, bundled, read, atomRun, fresh, made, raised⟩ :=
      LiftLiteral.raise_tagged_parts (completed_raise body)
    obtain ⟨edge, next, lookedUp, finish⟩ := LiftLiteral.raise_error_parts raised
    exact ⟨tag, arg, value, readState, atom, atomState, reason, allocated, bundled, edge, next, tagAt, indexed,
      read, atomRun, fresh, made, lookedUp, finish⟩

/-- With an empty compiler handler stack there is no exception edge and nothing is emitted. -/
theorem exc_edge_empty {state after : FnLift} {input : LiftInput} {index : Usize} {edge : Option ssa.BlockId}
    (run : FnLift.exc_edge state input index = ok (.Ok edge, after)) (empty : state.hstack.val = []) :
    edge = none ∧ after = state := by
  unfold FnLift.exc_edge at run
  simp only [alloc.vec.Vec.is_empty, bind_ok] at run
  split at run
  · obtain ⟨found, same⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨(core.result.Result.Ok.inj found).symm, same.symm⟩
  · rename_i occupied
    exfalso
    simp [empty] at occupied

/-- An uncaught source frame (no active and no pending handler) has an empty compiler handler stack. -/
theorem hstack_empty_of_clear {ctx : Frontend.Context} {state : FnLift} {source target : Frame}
    (agreement : FrameHandlersAgree ctx state source target)
    (clear : source.handlers = []) (uncaught : source.caught = none) : state.hstack.val = [] := by
  have paired := agreement.1
  rw [clear, uncaught] at paired
  simp only [Option.map_none, Option.toList_none, List.append_nil] at paired
  have := List.forall₂_nil_left_iff.mp paired
  simpa using this

/-- What F-A's `read_prefix` takes beyond the bytecode, for one placed dispatch: program-level
facts of the linked function (gaps `READ-WIDTH`, `READ-LEAF-LINK`, `READ-LEAF-ENC`, and the
typing of the final emission). Shared with every G4 read; not specific to the `try` family. -/
structure DispatchReads {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t)
    (after : FnLift) : Prop where
  below : BeamcProofs.Top.LiftReadPrefix.RegistersBelow site.state
  linked : BeamcProofs.Top.LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted
  leaves : BeamcProofs.Top.LiftReadPrefix.PushedLeavesLinked core site.state.lit_base site.lifted.emitted
  encodings : BeamcProofs.Top.LiftReadPrefix.LeafEncodings
  litsFit : site.lifted.emitted.new_lits.val.length < 2 ^ 32
  inRange : ∀ ins arg, site.lifted.input.m.code.val[site.bytecode.val]? = some ins → arg ∈ ins.args.val →
    BeamcProofs.Top.LiftReadPrefix.ArgInRange site.state arg
  lits : after.new_lits.val <+: site.lifted.emitted.new_lits.val
  types : ∀ (id : ssa.ValId) (ty : ssa.ValType), after.val_types.val[id.val]? = some ty →
    site.fn.val_types.val[id.val]? = some ty
  valuesFit : after.val_types.val.length < 2 ^ 32

private theorem prefix_get {α : Type} {l r : List α} (h : l <+: r) {i : Nat} {a : α} (g : l[i]? = some a) :
    r[i]? = some a := by
  obtain ⟨rest, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp g).1]
  exact g

/-- The row a placed dispatch closes is the original (pre-compaction) row of the placement. -/
theorem closed_original {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip : Usize} {after ready : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {row : ssa.SsaBlock} (readyActive : ready.cur = some site.current)
    (readyRow : ready.blocks.val[site.current.val]? = some row) {term : ssa.SsaTerm}
    (closes : FnLift.terminate ready term = ok after) :
    site.original = { row with term } := by
  have readyInside := (List.getElem?_eq_some_iff.mp readyRow).1
  obtain ⟨afterEq, afterBlocks⟩ := terminate_fields readyActive readyInside closes
  have closed : after.cur = none := by rw [afterEq]
  have element : ready.blocks.val[site.current.val]'readyInside = row := by
    rw [List.getElem?_eq_getElem readyInside] at readyRow
    exact Option.some.inj readyRow
  have afterRow : after.blocks.val[site.current.val]? = some { row with term } := by
    rw [afterBlocks, List.getElem?_set_self readyInside, element]
  obtain ⟨next, following, suffix⟩ :=
    site.lifted.emitsIn_terminator site.emission site.active stopAt within dispatch closed
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have afterInside : site.current.val < after.blocks.val.length := (List.getElem?_eq_some_iff.mp afterRow).1
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active dispatch closed
    afterInside following suffix bounded
  rw [afterRow, site.originalAt] at final
  exact Option.some.inj final

/-- **An uncaught tagged fixed raise at a placed pair**, from the production dispatch: the operand
read, the tag atom, the tuple and the `Raise` terminator run on the target, and it throws
`{tag, value}` with the source operand's value. -/
theorem tagged_fixed_uncaught {runtime : Runtime World} {core : ssa.SsaProgram} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    {kind : LiftLiteral.RaiseKind} (opcode : ins.opcode = LiftLiteral.raiseOpcode kind) (tagged : kind ≠ .ifEnd)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : DispatchReads site after)
    (sourceClear : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    {arg : beam.BeamArg} {src : FullBeam.Src} {x : FullVal}
    (argAt : ins.args.val[0]? = some arg) (decoded : site.context.src arg = some src)
    (value : src.read s.frame.regs = some x) :
    ∃ tag, LiftLiteral.raiseTag site.lifted.input.extra kind = ok tag ∧
      RaiseTarget runtime program s t ⟨.error, .tuple [.atom tag.val, x], .nil⟩ := by
  obtain ⟨tag, arg', v, readState, atom, atomState, reason, allocated, bundled, edge, next, tagAt, indexed,
    read, atomRun, fresh, made, lookedUp, finish⟩ := tagged_fixed_paths bytecode opcode dispatch tagged
  have argEq : arg' = arg := by
    obtain ⟨inside, got⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok indexed
    have first : (alloc.vec.Vec.deref ins.args).val = ins.args.val := BeamcProofs.Ssa.deref_val _
    rw [got]
    simp only [first] at inside ⊢
    have zero : (0#usize : Usize).val = 0 := rfl
    simp only [zero] at inside ⊢
    rw [List.getElem?_eq_getElem inside] at argAt
    exact Option.some.inj argAt
  rw [argEq] at read
  have atomRun' : FnLift.emit_constant readState (.Atom tag) = ok (atom, atomState) := atomRun
  have readMono := BeamcProofs.Top.LiftReadPrefix.read_mono read site.active
  have readActive : readState.cur = some site.current := readMono.fields.2.2.1.trans site.active
  have atomMono := BeamcProofs.Top.LiftReadPrefix.emit_constant_mono atomRun' readActive
  have atomActive : atomState.cur = some site.current := atomMono.fields.2.2.1.trans readActive
  -- the value count at the end bounds every intermediate one
  have allocatedShape := LiftRegisters.value_allocation_shape fresh
  obtain ⟨madeEq, _⟩ := LiftLiteral.emit_fields made
  have allocatedTypes : atomState.val_types.val <+: allocated.val_types.val := by
    unfold FnLift.new_val at fresh
    obtain ⟨types, pushed, fresh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp fresh
    obtain ⟨_, _, fresh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp fresh
    simp only [lift, bind_ok] at fresh
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fresh)
    exact ⟨_, (BeamcProofs.Ssa.push_ok _ _ _ pushed).symm⟩
  -- no handler: no exception edge, the row closes with the `Raise` terminator
  have stackEmpty : bundled.hstack.val = [] := by
    rw [madeEq]
    change allocated.hstack.val = []
    rw [allocatedShape]
    change atomState.hstack.val = []
    rw [atomMono.fields.2.2.2.2.1, readMono.fields.2.2.2.2.1]
    exact hstack_empty_of_clear site.handlers sourceClear uncaught
  obtain ⟨rfl, nextEq⟩ := exc_edge_empty lookedUp stackEmpty
  simp only at finish
  rw [nextEq] at finish
  have bundledActive : bundled.cur = some site.current := by
    rw [madeEq]; change allocated.cur = _; rw [allocatedShape]; exact atomActive
  have bundledInside : site.current.val < bundled.blocks.val.length := by
    obtain ⟨_, blocks⟩ := LiftLiteral.emit_fields made
    have allocatedActive : allocated.cur = some site.current := by rw [allocatedShape]; exact atomActive
    rw [allocatedActive] at blocks
    obtain ⟨_, _, found, updated, _⟩ := blocks
    rw [updated, List.length_set]
    exact (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨afterEq, _⟩ := terminate_fields bundledActive bundledInside finish
  have afterTypes : after.val_types = allocated.val_types := by
    rw [afterEq]; change bundled.val_types = _; rw [madeEq]
  have afterLits : after.new_lits = atomState.new_lits := by
    rw [afterEq]; change bundled.new_lits = _; rw [madeEq]; change allocated.new_lits = _; rw [allocatedShape]
  have readTypes : readState.val_types.val <+: after.val_types.val := by
    rw [afterTypes]; exact atomMono.types.trans allocatedTypes
  have atomTypes : atomState.val_types.val <+: after.val_types.val := by
    rw [afterTypes]; exact allocatedTypes
  have readLits : readState.new_lits.val <+: site.lifted.emitted.new_lits.val :=
    atomMono.lits.trans (afterLits ▸ reads.lits)
  have atomLits : atomState.new_lits.val <+: site.lifted.emitted.new_lits.val := afterLits ▸ reads.lits
  have siteFit : site.state.val_types.val.length < 2 ^ 32 := by
    have := (readMono.types.trans readTypes).length_le
    have := reads.valuesFit
    omega
  have readFit : readState.val_types.val.length < 2 ^ 32 := by
    have := readTypes.length_le; have := reads.valuesFit; omega
  have atomFit : atomState.val_types.val.length < 2 ^ 32 := by
    have := atomTypes.length_le; have := reads.valuesFit; omega
  -- the rows
  obtain ⟨readRow, readAt, _⟩ := readMono.row site.prefixRow site.prefixAt
  obtain ⟨atomRow, atomAt, readToAtom⟩ := atomMono.row readRow readAt
  have allocatedRow : allocated.blocks.val[site.current.val]? = some atomRow := by
    rw [allocatedShape]; exact atomAt
  obtain ⟨_, madeBlocks⟩ := LiftLiteral.emit_fields made
  have allocatedActive : allocated.cur = some site.current := by rw [allocatedShape]; exact atomActive
  rw [allocatedActive] at madeBlocks
  obtain ⟨original, instrs, found, updated, appended⟩ := madeBlocks
  rw [allocatedRow] at found
  obtain rfl := Option.some.inj found
  have bundledRow : bundled.blocks.val[site.current.val]? = some { atomRow with instrs } := by
    rw [updated]; simp [(List.getElem?_eq_some_iff.mp allocatedRow).1]
  have originalEq := closed_original site fits dispatch stopAt within bundledActive bundledRow finish
  have atomLater : atomRow.instrs.val <+: site.original.instrs.val := by
    rw [originalEq]; exact ⟨_, appended.symm⟩
  -- the target runs the operand read, then the atom constant
  obtain ⟨u₁, ev₁, run₁, done₁, valueRead₁, grows₁⟩ := BeamcProofs.Top.LiftReadPrefix.read_step site projected
    unique fits (BeamcProofs.Top.LiftReadPrefix.ReadDone.start site reads.below) read decoded value
    (reads.inRange ins arg bytecode (List.mem_of_getElem? argAt)) reads.linked readLits readAt
    (readToAtom.trans atomLater)
    (fun id ty typed => reads.types id ty (prefix_get readTypes typed)) reads.leaves reads.encodings
    reads.litsFit siteFit
  obtain ⟨u₂, ev₂, run₂, done₂, atomRead, grows₂⟩ := BeamcProofs.Top.LiftReadPrefix.constant_read
    (x := .atom tag.val) site projected unique fits done₁ (pre := readState) rfl (List.prefix_refl _) atomRun'
    readFit
    (fun instruction made typed => by
      simp only [ssa.lift.constant_instr] at made
      obtain rfl := (Result.ok_injective made).symm
      rfl)
    atomAt atomLater (fun id ty typed => reads.types id ty (prefix_get atomTypes typed))
  have valueRead₂ : (CoreToFullSsa.operand site.entry.params.val v).read u₂.frame.regs = some x := by
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at valueRead₁ ⊢
    rw [grows₂.kept v grows₁.named]
    exact valueRead₁
  exact ⟨tag, tagAt, tagged_raise_uncaught site projected unique fits dispatch stopAt within
    (run₁.append run₂) done₂ atomRead valueRead₂ fresh made finish atomFit sourceClear⟩

/-- The tail shared by the uncaught atom raises (`if_end`, `func_info`): once the dispatch has
emitted the atom constant and closed the row with `Raise`, the target runs both and throws the atom. -/
theorem atom_terminal_uncaught {runtime : Runtime World} {core : ssa.SsaProgram} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : DispatchReads site after)
    {g : U32} {reason : ssa.ValId} {ready : FnLift}
    (atomRun' : FnLift.emit_constant site.state (.Atom g) = ok (reason, ready))
    (finish : FnLift.terminate ready (.Raise abi.EXC_ERROR reason) = ok after)
    (sourceClear : s.frame.handlers = []) :
    RaiseTarget runtime program s t ⟨.error, .atom g.val, .nil⟩ := by
  have mono := BeamcProofs.Top.LiftReadPrefix.emit_constant_mono atomRun' site.active
  have readyActive : ready.cur = some site.current := mono.fields.2.2.1.trans site.active
  obtain ⟨atomRow, atomAt, grown⟩ := mono.row site.prefixRow site.prefixAt
  have readyInside := (List.getElem?_eq_some_iff.mp atomAt).1
  obtain ⟨afterEq, _⟩ := terminate_fields readyActive readyInside finish
  have afterTypes : after.val_types = ready.val_types := by rw [afterEq]
  have afterLits : after.new_lits = ready.new_lits := by rw [afterEq]
  have originalEq := closed_original site fits dispatch stopAt within readyActive atomAt finish
  have later : atomRow.instrs.val <+: site.original.instrs.val := by rw [originalEq]
  have siteFit : site.state.val_types.val.length < 2 ^ 32 := by
    have := mono.types.length_le
    have := reads.valuesFit
    rw [afterTypes] at this
    omega
  obtain ⟨u, events, run, done, atomRead, _⟩ := BeamcProofs.Top.LiftReadPrefix.constant_read
    (x := .atom g.val) site projected unique fits
    (BeamcProofs.Top.LiftReadPrefix.ReadDone.start site reads.below) (pre := site.state) rfl
    (List.prefix_refl _) atomRun' siteFit
    (fun instruction made typed => by
      simp only [ssa.lift.constant_instr] at made
      obtain rfl := (Result.ok_injective made).symm
      rfl)
    atomAt later (fun id ty typed => reads.types id ty (by rw [afterTypes]; exact typed))
  have originalTerm : site.original.term = .Raise abi.EXC_ERROR reason := by rw [originalEq]
  have errorClass : LiftSsaExt.exceptionClass abi.EXC_ERROR = some .error := by
    first | rfl | decide | simp [CoreToFullSsa.exceptionClass, abi.EXC_ERROR]
  have throwAt := placement_raise_terminal site projected unique fits originalTerm (cls := .error) errorClass
  have originalLength : site.original.instrs.val.length = atomRow.instrs.val.length := by rw [originalEq]
  have longer := grown.length_le
  have lower := site.widthLower
  have point : u.frame.point = ⟨site.fn.mod_atom.val,
      CoreToFullSsa.blockPc site.fn site.base site.dense.val + site.row.instrs.val.length⟩ := by
    have offset := site.offsetEq
    have target := site.targetPc
    rw [done.point, target]
    first
      | (simp only [Point.mk.injEq, true_and]; omega)
      | (congr 1; simp only; omega)
      | (simp; omega)
  have raised : RaiseInstruction runtime program u ⟨.error, .atom g.val, .nil⟩ none := by
    refine .terminal (reason := CoreToFullSsa.operand site.entry.params.val reason)
      (stacktrace := .constant .nil) ?_ atomRead ?_
    · rw [point]; exact throwAt
    · rfl
  exact .saved run sourceClear site.handlers.2.1 raised


/-- **An uncaught `if_end` at a placed pair**, from the production dispatch: the atom constant and
the `Raise` terminator run on the target, and it throws the tag atom. -/
theorem atom_fixed_uncaught {runtime : Runtime World} {core : ssa.SsaProgram} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.raiseOpcode .ifEnd)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : DispatchReads site after)
    (sourceClear : s.frame.handlers = []) (uncaught : s.frame.caught = none) :
    RaiseTarget runtime program s t ⟨.error, .atom abi.ATOM_IF_CLAUSE.val, .nil⟩ := by
  obtain ⟨emitted, _⟩ := LiftLiteral.raise_dispatch_parts bytecode opcode dispatch
  unfold LiftLiteral.raiseBody at emitted
  obtain ⟨tag, tagAt, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp emitted
  obtain rfl : tag = abi.ATOM_IF_CLAUSE := (Result.ok_injective tagAt).symm
  obtain ⟨⟨reason, ready⟩, atomRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨edge, next, lookedUp, finish⟩ := LiftLiteral.raise_error_parts (completed_raise body)
  have atomRun' : FnLift.emit_constant site.state (.Atom abi.ATOM_IF_CLAUSE) = ok (reason, ready) := atomRun
  have mono := BeamcProofs.Top.LiftReadPrefix.emit_constant_mono atomRun' site.active
  have readyActive : ready.cur = some site.current := mono.fields.2.2.1.trans site.active
  have stackEmpty : ready.hstack.val = [] := by
    rw [mono.fields.2.2.2.2.1]
    exact hstack_empty_of_clear site.handlers sourceClear uncaught
  obtain ⟨rfl, nextEq⟩ := exc_edge_empty lookedUp stackEmpty
  simp only at finish
  rw [nextEq] at finish
  exact atom_terminal_uncaught site projected unique fits dispatch stopAt within reads atomRun' finish
    sourceClear

/-- A compiler handler stack that is empty leaves the source with no active handler. -/
theorem handlers_clear_of_hstack_empty {ctx : Frontend.Context} {state : FnLift} {source target : Frame}
    (agreement : FrameHandlersAgree ctx state source target) (empty : state.hstack.val = []) :
    source.handlers = [] := by
  have paired := agreement.1
  rw [empty] at paired
  simp only [List.reverse_nil] at paired
  have := List.forall₂_nil_right_iff.mp paired
  exact (List.append_eq_nil_iff.mp this).2

open private clause_dispatch_eq closeFunctionClause from BeamcProofs.Sim.BeamToSsa.LiftRelocMisc in
/-- **An uncaught `func_info` at a placed pair**, from the production dispatch (opcode 2): the
`function_clause` atom constant and the `Raise` terminator run on the target. The empty handler
stack is E1's `FuncInfoNoHandler` (#1286); the source then has no handler either. -/
theorem func_info_uncaught {runtime : Runtime World} {core : ssa.SsaProgram} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 2#u16)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : DispatchReads site after)
    (empty : site.state.hstack.val = []) :
    RaiseTarget runtime program s t ⟨.error, .atom abi.ATOM_FUNCTION_CLAUSE.val, .nil⟩ := by
  have sourceClear := handlers_clear_of_hstack_empty site.handlers empty
  have closed := dispatch
  rw [clause_dispatch_eq _ _ bytecode opcode empty] at closed
  unfold closeFunctionClause at closed
  obtain ⟨⟨reason, ready⟩, atomRun, closed⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp closed
  obtain ⟨next, finish, closed⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp closed
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective closed)
  have atomRun' : FnLift.emit_constant site.state (.Atom abi.ATOM_FUNCTION_CLAUSE) = ok (reason, ready) :=
    atomRun
  exact atom_terminal_uncaught site projected unique fits dispatch stopAt within reads atomRun' finish
    sourceClear

/-! ### The source side of a fixed raise -/

/-- A source raise piece of the lowering is the `decodeRaise` of the bytecode. -/
theorem lowerSource_raise_decoded {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {r : LiftGuard.SourceRaise} {rest : List LiftGuard.SourceInstruction}
    (h : LiftGuard.lowerSource ctx pc ins = some (.raise r :: rest)) :
    LiftGuard.decodeRaise ctx ins = some r := by
  unfold LiftGuard.lowerSource at h
  split at h
  · rename_i l _
    exfalso
    cases l <;> simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · rename_i x hx
            simp only [Option.some.injEq, List.cons.injEq, LiftGuard.SourceInstruction.raise.injEq] at h
            rw [hx, h.1]
          · simp at h

/-- The four decoded fixed raises: `if_end` raises its atom, the three others tag operand 0 with
the lifter's own (extra-independent) tag atom. -/
theorem decodeRaise_cases {ctx : Frontend.Context} {ins : beam.BeamInstr} {r : LiftGuard.SourceRaise}
    (h : LiftGuard.decodeRaise ctx ins = some r) :
    (ins.opcode = LiftLiteral.raiseOpcode .ifEnd ∧ r = .atom abi.ATOM_IF_CLAUSE.val) ∨
    ∃ (kind : LiftLiteral.RaiseKind) (arg : beam.BeamArg) (src : FullBeam.Src) (tag : U32),
      kind ≠ .ifEnd ∧ ins.opcode = LiftLiteral.raiseOpcode kind ∧
      ins.args.val[0]? = some arg ∧ ctx.src arg = some src ∧
      (∀ extra, LiftLiteral.raiseTag extra kind = ok tag) ∧ r = .tagged tag.val src := by
  have opcodeOf : ∀ {n : Nat} {k : U16}, ins.opcode.val = n → k.val = n → ins.opcode = k :=
    fun h hk => UScalar.eq_of_val_eq (h.trans hk.symm)
  unfold LiftGuard.decodeRaise at h
  split at h
  next hop =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Bind.bind,
      Pure.pure] at h
    obtain ⟨arg, argAt, src, srcAt, rfl⟩ := h
    exact .inr ⟨.badMatch, arg, src, abi.ATOM_BADMATCH, (by intro h; cases h), opcodeOf hop rfl, argAt, srcAt, fun _ => rfl, rfl⟩
  next hop =>
    simp only [Option.some.injEq] at h
    exact .inl ⟨opcodeOf hop rfl, h.symm⟩
  next hop =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Bind.bind,
      Pure.pure] at h
    obtain ⟨arg, argAt, src, srcAt, rfl⟩ := h
    exact .inr ⟨.caseEnd, arg, src, abi.ATOM_CASE_CLAUSE, (by intro h; cases h), opcodeOf hop rfl, argAt, srcAt, fun _ => rfl, rfl⟩
  next hop =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Bind.bind,
      Pure.pure] at h
    obtain ⟨arg, argAt, src, srcAt, rfl⟩ := h
    exact .inr ⟨.badRecord, arg, src, abi.ATOM_BADRECORD, (by intro h; cases h), opcodeOf hop rfl, argAt, srcAt, fun _ => rfl, rfl⟩
  next => cases h

/-! ### Inside a handler -/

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

/-- A fixed `Raise` primitive with an exception edge that has a handler target lowers to the
caught primitive. -/
theorem caught_raise_lowered {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {dsts args : alloc.vec.Vec ssa.ValId} {edge : ssa.BlockId} {handler : LiftSsaExt.ExceptionTarget}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr names f base entry (.Prim dsts (.Raise abi.EXC_ERROR) args (some edge)) link =
      some body)
    (target : LiftSsaExt.exceptionTarget f base edge = some handler) :
    body = .caughtPrimitive (.raise .error) (args.val.map (CoreToFullSsa.operand entry))
      (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  cases program with
  | reference =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    cases found : f.blocks.val[edge.val]? with
    | none =>
      simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim,
        CoreToFullSsa.Internal.continuation, found, abi.EXC_ERROR] at lowered
    | some row =>
      by_cases empty : row.params.val = []
      · have raised := LiftSsaExt.raise_instruction (names := names) (entry := entry) (link := link)
          (args := args) (dsts := dsts) found empty target
        rw [show abi.EXC_ERROR = 2#u64 by unfold abi.EXC_ERROR; rfl, raised] at lowered
        exact (Option.some.inj lowered).symm
      · simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim,
          CoreToFullSsa.Internal.continuation, found, empty, abi.EXC_ERROR] at lowered

/-- The caught-edge handler kind at a placed dispatch (Front C `FramePlacement.caughtKind`, G3b):
every instruction this dispatch emits with an exception edge lands, after compaction, on a handler
of the active source handler's kind. -/
def CaughtKindAt {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t)
    (after : FnLift) : Prop :=
  ∀ (handler : Handler) (outer : List Handler), s.handlers = handler :: outer →
    ∀ (k : Nat) (dsts : alloc.vec.Vec ssa.ValId) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
      (edge : ssa.BlockId),
      site.row.instrs.val[site.offset + k]? = some (.Prim dsts op args (some edge)) →
      (∃ r, after.blocks.val[site.current.val]? = some r ∧
        site.prefixRow.instrs.val.length + k < r.instrs.val.length) →
      ∃ target, LiftSsaExt.exceptionTarget site.fn site.base edge = some target ∧ handler.kind = target.kind

/-- **A tagged fixed raise inside a handler at a placed pair**, from the production dispatch: the
operand read, the tag atom and the tuple run on the target, and the caught `Raise` primitive takes
the exception edge to the handler of the source's kind. -/
theorem tagged_fixed_caught {runtime : Runtime World} {core : ssa.SsaProgram} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    {kind : LiftLiteral.RaiseKind} (opcode : ins.opcode = LiftLiteral.raiseOpcode kind) (tagged : kind ≠ .ifEnd)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : DispatchReads site after) (caughtKind : CaughtKindAt site after)
    {handler : Handler} {outer : List Handler}
    (sourceHandlers : s.frame.handlers = handler :: outer) (uncaught : s.frame.caught = none)
    {arg : beam.BeamArg} {src : FullBeam.Src} {x : FullVal}
    (argAt : ins.args.val[0]? = some arg) (decoded : site.context.src arg = some src)
    (value : src.read s.frame.regs = some x) :
    ∃ tag, LiftLiteral.raiseTag site.lifted.input.extra kind = ok tag ∧
      RaiseTarget runtime program s t ⟨.error, .tuple [.atom tag.val, x], .nil⟩ := by
  obtain ⟨tag, arg', v, readState, atom, atomState, reason, allocated, bundled, edge, next, tagAt, indexed,
    read, atomRun, fresh, made, lookedUp, finish⟩ := tagged_fixed_paths bytecode opcode dispatch tagged
  have argEq : arg' = arg := by
    obtain ⟨inside, got⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok indexed
    have first : (alloc.vec.Vec.deref ins.args).val = ins.args.val := BeamcProofs.Ssa.deref_val _
    rw [got]
    simp only [first] at inside ⊢
    have zero : (0#usize : Usize).val = 0 := rfl
    simp only [zero] at inside ⊢
    rw [List.getElem?_eq_getElem inside] at argAt
    exact Option.some.inj argAt
  rw [argEq] at read
  have atomRun' : FnLift.emit_constant readState (.Atom tag) = ok (atom, atomState) := atomRun
  have readMono := BeamcProofs.Top.LiftReadPrefix.read_mono read site.active
  have readActive : readState.cur = some site.current := readMono.fields.2.2.1.trans site.active
  have atomMono := BeamcProofs.Top.LiftReadPrefix.emit_constant_mono atomRun' readActive
  have atomActive : atomState.cur = some site.current := atomMono.fields.2.2.1.trans readActive
  have allocatedShape := LiftRegisters.value_allocation_shape fresh
  obtain ⟨madeEq, _⟩ := LiftLiteral.emit_fields made
  have allocatedTypes : atomState.val_types.val <+: allocated.val_types.val := by
    unfold FnLift.new_val at fresh
    obtain ⟨types, pushed, fresh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp fresh
    obtain ⟨_, _, fresh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp fresh
    simp only [lift, bind_ok] at fresh
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fresh)
    exact ⟨_, (BeamcProofs.Ssa.push_ok _ _ _ pushed).symm⟩
  have allocatedActive : allocated.cur = some site.current := by rw [allocatedShape]; exact atomActive
  have bundledActive : bundled.cur = some site.current := by
    rw [madeEq]; change allocated.cur = _; exact allocatedActive
  -- the bundled row
  obtain ⟨readRow, readAt, _⟩ := readMono.row site.prefixRow site.prefixAt
  obtain ⟨atomRow, atomAt, readToAtom⟩ := atomMono.row readRow readAt
  have allocatedRow : allocated.blocks.val[site.current.val]? = some atomRow := by
    rw [allocatedShape]; exact atomAt
  obtain ⟨_, madeBlocks⟩ := LiftLiteral.emit_fields made
  rw [allocatedActive] at madeBlocks
  obtain ⟨original, instrs, found, updated, appended⟩ := madeBlocks
  rw [allocatedRow] at found
  obtain rfl := Option.some.inj found
  have bundledRow : bundled.blocks.val[site.current.val]? = some { atomRow with instrs } := by
    rw [updated]; simp [(List.getElem?_eq_some_iff.mp allocatedRow).1]
  -- the handler stack is not empty: the edge is real
  have bundledStack : bundled.hstack = site.state.hstack := by
    rw [madeEq]
    change allocated.hstack = _
    rw [allocatedShape]
    change atomState.hstack = _
    rw [atomMono.fields.2.2.2.2.1, readMono.fields.2.2.2.2.1]
  have occupied : site.state.hstack.val ≠ [] := by
    intro empty
    have paired := site.handlers.1
    rw [sourceHandlers, uncaught, empty] at paired
    simp at paired
  obtain ⟨nextEq, nextTypes, _, nextRows, nextLonger, edgeNone⟩ := exc_edge_grows lookedUp
  cases edge with
  | none => exact absurd (bundledStack ▸ edgeNone.mp rfl) occupied
  | some target =>
  obtain ⟨raised, primRun, closes⟩ := finish
  have primEmit : FnLift.emit next (.Prim (alloc.vec.Vec.new ssa.ValId) (.Raise abi.EXC_ERROR)
      (LiftGuard.singletonArgument reason) (some target)) = ok raised := by
    simp only [FnLift.prim0, ssa.lift.effect_primitive, bind_ok] at primRun
    exact primRun
  have nextActive : next.cur = some site.current := by rw [nextEq]; exact bundledActive
  obtain ⟨raisedEq, raisedBlocks⟩ := LiftLiteral.emit_fields primEmit
  rw [nextActive] at raisedBlocks
  obtain ⟨original₂, instrs₂, found₂, updated₂, appended₂⟩ := raisedBlocks
  have raisedActive : raised.cur = some site.current := by rw [raisedEq]; exact nextActive
  have raisedInside : site.current.val < raised.blocks.val.length := by
    rw [updated₂, List.length_set]; exact (List.getElem?_eq_some_iff.mp found₂).1
  obtain ⟨afterEq, afterBlocks⟩ := terminate_fields raisedActive raisedInside closes
  have closed : after.cur = none := by rw [afterEq]
  obtain ⟨_, _, suffix⟩ := site.lifted.emitsIn_terminator site.emission site.active stopAt within dispatch closed
  have afterGrows : after.blocks.val.length ≤ site.lifted.emitted.blocks.val.length :=
    (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have afterLen : after.blocks.val.length = raised.blocks.val.length := by rw [afterBlocks, List.length_set]
  have raisedLen : raised.blocks.val.length = next.blocks.val.length := by rw [updated₂, List.length_set]
  have rowsFit : bundled.blocks.val.length < 2 ^ 32 := by omega
  have nextRow : next.blocks.val[site.current.val]? = some { atomRow with instrs } :=
    nextRows rowsFit _ _ bundledRow
  rw [nextRow] at found₂
  obtain rfl := Option.some.inj found₂
  have raisedRow : raised.blocks.val[site.current.val]? =
      some { { atomRow with instrs } with instrs := instrs₂ } := by
    rw [updated₂]; simp [(List.getElem?_eq_some_iff.mp nextRow).1]
  have element : raised.blocks.val[site.current.val]'raisedInside =
      { { atomRow with instrs } with instrs := instrs₂ } := by
    rw [List.getElem?_eq_getElem raisedInside] at raisedRow
    exact Option.some.inj raisedRow
  have afterRow : after.blocks.val[site.current.val]? =
      some { { { atomRow with instrs } with instrs := instrs₂ } with term := .Unreachable } := by
    rw [afterBlocks, List.getElem?_set_self raisedInside, element]
  have originalEq := closed_original site fits dispatch stopAt within raisedActive raisedRow closes
  have originalInstrs : site.original.instrs.val = atomRow.instrs.val ++
      [.MakeTuple reason (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [atom, v]))) false] ++
      [.Prim (alloc.vec.Vec.new ssa.ValId) (.Raise abi.EXC_ERROR) (LiftGuard.singletonArgument reason)
        (some target)] := by
    rw [originalEq]
    simp only []
    rw [appended₂, appended]
  -- value counts and literals
  have afterTypes : after.val_types = next.val_types := by
    rw [afterEq]; change raised.val_types = _; rw [raisedEq]
  have bundledTypes : bundled.val_types = allocated.val_types := by rw [madeEq]
  have allocatedToAfter : allocated.val_types.val <+: after.val_types.val := by
    rw [afterTypes, ← bundledTypes]; exact nextTypes
  have afterLits : after.new_lits = atomState.new_lits := by
    rw [afterEq]; change raised.new_lits = _; rw [raisedEq]; change next.new_lits = _; rw [nextEq]
    change bundled.new_lits = _; rw [madeEq]; change allocated.new_lits = _; rw [allocatedShape]
  have readTypes : readState.val_types.val <+: after.val_types.val :=
    atomMono.types.trans (allocatedTypes.trans allocatedToAfter)
  have atomTypes : atomState.val_types.val <+: after.val_types.val := allocatedTypes.trans allocatedToAfter
  have readLits : readState.new_lits.val <+: site.lifted.emitted.new_lits.val :=
    atomMono.lits.trans (afterLits ▸ reads.lits)
  have siteFit : site.state.val_types.val.length < 2 ^ 32 := by
    have := (readMono.types.trans readTypes).length_le
    have := reads.valuesFit
    omega
  have readFit : readState.val_types.val.length < 2 ^ 32 := by
    have := readTypes.length_le; have := reads.valuesFit; omega
  have atomLater : atomRow.instrs.val <+: site.original.instrs.val := by
    rw [originalInstrs]; exact ⟨_, (List.append_assoc _ _ _).symm⟩
  -- the target runs the operand read, then the atom constant
  obtain ⟨u₁, ev₁, run₁, done₁, valueRead₁, grows₁⟩ := BeamcProofs.Top.LiftReadPrefix.read_step site projected
    unique fits (BeamcProofs.Top.LiftReadPrefix.ReadDone.start site reads.below) read decoded value
    (reads.inRange ins arg bytecode (List.mem_of_getElem? argAt)) reads.linked readLits readAt
    (readToAtom.trans atomLater)
    (fun id ty typed => reads.types id ty (prefix_get readTypes typed)) reads.leaves reads.encodings
    reads.litsFit siteFit
  obtain ⟨u₂, ev₂, run₂, done₂, atomRead, grows₂⟩ := BeamcProofs.Top.LiftReadPrefix.constant_read
    (x := .atom tag.val) site projected unique fits done₁ (pre := readState) rfl (List.prefix_refl _) atomRun'
    readFit
    (fun instruction made typed => by
      simp only [ssa.lift.constant_instr] at made
      obtain rfl := (Result.ok_injective made).symm
      rfl)
    atomAt atomLater (fun id ty typed => reads.types id ty (prefix_get atomTypes typed))
  have valueRead₂ : (CoreToFullSsa.operand site.entry.params.val v).read u₂.frame.regs = some x := by
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at valueRead₁ ⊢
    rw [grows₂.kept v grows₁.named]
    exact valueRead₁
  -- the tuple row
  have longer := done₂.grows.length_le
  have tupleAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (atomRow.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.MakeTuple reason
        (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [atom, v]))) false) := by
    rw [Nat.add_sub_cancel' longer, originalInstrs]
    simp
  obtain ⟨body, translated, fetched⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits tupleAt
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl)
  have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.MakeTuple reason (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [atom, v]))) false)
      (CoreToFullSsa.programLink core) =
      some (.prim ⟨.makeTuple, [CoreToFullSsa.operand site.entry.params.val atom, CoreToFullSsa.operand site.entry.params.val v],
        [CoreToFullSsa.slot site.entry.params.val reason], none⟩) := rfl
  rw [LiftSsaExt.Program.lower_reference lowered (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl)] at translated
  obtain rfl := Option.some.inj translated
  have atCode : program.fetch u₂.frame.point = some (.reference
      (.prim ⟨.makeTuple, [CoreToFullSsa.operand site.entry.params.val atom, CoreToFullSsa.operand site.entry.params.val v],
        [CoreToFullSsa.slot site.entry.params.val reason], none⟩)) := by
    rw [done₂.point]
    exact fetched
  have tupled := Prefix.primitive (runtime := runtime) (values := [.atom tag.val, x])
    (results := [.tuple [.atom tag.val, x]]) atCode (.reference _ _ _ _)
    (regs := u₂.frame.regs.write (CoreToFullSsa.slot site.entry.params.val reason) (.tuple [.atom tag.val, x]))
    (by simp [atomRead, valueRead₂]) rfl (by simp [FullSsa.bindResults])
  let thrown := u₂.advance.withRegs
    (u₂.frame.regs.write (CoreToFullSsa.slot site.entry.params.val reason) (.tuple [.atom tag.val, x]))
  have thrownPoint : thrown.frame.point = { t.frame.point with pc := t.frame.point.pc +
      ((atomRow.instrs.val.length - site.prefixRow.instrs.val.length) + 1) } := by
    have here : thrown.frame.point = { u₂.frame.point with pc := u₂.frame.point.pc + 1 } := rfl
    rw [here, done₂.point]
    simp [Nat.add_assoc]
  -- the caught raise
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      ((atomRow.instrs.val.length - site.prefixRow.instrs.val.length) + 1)]? =
      some (.Prim (alloc.vec.Vec.new ssa.ValId) (.Raise abi.EXC_ERROR) (LiftGuard.singletonArgument reason)
        (some target)) := by
    rw [show site.prefixRow.instrs.val.length +
      ((atomRow.instrs.val.length - site.prefixRow.instrs.val.length) + 1) = atomRow.instrs.val.length + 1 by omega,
      originalInstrs]
    simp
  obtain ⟨installed, primBody, rowAt, primLowered, primFetched⟩ := fetch_edge_instruction site projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits primAt
  have bound : site.prefixRow.instrs.val.length + ((atomRow.instrs.val.length - site.prefixRow.instrs.val.length) + 1) <
      ({ { { atomRow with instrs } with instrs := instrs₂ } with term := .Unreachable } : ssa.SsaBlock).instrs.val.length := by
    simp only []
    rw [appended₂, appended]
    simp
    omega
  obtain ⟨landing, landingAt, kindEq⟩ := caughtKind handler outer sourceHandlers _ _ _ _ _ rowAt ⟨_, afterRow, bound⟩
  have bodyEq := caught_raise_lowered primLowered landingAt
  rw [bodyEq] at primFetched
  have raisedInstr : RaiseInstruction runtime program thrown ⟨.error, .tuple [.atom tag.val, x], .nil⟩ (some landing) := by
    refine .caught (op := .raise .error) (values := [.tuple [.atom tag.val, x]])
      (args := (LiftGuard.singletonArgument reason).val.map (CoreToFullSsa.operand site.entry.params.val))
      (writes := (alloc.vec.Vec.new ssa.ValId).val.map (CoreToFullSsa.slot site.entry.params.val)) ?_ ?_ rfl
    · rw [thrownPoint]; exact primFetched
    · have single : (LiftGuard.singletonArgument reason).val = [reason] := rfl
      rw [single]
      simp [thrown, State.withRegs, CoreToFullSsa.operand, FullSsa.Operand.read, RegFile.write]
  exact ⟨tag, tagAt, .current ((run₁.append run₂).append tupled) sourceHandlers site.handlers.2.1 raisedInstr kindEq⟩

/-- **An `if_end` inside a handler at a placed pair**, from the production dispatch: the atom
constant runs on the target, and the caught `Raise` primitive takes the exception edge to the
handler of the source's kind. -/
theorem atom_fixed_caught {runtime : Runtime World} {core : ssa.SsaProgram} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.raiseOpcode .ifEnd)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : DispatchReads site after) (caughtKind : CaughtKindAt site after)
    {handler : Handler} {outer : List Handler}
    (sourceHandlers : s.frame.handlers = handler :: outer) (uncaught : s.frame.caught = none) :
    RaiseTarget runtime program s t ⟨.error, .atom abi.ATOM_IF_CLAUSE.val, .nil⟩ := by
  obtain ⟨emitted, _⟩ := LiftLiteral.raise_dispatch_parts bytecode opcode dispatch
  unfold LiftLiteral.raiseBody at emitted
  obtain ⟨tag, tagAt, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp emitted
  obtain rfl : tag = abi.ATOM_IF_CLAUSE := (Result.ok_injective tagAt).symm
  obtain ⟨⟨reason, ready⟩, atomRun, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
  obtain ⟨edge, next, lookedUp, finish⟩ := LiftLiteral.raise_error_parts (completed_raise body)
  have atomRun' : FnLift.emit_constant site.state (.Atom abi.ATOM_IF_CLAUSE) = ok (reason, ready) := atomRun
  have mono := BeamcProofs.Top.LiftReadPrefix.emit_constant_mono atomRun' site.active
  have readyActive : ready.cur = some site.current := mono.fields.2.2.1.trans site.active
  have occupied : ready.hstack.val ≠ [] := by
    rw [mono.fields.2.2.2.2.1]
    intro empty
    have paired := site.handlers.1
    rw [sourceHandlers, uncaught, empty] at paired
    simp at paired
  obtain ⟨atomRow, atomAt, grown⟩ := mono.row site.prefixRow site.prefixAt
  obtain ⟨nextEq, nextTypes, _, nextRows, nextLonger, edgeNone⟩ := exc_edge_grows lookedUp
  cases edge with
  | none => exact absurd (edgeNone.mp rfl) occupied
  | some target =>
  obtain ⟨raised, primRun, closes⟩ := finish
  have primEmit : FnLift.emit next (.Prim (alloc.vec.Vec.new ssa.ValId) (.Raise abi.EXC_ERROR)
      (LiftGuard.singletonArgument reason) (some target)) = ok raised := by
    simp only [FnLift.prim0, ssa.lift.effect_primitive, bind_ok] at primRun
    exact primRun
  have nextActive : next.cur = some site.current := by rw [nextEq]; exact readyActive
  obtain ⟨raisedEq, raisedBlocks⟩ := LiftLiteral.emit_fields primEmit
  rw [nextActive] at raisedBlocks
  obtain ⟨original₂, instrs₂, found₂, updated₂, appended₂⟩ := raisedBlocks
  have raisedActive : raised.cur = some site.current := by rw [raisedEq]; exact nextActive
  have raisedInside : site.current.val < raised.blocks.val.length := by
    rw [updated₂, List.length_set]; exact (List.getElem?_eq_some_iff.mp found₂).1
  obtain ⟨afterEq, afterBlocks⟩ := terminate_fields raisedActive raisedInside closes
  have closed : after.cur = none := by rw [afterEq]
  obtain ⟨_, _, suffix⟩ := site.lifted.emitsIn_terminator site.emission site.active stopAt within dispatch closed
  have afterGrows : after.blocks.val.length ≤ site.lifted.emitted.blocks.val.length :=
    (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have afterLen : after.blocks.val.length = raised.blocks.val.length := by rw [afterBlocks, List.length_set]
  have raisedLen : raised.blocks.val.length = next.blocks.val.length := by rw [updated₂, List.length_set]
  have rowsFit : ready.blocks.val.length < 2 ^ 32 := by omega
  have nextRow : next.blocks.val[site.current.val]? = some atomRow := nextRows rowsFit _ _ atomAt
  rw [nextRow] at found₂
  obtain rfl := Option.some.inj found₂
  have raisedRow : raised.blocks.val[site.current.val]? = some { atomRow with instrs := instrs₂ } := by
    rw [updated₂]; simp [(List.getElem?_eq_some_iff.mp nextRow).1]
  have element : raised.blocks.val[site.current.val]'raisedInside = { atomRow with instrs := instrs₂ } := by
    rw [List.getElem?_eq_getElem raisedInside] at raisedRow
    exact Option.some.inj raisedRow
  have afterRow : after.blocks.val[site.current.val]? =
      some { { atomRow with instrs := instrs₂ } with term := .Unreachable } := by
    rw [afterBlocks, List.getElem?_set_self raisedInside, element]
  have originalEq := closed_original site fits dispatch stopAt within raisedActive raisedRow closes
  have originalInstrs : site.original.instrs.val = atomRow.instrs.val ++
      [.Prim (alloc.vec.Vec.new ssa.ValId) (.Raise abi.EXC_ERROR) (LiftGuard.singletonArgument reason)
        (some target)] := by
    rw [originalEq]
    simp only []
    rw [appended₂]
  have afterTypes : after.val_types = next.val_types := by
    rw [afterEq]; change raised.val_types = _; rw [raisedEq]
  have readyTypes : ready.val_types.val <+: after.val_types.val := by rw [afterTypes]; exact nextTypes
  have siteFit : site.state.val_types.val.length < 2 ^ 32 := by
    have := (mono.types.trans readyTypes).length_le
    have := reads.valuesFit
    omega
  have later : atomRow.instrs.val <+: site.original.instrs.val := by
    rw [originalInstrs]; exact ⟨_, rfl⟩
  obtain ⟨u, events, run, done, atomRead, _⟩ := BeamcProofs.Top.LiftReadPrefix.constant_read
    (x := .atom abi.ATOM_IF_CLAUSE.val) site projected unique fits
    (BeamcProofs.Top.LiftReadPrefix.ReadDone.start site reads.below) (pre := site.state) rfl
    (List.prefix_refl _) atomRun' siteFit
    (fun instruction made typed => by
      simp only [ssa.lift.constant_instr] at made
      obtain rfl := (Result.ok_injective made).symm
      rfl)
    atomAt later (fun id ty typed => reads.types id ty (prefix_get readyTypes typed))
  have longer := done.grows.length_le
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (atomRow.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim (alloc.vec.Vec.new ssa.ValId) (.Raise abi.EXC_ERROR) (LiftGuard.singletonArgument reason)
        (some target)) := by
    rw [Nat.add_sub_cancel' longer, originalInstrs]
    simp
  obtain ⟨installed, primBody, rowAt, primLowered, primFetched⟩ := fetch_edge_instruction site projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits primAt
  have bound : site.prefixRow.instrs.val.length + (atomRow.instrs.val.length - site.prefixRow.instrs.val.length) <
      ({ { atomRow with instrs := instrs₂ } with term := .Unreachable } : ssa.SsaBlock).instrs.val.length := by
    simp only []
    rw [appended₂]
    simp
    omega
  obtain ⟨landing, landingAt, kindEq⟩ := caughtKind handler outer sourceHandlers _ _ _ _ _ rowAt ⟨_, afterRow, bound⟩
  have bodyEq := caught_raise_lowered primLowered landingAt
  rw [bodyEq] at primFetched
  have raisedInstr : RaiseInstruction runtime program u ⟨.error, .atom abi.ATOM_IF_CLAUSE.val, .nil⟩ (some landing) := by
    refine .caught (op := .raise .error) (values := [.atom abi.ATOM_IF_CLAUSE.val])
      (args := (LiftGuard.singletonArgument reason).val.map (CoreToFullSsa.operand site.entry.params.val))
      (writes := (alloc.vec.Vec.new ssa.ValId).val.map (CoreToFullSsa.slot site.entry.params.val)) ?_ ?_ rfl
    · rw [done.point]; exact primFetched
    · have single : (LiftGuard.singletonArgument reason).val = [reason] := rfl
      rw [single]
      simp [atomRead]
  exact .current run sourceHandlers site.handlers.2.1 raisedInstr kindEq

/-! ### Exception edges are extended rows -/

private theorem mem_after_header {l rest : List ssa.SsaInstr} {x : ssa.SsaInstr}
    (h : CoreToFullSsa.afterReductionHeader l = x :: rest) : ∃ i : Nat, l[i]? = some x := by
  have hm : x ∈ CoreToFullSsa.afterReductionHeader l := by rw [h]; exact List.mem_cons_self ..
  unfold CoreToFullSsa.afterReductionHeader at hm
  exact List.mem_iff_getElem?.mp ((List.dropWhile_suffix _).subset hm)

private theorem reference_landing_none {old : FullSsa.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {dsts args : alloc.vec.Vec ssa.ValId}
    (isCatch : Bool) :
    (LiftSsaExt.Program.reference old).lowerInstr names f base entry
      (.Prim dsts (if isCatch then .CatchValue else .GetException) args none) link = none := by
  cases isCatch <;> simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim]

/-- The reference projection has no exception edge with a handler target: the landing row reads
the exception with a primitive it does not translate. -/
theorem reference_no_handler {core : ssa.SsaProgram} {external : Exports} {old : FullSsa.Program}
    {f : ssa.SsaFunction} {base : Nat} {edge : ssa.BlockId} {target : LiftSsaExt.ExceptionTarget}
    (run : LiftSsaExt.program core external = some (.reference old)) (member : f ∈ core.functions.val)
    (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (handler : CoreToFullSsa.exceptionTarget f base edge = some target) : False := by
  have rows := LiftSsaExt.linked_rows_at run member placed
  have landed : ∀ (row : Nat) (block : ssa.SsaBlock) (rest : List ssa.SsaInstr) dsts args (isCatch : Bool),
      f.blocks.val[row]? = some block →
      CoreToFullSsa.afterReductionHeader block.instrs.val =
        .Prim dsts (if isCatch then .CatchValue else .GetException) args none :: rest → False := by
    intro row block rest dsts args isCatch found head
    obtain ⟨i, at_⟩ := mem_after_header head
    obtain ⟨_, _, _, _, _, bodies⟩ := rows row block found
    obtain ⟨actual, lowered, _⟩ := bodies i _ at_
    rw [reference_landing_none isCatch] at lowered
    cases lowered
  simp only [CoreToFullSsa.exceptionTarget, Option.bind_eq_bind, Option.bind_eq_some_iff] at handler
  obtain ⟨kind, found, _⟩ := handler
  unfold CoreToFullSsa.handlerAt at found
  cases row : f.blocks.val[edge.val]? with
  | none => simp [row] at found
  | some block =>
    simp only [row, Option.bind_eq_bind, Option.bind_some] at found
    split at found
    · rename_i dsts args rest head
      exact landed _ block rest dsts args true row head
    · rename_i dsts args rest head
      exact landed _ block rest dsts args false row head
    · cases term : block.term <;> simp [term] at found
      rename_i dst _
      cases pad : f.blocks.val[dst.val]? with
      | none => simp [pad] at found
      | some landing =>
        simp only [pad, Option.bind_some] at found
        split at found
        · rename_i dsts args rest head
          exact landed _ landing rest dsts args false pad head
        · cases found
    · cases found

/-! ### `raise` (re-raise) -/

/-- The exception `raise Stacktrace, Reason` throws: the class and trace unpacked from the raw
stacktrace, and the reason. -/
def reRaised (raw reason : FullVal) : Exception :=
  ⟨(unpackStacktrace raw).1, reason, (unpackStacktrace raw).2⟩

private theorem in_range_of_lay {a b : FnLift} (lay : a.lay = b.lay) {arg : beam.BeamArg}
    (h : BeamcProofs.Top.LiftReadPrefix.ArgInRange b arg) : BeamcProofs.Top.LiftReadPrefix.ArgInRange a arg := by
  unfold BeamcProofs.Top.LiftReadPrefix.ArgInRange at h ⊢
  rw [lay]
  exact h

/-- **An uncaught `raise` (re-raise, opcode 108) at a placed pair**, from the production dispatch:
both operand reads and the `ReRaise` primitive run on the target, which throws what the source
throws. -/
theorem re_raise_uncaught {runtime : Runtime World} {core : ssa.SsaProgram} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.runtimeRaiseOpcode false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : DispatchReads site after)
    (sourceClear : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    {a b : beam.BeamArg} (args : ins.args.val = [a, b])
    {x y : FullBeam.Src} (decodedA : site.context.src a = some x) (decodedB : site.context.src b = some y)
    {vx vy : FullVal} (valueA : x.read s.frame.regs = some vx) (valueB : y.read s.frame.regs = some vy) :
    RaiseTarget runtime program s t (reRaised vx vy) := by
  have parts := LiftLiteral.runtime_raise_dispatch_emission (raw := false) bytecode opcode dispatch
  simp only [Bool.false_eq_true, ite_false] at parts
  obtain ⟨first, second, stack, reason, readStack, readReason, edge, ready, emitted, firstAt, secondAt,
    read₁, read₂, lookedUp, primRun, closes⟩ := parts
  rw [args] at firstAt secondAt
  obtain rfl := (Option.some.inj firstAt).symm
  obtain rfl := (Option.some.inj secondAt).symm
  have mono₁ := BeamcProofs.Top.LiftReadPrefix.read_mono read₁ site.active
  have active₁ : readStack.cur = some site.current := mono₁.fields.2.2.1.trans site.active
  have mono₂ := BeamcProofs.Top.LiftReadPrefix.read_mono read₂ active₁
  have active₂ : readReason.cur = some site.current := mono₂.fields.2.2.1.trans active₁
  have stackEmpty : readReason.hstack.val = [] := by
    rw [mono₂.fields.2.2.2.2.1, mono₁.fields.2.2.2.2.1]
    exact hstack_empty_of_clear site.handlers sourceClear uncaught
  obtain ⟨rfl, readyEq⟩ := exc_edge_empty lookedUp stackEmpty
  rw [readyEq] at primRun
  have primEmit : FnLift.emit readReason (.Prim (alloc.vec.Vec.new ssa.ValId) .ReRaise
      (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [stack, reason]))) none) = ok emitted := by
    simp only [FnLift.prim0, ssa.lift.effect_primitive, bind_ok] at primRun
    exact primRun
  obtain ⟨emittedEq, emittedBlocks⟩ := LiftLiteral.emit_fields primEmit
  rw [active₂] at emittedBlocks
  obtain ⟨_, instrs, found, updated, appended⟩ := emittedBlocks
  obtain ⟨row₁, rowAt₁, _⟩ := mono₁.row site.prefixRow site.prefixAt
  obtain ⟨row₂, rowAt₂, grown₂⟩ := mono₂.row row₁ rowAt₁
  rw [rowAt₂] at found
  obtain rfl := Option.some.inj found
  have emittedActive : emitted.cur = some site.current := by rw [emittedEq]; exact active₂
  have emittedRow : emitted.blocks.val[site.current.val]? = some { row₂ with instrs } := by
    rw [updated]; simp [(List.getElem?_eq_some_iff.mp rowAt₂).1]
  have originalEq := closed_original site fits dispatch stopAt within emittedActive emittedRow closes
  have originalInstrs : site.original.instrs.val = row₂.instrs.val ++
      [.Prim (alloc.vec.Vec.new ssa.ValId) .ReRaise
        (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [stack, reason]))) none] := by
    rw [originalEq]
    simp only []
    rw [appended]
  have emittedInside := (List.getElem?_eq_some_iff.mp emittedRow).1
  obtain ⟨afterEq, _⟩ := terminate_fields emittedActive emittedInside closes
  have afterTypes : after.val_types = readReason.val_types := by
    rw [afterEq]; change emitted.val_types = _; rw [emittedEq]
  have afterLits : after.new_lits = readReason.new_lits := by
    rw [afterEq]; change emitted.new_lits = _; rw [emittedEq]
  have types₁ : readStack.val_types.val <+: after.val_types.val := by rw [afterTypes]; exact mono₂.types
  have types₂ : readReason.val_types.val <+: after.val_types.val := by rw [afterTypes]
  have lits₁ : readStack.new_lits.val <+: site.lifted.emitted.new_lits.val :=
    mono₂.lits.trans (afterLits ▸ reads.lits)
  have lits₂ : readReason.new_lits.val <+: site.lifted.emitted.new_lits.val := afterLits ▸ reads.lits
  have siteFit : site.state.val_types.val.length < 2 ^ 32 := by
    have := (mono₁.types.trans types₁).length_le; have := reads.valuesFit; omega
  have fit₁ : readStack.val_types.val.length < 2 ^ 32 := by
    have := types₁.length_le; have := reads.valuesFit; omega
  have later₂ : row₂.instrs.val <+: site.original.instrs.val := by rw [originalInstrs]; exact ⟨_, rfl⟩
  have later₁ : row₁.instrs.val <+: site.original.instrs.val := grown₂.trans later₂
  obtain ⟨u₁, ev₁, run₁, done₁, stackRead₁, grows₁⟩ := BeamcProofs.Top.LiftReadPrefix.read_step site projected
    unique fits (BeamcProofs.Top.LiftReadPrefix.ReadDone.start site reads.below) read₁ decodedA valueA
    (reads.inRange ins first bytecode (by rw [args]; simp)) reads.linked lits₁ rowAt₁ later₁
    (fun id ty typed => reads.types id ty (prefix_get types₁ typed)) reads.leaves reads.encodings
    reads.litsFit siteFit
  obtain ⟨u₂, ev₂, run₂, done₂, reasonRead, grows₂⟩ := BeamcProofs.Top.LiftReadPrefix.read_step site projected
    unique fits done₁ read₂ decodedB valueB
    (in_range_of_lay mono₁.fields.2.1 (reads.inRange ins second bytecode (by rw [args]; simp))) reads.linked lits₂
    rowAt₂ later₂ (fun id ty typed => reads.types id ty (prefix_get types₂ typed)) reads.leaves reads.encodings
    reads.litsFit fit₁
  have stackRead : (CoreToFullSsa.operand site.entry.params.val stack).read u₂.frame.regs = some vx := by
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at stackRead₁ ⊢
    rw [grows₂.kept stack grows₁.named]
    exact stackRead₁
  have longer := done₂.grows.length_le
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (row₂.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim (alloc.vec.Vec.new ssa.ValId) .ReRaise
        (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [stack, reason]))) none) := by
    rw [Nat.add_sub_cancel' longer, originalInstrs]
    simp
  obtain ⟨body, translated, fetched⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits primAt
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl)
  have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.Prim (alloc.vec.Vec.new ssa.ValId) .ReRaise
        (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [stack, reason]))) none)
      (CoreToFullSsa.programLink core) =
      some (.prim ⟨.reRaise, [CoreToFullSsa.operand site.entry.params.val stack,
        CoreToFullSsa.operand site.entry.params.val reason], [], none⟩) := rfl
  rw [LiftSsaExt.Program.lower_reference lowered (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl)] at translated
  obtain rfl := Option.some.inj translated
  have raised : RaiseInstruction runtime program u₂ (reRaised vx vy) none := by
    refine .primitive (op := .reference .reRaise) (values := [vx, vy]) (writes := [])
      (args := [CoreToFullSsa.operand site.entry.params.val stack, CoreToFullSsa.operand site.entry.params.val reason])
      ?_ (.reference _ _ _ _) ?_ rfl
    · rw [done₂.point]; exact fetched
    · simp [stackRead, reasonRead]
  exact .saved (run₁.append run₂) sourceClear site.handlers.2.1 raised

/-- `raise` / `raw_raise` with an exception edge that has a handler target lowers to the caught
primitive. -/
theorem caught_runtime_lowered {core : ssa.SsaProgram} {external : Exports} {program : LiftSsaExt.Program}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {raw : Bool}
    {dsts args : alloc.vec.Vec ssa.ValId} {edge : ssa.BlockId} {handler : LiftSsaExt.ExceptionTarget}
    {body : LiftSsaExt.Block}
    (run : LiftSsaExt.program core external = some program) (member : f ∈ core.functions.val)
    (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (lowered : program.lowerInstr (.ofProgram core) f base entry
      (.Prim dsts (if raw then .RawRaise else .ReRaise) args (some edge)) (CoreToFullSsa.programLink core) =
      some body)
    (target : LiftSsaExt.exceptionTarget f base edge = some handler) :
    body = .caughtPrimitive (.reference (if raw then .rawRaise else .reRaise))
      (args.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) handler := by
  cases program with
  | reference old => exact (reference_no_handler run member placed target).elim
  | extended =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    cases found : f.blocks.val[edge.val]? with
    | none =>
      cases raw <;> simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim,
        CoreToFullSsa.Internal.continuation, found] at lowered
    | some row =>
      by_cases empty : row.params.val = []
      · rw [LiftSsaExt.runtime_raise_instruction raw found empty target] at lowered
        exact (Option.some.inj lowered).symm
      · cases raw <;> simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim,
          CoreToFullSsa.Internal.continuation, found, empty] at lowered

/-- **A `raise` (re-raise) inside a handler at a placed pair**, from the production dispatch: both
operand reads run on the target, and the caught `ReRaise` primitive takes the exception edge to
the handler of the source's kind. -/
theorem re_raise_caught {runtime : Runtime World} {core : ssa.SsaProgram} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.runtimeRaiseOpcode false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (reads : DispatchReads site after) (caughtKind : CaughtKindAt site after)
    {handler : Handler} {outer : List Handler}
    (sourceHandlers : s.frame.handlers = handler :: outer) (uncaught : s.frame.caught = none)
    {a b : beam.BeamArg} (args : ins.args.val = [a, b])
    {x y : FullBeam.Src} (decodedA : site.context.src a = some x) (decodedB : site.context.src b = some y)
    {vx vy : FullVal} (valueA : x.read s.frame.regs = some vx) (valueB : y.read s.frame.regs = some vy) :
    RaiseTarget runtime program s t (reRaised vx vy) := by
  have parts := LiftLiteral.runtime_raise_dispatch_emission (raw := false) bytecode opcode dispatch
  simp only [Bool.false_eq_true, ite_false] at parts
  obtain ⟨first, second, stack, reason, readStack, readReason, edge, ready, emitted, firstAt, secondAt,
    read₁, read₂, lookedUp, primRun, closes⟩ := parts
  rw [args] at firstAt secondAt
  obtain rfl := (Option.some.inj firstAt).symm
  obtain rfl := (Option.some.inj secondAt).symm
  have mono₁ := BeamcProofs.Top.LiftReadPrefix.read_mono read₁ site.active
  have active₁ : readStack.cur = some site.current := mono₁.fields.2.2.1.trans site.active
  have mono₂ := BeamcProofs.Top.LiftReadPrefix.read_mono read₂ active₁
  have active₂ : readReason.cur = some site.current := mono₂.fields.2.2.1.trans active₁
  have occupied : readReason.hstack.val ≠ [] := by
    rw [mono₂.fields.2.2.2.2.1, mono₁.fields.2.2.2.2.1]
    intro empty
    have paired := site.handlers.1
    rw [sourceHandlers, uncaught, empty] at paired
    simp at paired
  obtain ⟨readyEq, readyTypes, _, readyRows, readyLonger, edgeNone⟩ := exc_edge_grows lookedUp
  cases edge with
  | none => exact absurd (edgeNone.mp rfl) occupied
  | some target =>
  have primEmit : FnLift.emit ready (.Prim (alloc.vec.Vec.new ssa.ValId) .ReRaise
      (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [stack, reason]))) (some target)) =
      ok emitted := by
    simp only [FnLift.prim0, ssa.lift.effect_primitive, bind_ok] at primRun
    exact primRun
  have readyActive : ready.cur = some site.current := by rw [readyEq]; exact active₂
  obtain ⟨emittedEq, emittedBlocks⟩ := LiftLiteral.emit_fields primEmit
  rw [readyActive] at emittedBlocks
  obtain ⟨_, instrs, found, updated, appended⟩ := emittedBlocks
  have emittedActive : emitted.cur = some site.current := by rw [emittedEq]; exact readyActive
  have emittedInside : site.current.val < emitted.blocks.val.length := by
    rw [updated, List.length_set]; exact (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨afterEq, afterBlocks⟩ := terminate_fields emittedActive emittedInside closes
  have closed : after.cur = none := by rw [afterEq]
  obtain ⟨_, _, suffix⟩ := site.lifted.emitsIn_terminator site.emission site.active stopAt within dispatch closed
  have afterGrows : after.blocks.val.length ≤ site.lifted.emitted.blocks.val.length :=
    (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have afterLen : after.blocks.val.length = emitted.blocks.val.length := by rw [afterBlocks, List.length_set]
  have emittedLen : emitted.blocks.val.length = ready.blocks.val.length := by rw [updated, List.length_set]
  have rowsFit : readReason.blocks.val.length < 2 ^ 32 := by omega
  obtain ⟨row₁, rowAt₁, _⟩ := mono₁.row site.prefixRow site.prefixAt
  obtain ⟨row₂, rowAt₂, grown₂⟩ := mono₂.row row₁ rowAt₁
  have readyRow : ready.blocks.val[site.current.val]? = some row₂ := readyRows rowsFit _ _ rowAt₂
  rw [readyRow] at found
  obtain rfl := Option.some.inj found
  have emittedRow : emitted.blocks.val[site.current.val]? = some { row₂ with instrs } := by
    rw [updated]; simp [(List.getElem?_eq_some_iff.mp readyRow).1]
  have element : emitted.blocks.val[site.current.val]'emittedInside = { row₂ with instrs } := by
    rw [List.getElem?_eq_getElem emittedInside] at emittedRow
    exact Option.some.inj emittedRow
  have afterRow : after.blocks.val[site.current.val]? = some { { row₂ with instrs } with term := .Unreachable } := by
    rw [afterBlocks, List.getElem?_set_self emittedInside, element]
  have originalEq := closed_original site fits dispatch stopAt within emittedActive emittedRow closes
  have originalInstrs : site.original.instrs.val = row₂.instrs.val ++
      [.Prim (alloc.vec.Vec.new ssa.ValId) .ReRaise
        (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [stack, reason]))) (some target)] := by
    rw [originalEq]
    simp only []
    rw [appended]
  have afterTypes : after.val_types = ready.val_types := by
    rw [afterEq]; change emitted.val_types = _; rw [emittedEq]
  have afterLits : after.new_lits = readReason.new_lits := by
    rw [afterEq]; change emitted.new_lits = _; rw [emittedEq]; change ready.new_lits = _; rw [readyEq]
  have types₂ : readReason.val_types.val <+: after.val_types.val := by rw [afterTypes]; exact readyTypes
  have types₁ : readStack.val_types.val <+: after.val_types.val := mono₂.types.trans types₂
  have lits₁ : readStack.new_lits.val <+: site.lifted.emitted.new_lits.val :=
    mono₂.lits.trans (afterLits ▸ reads.lits)
  have lits₂ : readReason.new_lits.val <+: site.lifted.emitted.new_lits.val := afterLits ▸ reads.lits
  have siteFit : site.state.val_types.val.length < 2 ^ 32 := by
    have := (mono₁.types.trans types₁).length_le; have := reads.valuesFit; omega
  have fit₁ : readStack.val_types.val.length < 2 ^ 32 := by
    have := types₁.length_le; have := reads.valuesFit; omega
  have later₂ : row₂.instrs.val <+: site.original.instrs.val := by rw [originalInstrs]; exact ⟨_, rfl⟩
  have later₁ : row₁.instrs.val <+: site.original.instrs.val := grown₂.trans later₂
  obtain ⟨u₁, ev₁, run₁, done₁, stackRead₁, grows₁⟩ := BeamcProofs.Top.LiftReadPrefix.read_step site projected
    unique fits (BeamcProofs.Top.LiftReadPrefix.ReadDone.start site reads.below) read₁ decodedA valueA
    (reads.inRange ins first bytecode (by rw [args]; simp)) reads.linked lits₁ rowAt₁ later₁
    (fun id ty typed => reads.types id ty (prefix_get types₁ typed)) reads.leaves reads.encodings
    reads.litsFit siteFit
  obtain ⟨u₂, ev₂, run₂, done₂, reasonRead, grows₂⟩ := BeamcProofs.Top.LiftReadPrefix.read_step site projected
    unique fits done₁ read₂ decodedB valueB
    (in_range_of_lay mono₁.fields.2.1 (reads.inRange ins second bytecode (by rw [args]; simp))) reads.linked
    lits₂ rowAt₂ later₂ (fun id ty typed => reads.types id ty (prefix_get types₂ typed)) reads.leaves
    reads.encodings reads.litsFit fit₁
  have stackRead : (CoreToFullSsa.operand site.entry.params.val stack).read u₂.frame.regs = some vx := by
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at stackRead₁ ⊢
    rw [grows₂.kept stack grows₁.named]
    exact stackRead₁
  have longer := done₂.grows.length_le
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (row₂.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim (alloc.vec.Vec.new ssa.ValId) .ReRaise
        (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [stack, reason]))) (some target)) := by
    rw [Nat.add_sub_cancel' longer, originalInstrs]
    simp
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨installed, primBody, rowAt, primLowered, primFetched⟩ :=
    fetch_edge_instruction site projected located fits primAt
  have bound : site.prefixRow.instrs.val.length + (row₂.instrs.val.length - site.prefixRow.instrs.val.length) <
      ({ { row₂ with instrs } with term := .Unreachable } : ssa.SsaBlock).instrs.val.length := by
    simp only []
    rw [appended]
    simp
    omega
  obtain ⟨landing, landingAt, kindEq⟩ := caughtKind handler outer sourceHandlers _ _ _ _ _ rowAt ⟨_, afterRow, bound⟩
  have bodyEq := caught_runtime_lowered (raw := false) projected site.lifted.installed located primLowered landingAt
  rw [bodyEq] at primFetched
  have raised : RaiseInstruction runtime program u₂ (reRaised vx vy) (some landing) := by
    refine .caught (op := .reference .reRaise) (values := [vx, vy])
      (args := [CoreToFullSsa.operand site.entry.params.val stack, CoreToFullSsa.operand site.entry.params.val reason])
      (writes := []) ?_ ?_ rfl
    · rw [done₂.point]; exact primFetched
    · simp [stackRead, reasonRead]
  exact .current (run₁.append run₂) sourceHandlers site.handlers.2.1 raised kindEq

end BeamcProofs.Sim.BeamToSsa.LiftTryRaise
