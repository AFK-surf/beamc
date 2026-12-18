import BeamcProofs.Top.LiftB0Tuple
import BeamcProofs.Top.LiftHopF0FuncInfo

/-! # Batch 0 widening, `badmatch` (72) (E1, L12)

The lifter reads the operand, appends the constant `badmatch` atom and a `MakeTuple` of the two,
and closes the row with `Raise error` (no enclosing handler). The source raises
`{badmatch, X}` (`SourceRaise.tagged`). On a handler-free state both sides unwind to the same exit:
a stop site, like the `func_info` stop of F0 (`funcInfoStopF0`). -/

namespace BeamcProofs.Top.LiftB0Badmatch

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftReadPrefix (ImmediatesLinked ArgInRange ReadDone)
open scoped BeamcProofs.Sim.BeamToSsa.LiftF0Rows

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

variable {World : Type}

/-- With no enclosing handler, `exc_edge` finds no exception edge and changes nothing. -/
theorem exc_edge_empty {state : FnLift} {input : LiftInput} {index : Usize}
    (empty : state.hstack.val = []) :
    FnLift.exc_edge state input index = ok (.Ok none, state) := by
  unfold FnLift.exc_edge
  have isEmpty : alloc.vec.Vec.is_empty state.hstack = ok true := by
    simp [alloc.vec.Vec.is_empty, empty]
  rw [isEmpty, bind_ok, if_pos rfl]

/-- With no enclosing handler, `raise_error` only rewrites the rows and the cursor. -/
theorem raise_error_shape {state after : FnLift} {input : LiftInput} {index : Usize} {reason : ssa.ValId}
    (empty : state.hstack.val = [])
    (run : FnLift.raise_error state input reason index = ok (.Ok (), after)) :
    ∃ blocks cur, after = { state with blocks := blocks, cur := cur } := by
  unfold FnLift.raise_error at run
  rw [exc_edge_empty empty, bind_ok] at run
  reduce_at run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  reduce_at run
  obtain ⟨⟨sl, back⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  reduce_at run
  obtain ⟨⟨blocks, cur⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  reduce_at run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨_, _, rfl⟩

/-- With no enclosing handler, `raise_error` closes the open row with `Raise error reason`. -/
theorem raise_error_closes {state after : FnLift} {input : LiftInput} {index : Usize} {reason : ssa.ValId}
    {current : U32} {row : ssa.SsaBlock}
    (empty : state.hstack.val = []) (active : state.cur = some current)
    (rowAt : state.blocks.val[current.val]? = some row)
    (run : FnLift.raise_error state input reason index = ok (.Ok (), after)) :
    after.cur = none ∧
      after.blocks.val[current.val]? = some { row with term := .Raise beamc_core.abi.EXC_ERROR reason } := by
  unfold FnLift.raise_error at run
  rw [exc_edge_empty empty, bind_ok] at run
  reduce_at run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  reduce_at run
  obtain ⟨⟨sl, back⟩, hderef, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, alloc.vec.Vec.deref_mut, ok.injEq, Prod.mk.injEq] at hderef
  obtain ⟨rfl, rfl⟩ := hderef
  reduce_at run
  obtain ⟨⟨blocks, cur⟩, fin, run⟩ := (bind_eq_ok _ _ _).mp run
  reduce_at run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have insideRow : current.val < state.blocks.slice.val.length := (List.getElem?_eq_some_iff.mp rowAt).1
  obtain ⟨out, raised, outShape⟩ := LiftEffects.finish_raise_block state.blocks.slice current
    beamc_core.abi.EXC_ERROR reason insideRow
  rw [active, raised] at fin
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  have rowEq : state.blocks.slice.val[current.val] = row := (List.getElem?_eq_some_iff.mp rowAt).2
  refine ⟨rfl, ?_⟩
  change out.val[current.val]? = _
  rw [outShape, List.getElem?_set_self insideRow, rowEq]

/-- **A dispatch that appends rows and closes the row** at a placement: its original form is the
prefix and the appended rows, and the target point past them fetches the linked terminator
(`closed_appended_target` for any number of appended rows). -/
theorem closed_rows_target {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop : Usize} {after : FnLift} {term : ssa.SsaTerm} {extra : List ssa.SsaInstr} {final : ssa.SsaBlock}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (finished : after.cur = none)
    (closedAt : after.blocks.val[site.current.val]? = some final)
    (finalInstrs : final.instrs.val = site.prefixRow.instrs.val ++ extra)
    (finalTerm : final.term = term)
    (fixed : ∀ map : Slice U32, ssa.verify.remap_term term map = ok term) :
    site.original.instrs.val = site.prefixRow.instrs.val ++ extra ∧
    ∃ tail, LiftSsaExt.termBlock site.fn site.base site.entry.params.val term (CoreToFullSsa.programLink core funIndex) =
        some tail ∧ program.fetch { t.point with pc := t.point.pc + extra.length } = some tail := by
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have finalRow := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by rw [finished]; nofun) (List.getElem?_eq_some_iff.mp closedAt).1 bounded
  rw [← finalRow, site.originalAt] at closedAt
  have rawEq := Option.some.inj closedAt
  have rawBody : site.original.instrs.val = site.prefixRow.instrs.val ++ extra := by
    rw [rawEq]; exact finalInstrs
  have rawTerm : site.original.term = term := by rw [rawEq]; exact finalTerm
  refine ⟨rawBody, ?_⟩
  obtain ⟨visited, _, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, mapped, final', header, _, rank, remap, finalAt, _, _, termAt, instructions⟩ :=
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
  have offsetEq : site.offset + extra.length = site.row.instrs.val.length := by
    have := site.offsetEq
    have lower := site.widthLower
    have lengths : site.original.instrs.val.length = site.prefixRow.instrs.val.length + extra.length := by
      rw [rawBody]; simp
    omega
  refine ⟨tail, lowered, ?_⟩
  rw [site.targetPc]
  simp only
  rw [Nat.add_assoc, offsetEq]
  exact fetched

/-- The lifter's handler stack is empty at a placement whose source frame has no handler and no
pending exception (`FrameHandlersAgree`). -/
theorem hstack_empty {ctx : Frontend.Context} {state : FnLift} {s t : Frame}
    (agree : FrameHandlersAgree ctx state s t) (clear : s.handlers = []) (uncaught : s.caught = none) :
    state.hstack.val = [] := by
  obtain ⟨rows, _, _⟩ := agree
  rw [clear, uncaught] at rows
  simp only [Option.map_none, Option.toList_none, List.append_nil] at rows
  have := List.forall₂_nil_left_iff.mp rows
  simpa using this

/-- Reading a parameter slot after writing a different one. -/
theorem read_other {regs : RegFile} {entry : List ssa.ValId} {a b : ssa.ValId} {value : FullVal}
    (different : a ≠ b) :
    (CoreToFullSsa.operand entry a).read (regs.write (CoreToFullSsa.slot entry b) value) =
      (CoreToFullSsa.operand entry a).read regs := by
  have ne : CoreToFullSsa.slot entry b ≠ CoreToFullSsa.slot entry a :=
    fun same => different (CoreToFullSsa.slot_injective entry same).symm
  simp [CoreToFullSsa.operand, FullSsa.Operand.read, RegFile.write, ne]

/-- Reading the parameter slot just written. -/
theorem read_same {regs : RegFile} {entry : List ssa.ValId} {a : ssa.ValId} {value : FullVal} :
    (CoreToFullSsa.operand entry a).read (regs.write (CoreToFullSsa.slot entry a) value) = some value := by
  simp [CoreToFullSsa.operand, FullSsa.Operand.read, RegFile.write]

/-- **A successful tagged fixed raise dispatch** reads the operand, emits the tag constant,
allocates the tuple value, appends the `MakeTuple` row and raises it. -/
theorem tagged_raise_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize} {kind : LiftLiteral.RaiseKind} {tag : U32}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = LiftLiteral.raiseOpcode kind)
    (notIf : kind ≠ .ifEnd) (tagIs : LiftLiteral.raiseTag input.extra kind = ok tag)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ (arg : beam.BeamArg) (v t d : ssa.ValId) (readState tagged allocated emitted : FnLift)
      (ret : alloc.vec.Vec ssa.ValId),
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok arg ∧
      FnLift.read state input arg index = ok (.Ok v, readState) ∧
      FnLift.const_atom_g readState tag = ok (t, tagged) ∧
      FnLift.new_val tagged ssa.ValType.Term = ok (d, allocated) ∧
      ret.val = [t, v] ∧
      FnLift.emit allocated (ssa.SsaInstr.MakeTuple d ret false) = ok emitted ∧
      FnLift.raise_error emitted input d index = ok (.Ok (), after) := by
  obtain ⟨body, skipEq⟩ := LiftLiteral.raise_dispatch_parts found opcode run
  refine ⟨skipEq, ?_⟩
  unfold LiftLiteral.raiseBody at body
  rw [tagIs, bind_ok] at body
  cases kind
  case ifEnd => exact absurd rfl notIf
  all_goals
    obtain ⟨arg, argAt, body⟩ := (bind_eq_ok _ _ _).mp body
    obtain ⟨⟨⟩, next, raised, done⟩ := LiftLiteral.lift_continue_success body
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
    obtain ⟨v, readState, t, tagged, d, allocated, emitted, read, atomRun, allocRun, emitRun, raiseRun⟩ :=
      LiftLiteral.raise_tagged_parts raised
    exact ⟨arg, v, t, d, readState, tagged, allocated, emitted, _, argAt, read, atomRun, allocRun,
      by first
        | rfl
        | simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make, Slice.from_val]
        | (simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]; rfl), emitRun, raiseRun⟩

set_option maxHeartbeats 1600000 in
/-- **A tagged fixed raise stop** (`badmatch` 72, `case_end` 74, `try_case_end` 107, `badrecord` 180).
At a placement on the instruction, on a handler-free state, the source raises `{tag, X}` (`beam`);
the target runs the operand prefix, the tag constant and the `MakeTuple` row and throws the tuple.
Both unwind to the same exit. -/
theorem tagged_raise_stop {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (agree : StatesAgree core program s t)
    {ins : beam.BeamInstr} {arg : beam.BeamArg} {src : FullBeam.Src} {x : FullVal} {stop : Usize}
    {kind : LiftLiteral.RaiseKind} {tag : U32}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.raiseOpcode kind) (notIf : kind ≠ .ifEnd)
    (tagIs : LiftLiteral.raiseTag site.lifted.input.extra kind = ok tag)
    (operands : ins.args.val = [arg])
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (beam : LiftGuard.sourceStep runtime folded s = s.raise ⟨.error, .tuple [.atom tag.val, x], .nil⟩)
    (clear : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (inRange : ArgInRange site.state arg)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime folded s) := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, arg', v, tv, d, readState, tagged, allocated, emitted, ret, argAt, read, atomRun, allocRun, retVal,
    emitRun, raiseRun⟩ := tagged_raise_parts code opcode notIf tagIs dispatch
  have argEq : arg' = arg := Result.ok_injective
    (argAt.symm.trans (LiftB0Tuple.index_usize_of_getElem _ 0#usize _ (by rw [LiftB0Tuple.deref_val]; simp [operands])))
  subst argEq
  -- the read
  have mono := LiftReadPrefix.read_mono read site.active
  obtain ⟨readRow, rowAt, readGrows⟩ := mono.row _ site.prefixAt
  obtain ⟨sameRegs, sameLay, sameCur, _, sameStack, _⟩ := mono.fields
  have readCur : readState.cur = some site.current := sameCur.trans site.active
  -- the successor emission bounds every later state's types and literals
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨keptTypes, keptLits⟩ := site.lifted.emitsIn_kept emission
  -- the handler stack is empty all along
  have emptySite : site.state.hstack.val = [] := hstack_empty site.handlers clear uncaught
  have allocatedShape := LiftRegisters.value_allocation_shape allocRun
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields emitRun
  -- the tag constant: one constant row on the read row
  have taggedShape : tagged = { readState with val_types := tagged.val_types, blocks := tagged.blocks } := by
    unfold FnLift.const_atom_g FnLift.emit_constant at atomRun
    obtain ⟨⟨_, allocated'⟩, fresh, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨_, _, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨emitted', emitRun', atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective atomRun)
    rw [(LiftLiteral.emit_fields emitRun').1, LiftRegisters.value_allocation_shape fresh]
  have tStack : tagged.hstack = readState.hstack := by rw [taggedShape]
  have aStack : allocated.hstack = tagged.hstack := by rw [allocatedShape]
  have eStack : emitted.hstack = allocated.hstack := by rw [emittedShape]
  have emptyE : emitted.hstack.val = [] := by rw [eStack, aStack, tStack, sameStack]; exact emptySite
  obtain ⟨afterBlocks, afterCur', afterShape⟩ := raise_error_shape emptyE raiseRun
  have taggedTypes : tagged.val_types.val = readState.val_types.val ++ [.Term] := by
    unfold FnLift.const_atom_g FnLift.emit_constant at atomRun
    obtain ⟨⟨_, allocated'⟩, fresh, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨_, _, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨emitted', emitRun', atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    have e := Prod.mk.inj (Result.ok_injective atomRun)
    have t1 : emitted'.val_types = allocated'.val_types := by rw [(LiftLiteral.emit_fields emitRun').1]
    rw [← e.2, t1]
    exact LiftB0Tuple.new_val_types fresh
  have afterTypes : after.val_types.val = readState.val_types.val ++ [.Term, .Term] := by
    have e1 : after.val_types = emitted.val_types := by rw [afterShape]
    have e2 : emitted.val_types = allocated.val_types := by rw [emittedShape]
    rw [e1, e2, LiftB0Tuple.new_val_types allocRun, taggedTypes]; simp
  have afterLits : after.new_lits = readState.new_lits := by
    have e1 : after.new_lits = emitted.new_lits := by rw [afterShape]
    have e2 : emitted.new_lits = allocated.new_lits := by rw [emittedShape]
    have e3 : allocated.new_lits = tagged.new_lits := by rw [allocatedShape]
    have e4 : tagged.new_lits = readState.new_lits := by rw [taggedShape]
    rw [e1, e2, e3, e4]
  have readTypes : readState.val_types.val <+: after.val_types.val := by
    rw [afterTypes]; exact List.prefix_append _ _
  have typesPrefix : readState.val_types.val <+: site.fn.val_types.val := by
    rw [site.lifted.types]; exact readTypes.trans keptTypes
  have litsKept : readState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← afterLits]; exact keptLits
  have readFit : readState.val_types.val.length < 2 ^ 32 := site.lifted.values_fit typesPrefix
  obtain ⟨c, row2, made, _, _, tVal, row2At, row2Instrs⟩ :=
    LiftReadPrefix.emit_constant_shape (by unfold FnLift.const_atom_g at atomRun; exact atomRun) readFit readCur rowAt
  simp only [ssa.lift.constant_instr] at made
  obtain rfl := (Result.ok_injective made).symm
  have taggedFit : tagged.val_types.val.length < 2 ^ 32 := by
    have : tagged.val_types.val <+: site.fn.val_types.val := by
      rw [site.lifted.types]
      refine List.IsPrefix.trans ?_ keptTypes
      rw [afterTypes, taggedTypes]
      exact ⟨[.Term], by simp⟩
    exact site.lifted.values_fit this
  have dVal := (LiftReadPrefix.new_val_shape allocRun taggedFit).2.2
  have taggedLen : tagged.val_types.val.length = readState.val_types.val.length + 1 := by
    rw [taggedTypes]; simp
  -- the closed row
  have tCur : tagged.cur = readState.cur := by rw [taggedShape]
  have aCur : allocated.cur = tagged.cur := by rw [allocatedShape]
  have allocatedCur : allocated.cur = some site.current := aCur.trans (tCur.trans readCur)
  rw [allocatedCur] at emittedBlocks
  obtain ⟨row2', instrs3, found3, updated3, appended3⟩ := emittedBlocks
  have aBlocks : allocated.blocks = tagged.blocks := by rw [allocatedShape]
  rw [aBlocks, row2At] at found3
  obtain rfl := Option.some.inj found3
  have eCur : emitted.cur = allocated.cur := by rw [emittedShape]
  have inside3 := (List.getElem?_eq_some_iff.mp row2At).1
  have row3At : emitted.blocks.val[site.current.val]? = some { row2 with instrs := instrs3 } := by
    rw [updated3, aBlocks]; simp [inside3]
  obtain ⟨finished, closedAt⟩ := raise_error_closes emptyE (eCur.trans allocatedCur) row3At raiseRun
  obtain ⟨readExtra, readEq⟩ := readGrows
  have finalInstrs : ({ { row2 with instrs := instrs3 } with term := .Raise beamc_core.abi.EXC_ERROR d } :
      ssa.SsaBlock).instrs.val = site.prefixRow.instrs.val ++
        (readExtra ++ [.ConstAtom tv tag, .MakeTuple d ret false]) := by
    show instrs3.val = _
    rw [appended3, row2Instrs, ← readEq]
    simp
  obtain ⟨rawBody, tail, lowered, tailAt⟩ := closed_rows_target site projected unique rowsFit stopAt within dispatch
    finished closedAt finalInstrs rfl (fun _ => rfl)
  have later : readRow.instrs.val <+: site.original.instrs.val := by
    rw [rawBody, ← readEq]; exact ⟨_, List.append_assoc _ _ _⟩
  -- the operand prefix
  obtain ⟨ready, pre, done, vRead, grows⟩ := LiftReadPrefix.read_step (runtime := runtime) site projected unique rowsFit
    (LiftReadPrefix.ReadDone.start site) read decoded value inRange linked litsKept rowAt later
    (types_kept_of_prefix typesPrefix) site.lifted.fits.2 (by have := mono.types.length_le; omega)
  have vNamed := grows.named
  have vt : v ≠ tv := fun same => by rw [same] at vNamed; omega
  have vd : v ≠ d := fun same => by rw [same] at vNamed; omega
  have td : tv ≠ d := fun same => by rw [same] at tVal; omega
  -- the tag row and the tuple row on the target
  have longer : site.prefixRow.instrs.val.length ≤ readRow.instrs.val.length := by
    rw [← readEq]; simp
  have readLen : readRow.instrs.val.length - site.prefixRow.instrs.val.length = readExtra.length := by
    rw [← readEq]; simp
  have constOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + readExtra.length]? =
      some (.ConstAtom tv tag) := by
    rw [rawBody]; simp
  have tupleOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + (readExtra.length + 1)]? =
      some (.MakeTuple d ret false) := by
    rw [rawBody]; simp
  have constLowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.ConstAtom tv tag) (CoreToFullSsa.programLink core funIndex) =
      some (.prim ⟨.move, [.constant (.atom tag.val)],
        [CoreToFullSsa.slot site.entry.params.val tv], none⟩) := rfl
  have tupleLowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.MakeTuple d ret false) (CoreToFullSsa.programLink core funIndex) =
      some (.prim ⟨.makeTuple, ret.val.map (CoreToFullSsa.operand site.entry.params.val),
        [CoreToFullSsa.slot site.entry.params.val d], none⟩) := rfl
  obtain ⟨constBody, constTranslated, constAt⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit constOriginal rfl
  rw [LiftSsaExt.Program.lower_reference constLowered rfl] at constTranslated
  obtain rfl := (Option.some.inj constTranslated).symm
  obtain ⟨tupleBody, tupleTranslated, tupleAt⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit tupleOriginal rfl
  rw [LiftSsaExt.Program.lower_reference tupleLowered rfl] at tupleTranslated
  obtain rfl := (Option.some.inj tupleTranslated).symm
  have readyPoint : ready.frame.point = { t.frame.point with pc := t.frame.point.pc + readExtra.length } := by
    rw [done.point, readLen]
  let atomB : FullVal := .atom tag.val
  let regs1 := ready.frame.regs.write (CoreToFullSsa.slot site.entry.params.val tv) atomB
  have p1 : LiftBranchTrace.Prefix runtime program ready (ready.advance.withRegs regs1) [] :=
    LiftBranchTrace.Prefix.primitive (values := [atomB]) (results := [atomB])
      (by rw [readyPoint]; exact constAt) (.reference _ _ _ _) (by simp [FullSsa.Operand.read] <;> rfl)
      (by simp [LiftSsaExt.Primitive.eval, Prim.eval] <;> rfl) (by simp [FullSsa.bindResults, regs1])
  let ready1 := ready.advance.withRegs regs1
  let tuple : FullVal := .tuple [atomB, x]
  let regs2 := ready1.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d) tuple
  have argsRead : (ret.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
      (FullSsa.Operand.read ready1.frame.regs) = some [atomB, x] := by
    rw [retVal]
    have r1 : (CoreToFullSsa.operand site.entry.params.val tv).read ready1.frame.regs = some atomB := read_same
    have r2 : (CoreToFullSsa.operand site.entry.params.val v).read ready1.frame.regs = some x := by
      show (CoreToFullSsa.operand site.entry.params.val v).read regs1 = _
      rw [read_other vt]; exact vRead
    simp [r1, r2]
  have p2 : LiftBranchTrace.Prefix runtime program ready1 (ready1.advance.withRegs regs2) [] :=
    LiftBranchTrace.Prefix.primitive (values := [atomB, x]) (results := [tuple])
      (by
        have : ready1.frame.point = { t.frame.point with pc := t.frame.point.pc + (readExtra.length + 1) } := by
          show ({ ready.frame.point with pc := ready.frame.point.pc + 1 } : Point) = _
          rw [readyPoint]
          all_goals (congr 1 <;> omega)
        rw [this]; exact tupleAt)
      (.reference _ _ _ _) argsRead
      (by simp [LiftSsaExt.Primitive.eval, Prim.eval] <;> rfl) (by simp [FullSsa.bindResults, regs2])
  let ready2 := ready1.advance.withRegs regs2
  have tailShape : tail = .reference (.control (.throwException .error
      (CoreToFullSsa.operand site.entry.params.val d) (.constant .nil))) := by
    simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.exceptionClass, beamc_core.abi.EXC_ERROR] at lowered
    exact lowered.symm
  rw [tailShape] at tailAt
  have throwAt : program.fetch ready2.frame.point = some (.reference (.control
      (.throwException .error (CoreToFullSsa.operand site.entry.params.val d) (.constant .nil)))) := by
    have : ready2.frame.point = { t.frame.point with pc := t.frame.point.pc +
        (readExtra ++ ([.ConstAtom tv tag, .MakeTuple d ret false] : List ssa.SsaInstr)).length } := by
      show ({ ready.frame.point with pc := ready.frame.point.pc + 1 + 1 } : Point) = _
      rw [readyPoint]
      simp only [List.length_append, List.length_cons, List.length_nil]
      all_goals (congr 1 <;> omega)
    rw [this]; exact tailAt
  have reasonRead : (CoreToFullSsa.operand site.entry.params.val d).read ready2.frame.regs = some tuple := read_same
  have targetClear : t.frame.handlers = [] := site.handlers.2.1
  have target : LiftBranchTrace.RaiseTarget runtime program s t ⟨.error, tuple, .nil⟩ :=
    .saved ((pre.append p1).append p2) clear targetClear (.terminal throwAt reasonRead rfl)
  obtain ⟨tr, fin, exits⟩ := LiftF0Sites.unwind_done s.process ⟨.error, tuple, .nil⟩ s.stack s.frame
    clear stackClear
  have finished' : LiftGuard.sourceStep runtime folded s = .done tr fin := beam.trans exits
  rw [finished']
  exact LiftF0Sites.raise_step_exit beam target agree finished'

/-- **A successful `badmatch` (72) dispatch** reads the operand, emits the tag constant, allocates
the tuple value, appends the `MakeTuple` row and raises it (`tagged_raise_parts` at `badMatch`). -/
theorem badmatch_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 72#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ (arg : beam.BeamArg) (v t d : ssa.ValId) (readState tagged allocated emitted : FnLift)
      (ret : alloc.vec.Vec ssa.ValId),
      Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok arg ∧
      FnLift.read state input arg index = ok (.Ok v, readState) ∧
      FnLift.const_atom_g readState beamc_core.abi.ATOM_BADMATCH = ok (t, tagged) ∧
      FnLift.new_val tagged ssa.ValType.Term = ok (d, allocated) ∧
      ret.val = [t, v] ∧
      FnLift.emit allocated (ssa.SsaInstr.MakeTuple d ret false) = ok emitted ∧
      FnLift.raise_error emitted input d index = ok (.Ok (), after) :=
  tagged_raise_parts (kind := .badMatch) found opcode nofun rfl run

set_option maxHeartbeats 1600000 in
/-- **L12: the `badmatch` (72) stop.** At a placement on `badmatch`, on a handler-free state, the
source raises `{badmatch, X}`; the target runs the operand prefix, the tag constant and the
`MakeTuple` row and throws the tuple. Both unwind to the same exit (`tagged_raise_stop` at
`badMatch`). -/
theorem badmatch_stop {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (agree : StatesAgree core program s t)
    {ins : beam.BeamInstr} {arg : beam.BeamArg} {src : FullBeam.Src} {x : FullVal} {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 72)
    (operands : ins.args.val = [arg])
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (fetched : folded.fetch s.frame.point = some (.raise (.tagged beamc_core.abi.ATOM_BADMATCH.val src)))
    (clear : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (inRange : ArgInRange site.state arg)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime folded s) :=
  tagged_raise_stop (kind := .badMatch) site projected unique rowsFit agree code
    (UScalar.eq_of_val_eq (by simpa [LiftLiteral.raiseOpcode] using opcode)) nofun rfl operands decoded value
    (LiftBranchTrace.RaiseSource.fixed fetched (by simp [LiftGuard.SourceRaise.reason, value])).run
    clear uncaught stackClear inRange linked stopAt within

end BeamcProofs.Top.LiftB0Badmatch
