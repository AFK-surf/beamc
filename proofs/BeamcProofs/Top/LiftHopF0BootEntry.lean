import BeamcProofs.Top.LiftHopF0Entry
import BeamcProofs.Sim.BeamToSsa.LiftLinkedSites

/-! **The boot placement (Front C, G2b).** A linked call of a lifted function enters at its base: the
synthetic entry row checks reductions and jumps, with the formal arguments, to the block of the label
after `func_info`. The landing frame is a pending block label for the source frame standing on that
label with the same arguments. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- The compactor's header is a run of runtime checks in front of the moved instructions. -/
theorem header_split (flag : Bool) (instrs : List ssa.SsaInstr) :
    ∃ header, LiftCompaction.headerInstructions flag instrs = header ++ instrs ∧
      ∀ i ∈ header, LiftSsaExt.isRuntimeCheck i = true := by
  unfold LiftCompaction.headerInstructions
  split
  · split
    · exact ⟨[], by simp, by simp⟩
    · exact ⟨[.RedsCheck 1#u32], rfl, by simp⟩
  · exact ⟨[], by simp, by simp⟩

/-- A `mapM` whose every step succeeds succeeds. -/
theorem mapM_some_of {α β : Type} {g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (g a).isSome) → ∃ out, l.mapM g = some out
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    obtain ⟨out, hout⟩ := mapM_some_of (l := l) (fun x m => h x (List.mem_cons_of_mem _ m))
    exact ⟨b :: out, by simp [List.mapM_cons, hb, hout]⟩

/-- A member of the entry parameters has an ABI slot inside them. -/
theorem slot_of_mem {entry : List ssa.ValId} {id : ssa.ValId} (mem : id ∈ entry) :
    CoreToFullSsa.slot entry id < entry.length := by
  unfold CoreToFullSsa.slot
  cases h : entry.idxOf? id with
  | none => exact absurd mem (List.idxOf?_eq_none_iff.mp h)
  | some i => exact (List.idxOf?_eq_some_iff.mp h).1

/-- **The block of the entry label enters with the empty handler stack**: `handler_analysis` seeds it
with the empty stack, and `liveness` keeps the recorded stacks. -/
theorem LinkedLift.entry_stack {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) (width : lifted.start.bstart.val.length ≤ U32.max)
    {label : U32} {b : Usize}
    (read : LiftLiteral.readEntryLabel lifted.input lifted.ready.fi.info_idx = ok label)
    (named : LiftHandlerAnalysis.LabelBlock lifted.ready label b) :
    ∃ st : LiftHandlerAnalysis.Stack, lifted.ready.entry_state.val[b.val]? = some (some st) ∧ st.val = [] := by
  obtain ⟨info, labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, effectsRun, pruneRun,
    handlerRun, liveRun⟩ := lifted.prepared
  have splitEntries : split.entry_state =
      (alloc.vec.Vec.new _ : alloc.vec.Vec (Option LiftHandlerAnalysis.Stack)) := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutShape := LiftEmissionGrowth.Worker.compute_layout_shape split lifted.input _ layoutRun
  have effectsShape : effects = { layout with effs := effects.effs } := by
    unfold FnLift.compute_effects at effectsRun
    obtain ⟨⟨_, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp effectsRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have pruneShape := LiftPreparedFrames.guard_pruning_frame pruneRun
  have fresh : pruned.entry_state.val = [] := by
    rw [pruneShape, effectsShape, layoutShape, splitEntries]
    rfl
  have liveShape : lifted.ready = { handlers with live := lifted.ready.live } := by
    unfold FnLift.liveness at liveRun
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    rw [← Result.ok_injective run]
  have readyTables : analysisTables lifted.ready = analysisTables handlers := by
    rw [liveShape]
    rfl
  have startTables := lifted.startTables.trans readyTables
  have bounds := LiftBoundsFields.analysis_bounds handlerRun
  have starts : lifted.start.bstart = pruned.bstart :=
    (congrArg (fun x => x.2.2.1) startTables).trans (congrArg (fun x => x.1) bounds)
  obtain ⟨handlersShape, _⟩ :=
    LiftHandlerAnalysis.analysis_facts fresh (by rw [← starts]; exact width) handlerRun
  have f1 := congrArg FnLift.fi liveShape
  have f2 := congrArg FnLift.fi handlersShape
  have l1 := congrArg FnLift.label_block liveShape
  have l2 := congrArg FnLift.label_block handlersShape
  have e1 := congrArg FnLift.entry_state liveShape
  have fiEq : pruned.fi = lifted.ready.fi := (f1.trans f2).symm
  have lbEq : pruned.label_block = lifted.ready.label_block := (l1.trans l2).symm
  have esEq : lifted.ready.entry_state = handlers.entry_state := e1
  obtain ⟨t, namedPruned, st, recorded, nil⟩ :=
    LiftF0Rows.analysis_entry fresh (by rw [← starts]; exact width) handlerRun (by rw [fiEq]; exact read)
  have same : t = b := LiftHandlerAnalysis.LabelBlock.unique namedPruned (by
    obtain ⟨n, at', ne, eq⟩ := named
    exact ⟨n, by rw [lbEq]; exact at', ne, eq⟩)
  subst same
  refine ⟨st, ?_, nil⟩
  rw [esEq]
  exact recorded

/-- **The boot placement.** -/
theorem boot_pending {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {entry : U32} {initialized params : FnLift}
    {args : alloc.vec.Vec ssa.ValId} {before scheduled : FnLift} {total : U32}
    (allocated : LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized))
    (arguments : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args))
    (installed : LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len lifted.ready.bstart) = ok before)
    (planned : LiftLiteral.entrySchedule before (alloc.vec.Vec.len lifted.ready.bstart) total 0#usize =
      ok (LiftLiteral.entryScheduleFields scheduled))
    (jump : LiftLiteral.EntryJump lifted.input entry args scheduled lifted.start)
    (stopEq : lifted.stop = alloc.vec.Vec.len lifted.ready.bstart)
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {external : Exports} {program : LiftSsaExt.Program}
    (projected : LiftSsaExt.program core external funIndex = some program)
    {base : Nat} (linked : (CoreToFullSsa.programLink (funIndex := none) core).callee f.id = some (f, base))
    (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    {context : Frontend.Context} (sameModule : context.module = lifted.input.m)
    (functionMod : context.modAtom = f.mod_atom.val)
    (contextOrigin : ∀ src, ProgOf.prog core = some src →
      ∃ i, src.beam.modules.val[i]? = some lifted.input.m ∧
        Frontend.moduleContext src.link lifted.input.m (src.literals i) = some context)
    {spc : Nat} (labelPc : context.offsets[lifted.ready.fi.info_idx.val + 1]? = some spc)
    (nextPc : context.offsets[lifted.ready.fi.info_idx.val + 2]? = some (spc + 1))
    (entryBlock : ∀ label b, LiftLiteral.readEntryLabel lifted.input lifted.ready.fi.info_idx = ok label →
      LiftHandlerAnalysis.LabelBlock lifted.ready label b →
      ∃ index : Usize, lifted.ready.bstart.val[b.val]? = some index ∧
        index.val = lifted.ready.fi.info_idx.val + 1)
    (width : lifted.start.bstart.val.length ≤ U32.max)
    (sized : ∀ blockIn b start, LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, b) →
      LiftLiteral.BlockStarts blockIn b start → LiftFrame.RegistersSized start.1)
    (paramsDistinct : ∀ (r : Nat) row, lifted.emitted.blocks.val[r]? = some row → row.params.val.Nodup)
    (argsWidth : args.val.length ≤ scheduled.lay.nx.val)
    (regsEmpty : ∀ (i : Nat) (id : ssa.ValId), scheduled.regs.val[i]? ≠ some (some id))
    (passed : List FullVal) (enough : args.val.length ≤ passed.length) :
    ∃ reached, LandingPrefix program ⟨⟨f.mod_atom.val, base⟩, fun i => passed[i]?, [], none⟩ reached ∧
      PendingBlockLabel core ⟨⟨f.mod_atom.val, spc⟩, fun i => passed[i]?, [], none⟩ reached := by
  obtain ⟨info, prepared⟩ := lifted.prepared
  obtain ⟨_, _, _, _, blocksEmpty, numbersEmpty, _, _, _, readyFi, _⟩ := LiftF0Split.prepared_frame prepared
  obtain ⟨entryZero, startCur, freshIds, target, args', row, rowAt, rowInstrs, rowTerm,
    blocks', regs', cur', label, started, labelRun, targetRun, infoIdx, startNumbers, startLabels, startLay,
    blankRows, rowParams⟩ :=
    LiftF0Rows.entry_row_start blocksEmpty numbersEmpty allocated arguments installed planned jump
  have tables := LiftStartTables.lift_all_start_tables allocated arguments installed planned jump
  simp only [LiftStartTables.tables, Prod.mk.injEq] at tables
  obtain ⟨_, _, sameStarts, _, sameLabels, sameEntries, sameLay⟩ := tables
  -- the block of the entry label
  obtain ⟨b, named, numbered, targetPresent, edge⟩ := LiftF0Rows.target_edge targetRun
  have namedReady : LiftHandlerAnalysis.LabelBlock lifted.ready label b := by
    obtain ⟨n, at', ne, eq⟩ := named
    refine ⟨n, ?_, ne, eq⟩
    change scheduled.label_block.val[label.val]? = some n at at'
    rw [← startLabels, sameLabels] at at'
    exact at'
  have labelReady : LiftLiteral.readEntryLabel lifted.input lifted.ready.fi.info_idx = ok label := by
    rw [← infoIdx]; exact labelRun
  obtain ⟨index, bstartAt, indexEq⟩ := entryBlock label b labelReady namedReady
  obtain ⟨st, stackAt, stackNil⟩ := lifted.entry_stack width labelReady namedReady
  have numberedStart : lifted.start.ssa_of.val[b.val]? = some target := by
    rw [startNumbers]; exact numbered
  have hi : b.val < lifted.stop.val := by
    rw [stopEq, alloc.vec.Vec.len_val]
    exact (List.getElem?_eq_some_iff.mp bstartAt).1
  obtain ⟨blockIn, cursor, blockOut, next, path, blockStarted, emission, run, nextEq, suffix⟩ :=
    lifted.emits_block hi ⟨target, numberedStart, targetPresent⟩
  obtain ⟨number, label', regs, hstack, numberAt, labelAt', cursorIndex, cursorShape, stackOf⟩ :=
    block_start_shape blockStarted
  have labelAtIn := labelAt'
  have pathFrame := LiftEmissionEffects.function_emission_frame path
  have numberEq : target = number := by
    rw [pathFrame.numbers, numberedStart] at numberAt
    exact Option.some.inj numberAt
  subst numberEq
  have labelEq : label' = index := by
    rw [pathFrame.starts, sameStarts, bstartAt] at labelAt'
    exact (Option.some.inj labelAt').symm
  subst labelEq
  -- sizes
  have noneVal : ssa.verify.NONE.val = 2 ^ 32 - 1 := by
    rw [BeamcProofs.Ssa.none_val]; simp [U32.max, U32.numBits]
  have emittedSmall : lifted.emitted.blocks.val.length < 2 ^ 32 := by omega
  have grownAll := (LiftEmissionGrowth.function_steps_grow lifted.schedule).2.2
  have startSmall : lifted.start.blocks.val.length < 2 ^ 32 := by
    have := grownAll.length_le
    simp only at this
    omega
  have targetPos : 1 ≤ target.val := freshIds startSmall b.val target numberedStart targetPresent
  have fit := lifted.startNumbers startSmall
  have targetInside : target.val < lifted.start.blocks.val.length :=
    fit.1 target (List.mem_of_getElem? numberedStart) targetPresent
  obtain ⟨prefixRow, prefixAtStart⟩ : ∃ r, lifted.start.blocks.val[target.val]? = some r :=
    ⟨_, List.getElem?_eq_getElem targetInside⟩
  have prefixBlank : prefixRow.instrs.val = [] := blankRows target.val prefixRow (by omega) prefixAtStart
  -- the block's row is untouched until the block starts
  have oneStep : LiftCfgSim.FunctionEmissionSteps lifted.input (blockIn, b) (blockOut, next) :=
    .emit .refl ⟨target, by rw [pathFrame.numbers]; exact numberedStart, targetPresent⟩ run nextEq
  have blockInSmall : blockIn.blocks.val.length < 2 ^ 32 := by
    have g1 := (LiftEmissionGrowth.function_steps_grow oneStep).2.2.length_le
    have g2 := (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
    simp only at g1 g2
    omega
  have prefixAt : blockIn.blocks.val[target.val]? = some prefixRow := by
    refine (prefix_keeps_row path prefixAtStart (by simp [startCur]) ?_ blockInSmall).1
    intro c id lt at' same
    subst same
    have := fit.2 c (List.getElem?_eq_some_iff.mp at').1 b.val (List.getElem?_eq_some_iff.mp numberedStart).1
      (by rw [at', numberedStart]) (by rw [at']; intro h; exact targetPresent (Option.some.inj h))
    simp only at lt
    omega
  obtain ⟨original, originalAt, originalParams, _⟩ := grownAll.1 target.val prefixRow prefixAtStart
  -- the entry row survives the schedule and jumps to the block's row
  obtain ⟨kept, _⟩ := schedule_keeps_row lifted.schedule (r := 0#u32) rowAt (by simp [startCur])
    (fun b' id found => by
      intro same
      subst same
      have := freshIds startSmall b' 0#u32 found zero_ne_lift_none
      simp at this)
    emittedSmall
  have kept0 : lifted.emitted.blocks.val[0]? = some row := by simpa using kept
  obtain ⟨edges, succRun, member⟩ := LiftF0Rows.entry_row_successor rowInstrs rowTerm
  have reachTarget : LiftReachability.Reachable lifted.emitted.blocks target.val :=
    .edge .entry ⟨row, edges, target, kept0, succRun, member, rfl⟩
  -- the compacted rows
  obtain ⟨visited, ids, count, size, _, _, marked, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits lifted.compaction
  obtain ⟨dense, moved, final, header, denseAt, rank, remapped, atFinal, _, finalParams, _, body⟩ :=
    retained target.val original originalAt reachTarget
  obtain ⟨id0, moved0, final0, header0, _, rank0, remapped0, atFinal0, _, finalParams0, finalTerm0, body0⟩ :=
    retained 0 row kept0 .entry
  have idZero : id0.val = 0 := by rw [rank0]; simp [LiftNumbering.reachableRank]
  obtain ⟨_, _, instrRun0, termRun0⟩ := remapped0
  rw [rowTerm] at termRun0
  obtain ⟨pad, padAt, termEq⟩ := LiftEdges.remap_jump termRun0
  have padEq : dense = pad := by
    simp only [BeamcProofs.Ssa.deref_val] at padAt
    exact Option.some.inj (denseAt.symm.trans padAt)
  subst padEq
  obtain ⟨width0, rows0⟩ := LiftEdges.remap_instructions instrRun0
  have moved0Instrs : moved0.instrs.val = [.RedsCheck 1#u32] := by
    rw [rowInstrs] at width0 rows0
    obtain ⟨updated, atZero, remapStep⟩ := rows0 0 (.RedsCheck 1#u32) rfl
    rcases remapStep.1 with ⟨_, same⟩ | ⟨_, _, edge', _, _⟩
    · subst same
      match hm : moved0.instrs.val, width0, atZero with
      | [x], _, h => simp at h; rw [h]
    · simp [ssa.verify.instr_edge] at edge'
  have entryAt0 : f.blocks.val[0]? = some final0 := by rw [← idZero]; exact atFinal0
  have entryInstrs : final0.instrs.val = [.RedsCheck 1#u32] := by
    rw [body0, moved0Instrs]; cases header0 <;> rfl
  have onlyReduction : LiftSsaExt.afterReductionHeader final0.instrs.val = [] := by
    rw [entryInstrs]; rfl
  have entryJump : final0.term = .Jump dense args' := by rw [finalTerm0, termEq]
  have entryParamsEq : final0.params = args := by rw [finalParams0]; exact rowParams startSmall
  -- the body row: the compactor's header, then the moved instructions
  obtain ⟨widthMoved, _⟩ := LiftEdges.remap_instructions remapped.2.2.1
  obtain ⟨hdr, hdrSplit, hdrChecks⟩ := header_split header moved.instrs.val
  have finalSplit : final.instrs.val = hdr ++ moved.instrs.val := by rw [body, hdrSplit]
  -- the arguments the entry jump passes are formal arguments
  obtain ⟨slots, slotsAt, argsLen, argsRegs⟩ := LiftCfgSim.lifted_edge_arguments edge
  have bindings := LiftLiteral.start_entry_register_bindings started
  have argMember : ∀ a ∈ args'.val, a ∈ args.val := by
    intro a mem
    obtain ⟨i, iAt⟩ := List.mem_iff_getElem?.mp mem
    have iLt := (List.getElem?_eq_some_iff.mp iAt).1
    obtain ⟨reg, regAt⟩ : ∃ reg, slots.val[i]? = some reg := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have bound := argsRegs i reg a regAt iAt
    change regs'.val[reg.val]? = some (some a) at bound
    rw [bindings] at bound
    split at bound
    · simp only [BeamcProofs.Ssa.deref_val, Option.map_eq_some_iff, Option.some.injEq] at bound
      obtain ⟨a', at', rfl⟩ := bound
      exact List.mem_of_getElem? at'
    · simp only [BeamcProofs.Ssa.deref_val] at bound
      exact absurd bound (regsEmpty _ _)
  have readOk : ∀ a ∈ args'.val,
      ((CoreToFullSsa.operand final0.params.val a).read (fun i => passed[i]?)).isSome := by
    intro a mem
    rw [entryParamsEq]
    have inside := slot_of_mem (argMember a mem)
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  obtain ⟨values, readValues⟩ := mapM_some_of readOk
  have bodyDistinct : final.params.val.Nodup := by
    rw [finalParams]; exact paramsDistinct target.val original originalAt
  obtain ⟨reached, reachedPoint, landing, reachedRegs⟩ :=
    linked_callee_landing projected lifted.installed entryAt0 atFinal onlyReduction entryJump placed
      finalSplit hdrChecks passed values readValues bodyDistinct
  have reachedFields : reached.handlers = [] ∧ reached.caught = none := by
    obtain ⟨_, path'⟩ := landing
    exact path'.frame_fields
  -- registers: the entry's formal arguments, carried along the entry jump into the block
  have argsDistinct : args.val.Nodup := by
    have := paramsDistinct 0 row kept0
    rw [rowParams startSmall] at this
    exact this
  have current := call_entry_register_agreement started (by simpa using argsWidth)
    (by simpa using argsDistinct) regsEmpty passed (by simpa using enough)
  have rel := List.mapM_eq_some_iff_forall₂.mp readValues
  have registers := lifted.entry_registers (state := LiftLiteral.entryWithRegisters scheduled blocks' regs' cur')
    (entry := args.val) (source := fun i => passed[i]?) (target := fun i => passed[i]?) (written := reached.regs)
    (by have h := current; simp only [BeamcProofs.Ssa.deref_val] at h; exact h) (by exact (LiftStartParams.entry_jump_frame jump).symm) edge path blockStarted
    (by rw [pathFrame.numbers]; exact numberedStart) prefixAt (by exact startLay.symm)
    (fun k parameter argument parameterAt argumentAt => by
      obtain ⟨v, vAt⟩ : ∃ v, values[k]? = some v := by
        have := rel.length_eq
        exact ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp argumentAt).1; omega)⟩
      have rv := BeamcProofs.SsaSym.forall₂_getElem? rel argumentAt vAt
      have paramsEq : final.params = prefixRow.params := by rw [finalParams, originalParams]
      have zipMem : (parameter, v) ∈ final.params.val.zip values := by
        rw [paramsEq]
        exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨parameterAt, vAt⟩)
      have written := reachedRegs parameter v zipMem
      rw [entryParamsEq] at written rv
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at rv
      rw [written, rv])
  -- the label instruction at the block start
  obtain ⟨labels, split, _, splitRun, _, _, bstartSplit, _, _, _⟩ := LiftF0Split.prepared_frame prepared
  have atLabels := LiftSplitLabels.split_labels rfl splitRun
  obtain ⟨instruction, codeAt, opcode⟩ := atLabels label' (by
    rw [← bstartSplit]; exact List.mem_of_getElem? bstartAt)
  -- the placement
  have cursorBlocks : cursor.1.blocks = blockIn.blocks := by rw [cursorShape]
  have cursorCur : cursor.1.cur = some target := by rw [cursorShape]
  have cursorStarts : cursor.1.bstart = blockIn.bstart := by rw [cursorShape]
  have cursorStack : cursor.1.hstack = st := by
    rw [cursorShape]
    exact stackOf st (by rw [pathFrame.entries, sameEntries]; exact stackAt)
  obtain ⟨lower, upper⟩ := header_width header moved.instrs.val
  rw [← body, widthMoved] at lower upper
  have hdrLen : hdr.length = final.instrs.val.length - original.instrs.val.length := by
    rw [finalSplit, List.length_append, widthMoved]; omega
  refine ⟨reached, landing, ⟨{
    fn := f
    lifted := lifted
    context := context
    block := b
    bytecode := cursor.2
    state := cursor.1
    base := base
    offset := prefixRow.instrs.val.length + (final.instrs.val.length - original.instrs.val.length)
    current := target
    dense := dense
    original := original
    prefixRow := prefixRow
    row := final
    entry := final0
    visited := visited
    sameModule := sameModule
    sourcePc := by
      show context.offsets[cursor.2.val]? = some (spc + 1)
      rw [cursorIndex, indexEq]; exact nextPc
    emission := emission
    active := cursorCur
    prefixAt := by rw [cursorBlocks]; exact prefixAt
    originalAt := originalAt
    reachable := reachTarget
    visitedWidth := size
    visitedRows := marked
    rank := rank
    sourceMod := functionMod.symm
    functionMod := functionMod
    linked := linked
    rowAt := atFinal
    entryAt := List.head?_eq_getElem?.trans entryAt0
    instructionPrefix := by rw [prefixBlank]; exact List.nil_prefix
    widthLower := lower
    widthUpper := upper
    offsetEq := rfl
    targetPc := by rw [reachedPoint, prefixBlank, ← hdrLen]; simp
    registers := by rw [entryParamsEq]; exact registers
    registerWidth := sized blockIn b cursor path blockStarted
    handlers := by
      refine ⟨?_, reachedFields.1, ?_⟩
      · rw [cursorStack, stackNil]; exact .nil
      · simp [caughtPayload, reachedFields.2]
    contextOrigin := contextOrigin }, label', instruction, by rw [cursorStarts]; exact labelAtIn,
    cursorIndex.symm, by show context.offsets[label'.val]? = some spc; rw [indexEq]; exact labelPc, codeAt,
    by rw [opcode]; unfold beam.opcodes.OP_LABEL; decide⟩⟩

end BeamcProofs.Sim.BeamToSsa.LiftMixed
