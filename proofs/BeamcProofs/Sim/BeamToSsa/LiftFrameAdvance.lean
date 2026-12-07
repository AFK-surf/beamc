import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- The production dispatcher only appends to the active row. -/
theorem FramePlacement.row_grows {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t)
    {skip : Usize} {after : FnLift} {nextRow : ssa.SsaBlock}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (nextAt : after.blocks.val[site.current.val]? = some nextRow) :
    site.prefixRow.instrs.val <+: nextRow.instrs.val := by
  obtain ⟨grown, found, _, body⟩ := (LiftEmissionGrowth.lift_instr_grows dispatch).rows.1 _ _ site.prefixAt
  obtain rfl := Option.some.inj (found.symm.trans nextAt)
  exact body

/-- The production dispatcher at a live placement keeps emitting into the same
row. The successor bytecode is then placed in the same retained block, after
the instructions this dispatch appended. The caller supplies the successor's
source position and the register and handler relations for the new compiler
state. -/
noncomputable def FramePlacement.advance {core : ssa.SsaProgram} {s t s' t' : Frame}
    (site : FramePlacement core s t) {skip stop next : Usize} {after : FnLift}
    {nextRow : ssa.SsaBlock}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (step : next.val = site.bytecode.val + 1 + skip.val)
    (active : after.cur = some site.current)
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (sourcePc : site.context.offsets[next.val]? = some s'.point.pc)
    (sourceMod : s'.point.modAtom = s.point.modAtom)
    (targetPc : t'.point =
      { t.point with pc := t.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) })
    (registers : LiftFrame.RegistersAgree after site.entry.params.val s'.regs t'.regs)
    (registerWidth : LiftFrame.RegistersSized after)
    (handlers : FrameHandlersAgree site.context after s' t') :
    FramePlacement core s' t' :=
  have emission : site.lifted.emitsIn site.block next after := by
    obtain ⟨index, width, emission⟩ :=
      site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
    obtain rfl : next = index := UScalar.eq_of_val_eq (step.trans width.symm)
    exact emission
  { site with
    bytecode := next
    state := after
    offset := site.offset + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length)
    prefixRow := nextRow
    sourcePc := sourcePc
    emission := emission
    active := active
    prefixAt := nextAt
    sourceMod := sourceMod.trans site.sourceMod
    instructionPrefix := by
      obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
      obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
      exact body
    offsetEq := by
      have longer := (site.row_grows dispatch nextAt).length_le
      rw [site.offsetEq]
      omega
    targetPc := by
      rw [targetPc, site.targetPc]
      simp only [Nat.add_assoc]
    registers := registers
    registerWidth := registerWidth
    handlers := handlers }

private theorem arithmetic_bif {dst lhs rhs : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    (arguments : args.val = [lhs, rhs]) (kind : ssa.lift.ArithmeticOp) :
    ssa.lift.bif_instr dst 0#u32 0#u32 args none (some kind) = ok (LiftControl.arithmeticInstr dst lhs rhs kind) := by
  have first : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) args 0#usize = ok lhs := by
    rw [alloc.vec.Vec.index_slice_index]
    simp [alloc.vec.Vec.index_usize, arguments]
  have second : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) args 1#usize = ok rhs := by
    rw [alloc.vec.Vec.index_slice_index]
    simp [alloc.vec.Vec.index_usize, arguments]
  cases kind <;> simp [ssa.lift.bif_instr, LiftControl.arithmeticInstr, first, second]

/-- An edge-free instruction that the production dispatcher appends to the
active row is fetched at the live target position, as the production linker
lowers it. -/
theorem FramePlacement.appended_fetch {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop : Usize} {after : FnLift} {nextRow : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {body : FullSsa.Block}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (appended : nextRow.instrs.val = site.prefixRow.instrs.val ++ [instruction])
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    (lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink core) = some body) :
    program.fetch t.point = some (.reference body) := by
  obtain ⟨_, _, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, ⟨rest, complete⟩⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have inOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? = some instruction := by
    rw [← complete, appended, List.append_assoc]
    simp
  obtain ⟨actual, translated, fetched⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits inOriginal noEdge
  rw [LiftSsaExt.Program.lower_reference lowered noEdge] at translated
  rw [← (Option.some.inj translated)] at fetched
  simpa using fetched

/-- A production arithmetic dispatch at a live placement is a covered local
step. The target instruction and the successor placement come from the actual
emission; the caller supplies the operand reads and the new register relation. -/
theorem FramePlacement.arithmetic_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop next : Usize} {after : FnLift} {nextRow : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {kind : ssa.lift.ArithmeticOp} {dst lhs rhs : ssa.ValId}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (step : next.val = site.bytecode.val + 1 + skip.val) (active : after.cur = some site.current)
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (appended : nextRow.instrs.val = site.prefixRow.instrs.val ++ [instruction])
    (shape : instruction = LiftControl.arithmeticInstr dst lhs rhs kind) (typed : site.fn.val_types.val[dst.val]? = some .Term)
    {src : List FullBeam.Src} {sourceDst : Nat} {left right : Int}
    (sourceAt : source.fetch s.frame.point =
      some (.reference (.exec (LiftControl.arithmeticPrim kind) src [sourceDst])))
    (sourceRead : src.mapM (FullBeam.Src.read s.frame.regs) = some [.int left, .int right])
    (targetRead : [CoreToFullSsa.operand site.entry.params.val lhs, CoreToFullSsa.operand site.entry.params.val rhs].mapM
      (FullSsa.Operand.read t.frame.regs) = some [.int left, .int right])
    (sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1))
    (registers : LiftFrame.RegistersAgree after site.entry.params.val
      (s.frame.regs.write sourceDst (LiftControl.arithmeticValue left right kind))
      (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) (LiftControl.arithmeticValue left right kind)))
    (registerWidth : LiftFrame.RegistersSized after)
    (handlers : FrameHandlersAgree site.context after
      (s.advance.withRegs (s.frame.regs.write sourceDst (LiftControl.arithmeticValue left right kind))).frame
      (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst)
        (LiftControl.arithmeticValue left right kind))).frame) :
    LocalStepSite runtime source program s t site (some 1) :=
  .arithmetic kind sourceAt
    (site.appended_fetch projected unique fits stopAt within dispatch nextAt appended
      (by rw [shape]; cases kind <;> rfl)
      (LiftControl.arithmetic_projection site.fn site.base site.entry.params.val (CoreToFullSsa.programLink core)
        dst lhs rhs 0#u32 0#u32 (alloc.vec.Vec.from [lhs, rhs] (by scalar_tac)) kind instruction
        (shape ▸ arithmetic_bif rfl kind) rfl typed))
    sourceRead targetRead
    ⟨site.advance stopAt within dispatch step active nextAt sourcePc rfl
      (by simp [State.advance, State.atPc, State.withRegs, appended]) registers registerWidth handlers⟩

/-- A production small-integer constant at a live placement is a covered
literal move. The target instruction and the successor placement come from
the actual emission; the caller supplies the new register relation. -/
theorem FramePlacement.small_literal_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop next : Usize} {after : FnLift} {nextRow : ssa.SsaBlock} {dst : ssa.ValId} {integer : I64}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (step : next.val = site.bytecode.val + 1 + skip.val) (active : after.cur = some site.current)
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (appended : nextRow.instrs.val = site.prefixRow.instrs.val ++ [.ConstSmall dst integer])
    (typed : site.fn.val_types.val[dst.val]? = some .Term) {sourceDst : Nat}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .move [.lit (.int integer.val)] [sourceDst])))
    (sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1))
    (registers : LiftFrame.RegistersAgree after site.entry.params.val (s.frame.regs.write sourceDst (.int integer.val))
      (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) (.int integer.val)))
    (registerWidth : LiftFrame.RegistersSized after)
    (handlers : FrameHandlersAgree site.context after (s.advance.withRegs (s.frame.regs.write sourceDst (.int integer.val))).frame
      (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) (.int integer.val))).frame) :
    LocalStepSite runtime source program s t site (some 1) :=
  .literalMove sourceAt
    (site.appended_fetch projected unique fits stopAt within dispatch nextAt appended rfl
      (CoreToFullSsa.instr_term_small typed))
    ⟨site.advance stopAt within dispatch step active nextAt sourcePc rfl
      (by simp [State.advance, State.atPc, State.withRegs, appended]) registers registerWidth handlers⟩

/-- A production jump edge enters the destination block with its initial
compiler state. The edge passes the current binding of every parameter
register, and the target writes those values to the parameter slots, so the
unchanged source registers agree with the new target registers. -/
theorem block_entry_registers {state blockIn : FnLift} {start : FnLift × Usize} {input : LiftInput}
    {dest index : Usize} {arguments : alloc.vec.Vec ssa.ValId} {entry : List ssa.ValId}
    {source target written : RegFile} {id : U32} {row : ssa.SsaBlock} {slots : alloc.vec.Vec U32}
    (current : LiftFrame.RegistersAgree state entry source target)
    (edge : FnLift.edge_args state input dest none index = ok (.Ok arguments))
    (started : LiftLiteral.BlockStarts blockIn dest start)
    (numbered : blockIn.ssa_of.val[dest.val]? = some id) (atRow : blockIn.blocks.val[id.val]? = some row)
    (atSlots : blockIn.param_regs.val[dest.val]? = some slots) (distinct : slots.val.Nodup)
    (sameSlots : state.param_regs.val[dest.val]? = some slots) (sameLayout : blockIn.lay = state.lay)
    (writes : ∀ (k : Nat) parameter argument, row.params.val[k]? = some parameter →
      arguments.val[k]? = some argument →
      written (CoreToFullSsa.slot entry parameter) = target (CoreToFullSsa.slot entry argument)) :
    LiftFrame.RegistersAgree start.1 entry source written := by
  obtain ⟨layout, _, reverse⟩ := LiftLiteral.block_start_registers started numbered atRow atSlots distinct
  obtain ⟨registers, recorded, width, bound⟩ := LiftCfgSim.lifted_edge_arguments edge
  obtain rfl := Option.some.inj (recorded.symm.trans sameSlots)
  have through (position : Nat) (parameter : ssa.ValId)
      (found : start.1.regs.val[position]? = some (some parameter)) :
      ∃ argument, state.regs.val[position]? = some (some argument) ∧
        written (CoreToFullSsa.slot entry parameter) = target (CoreToFullSsa.slot entry argument) := by
    obtain ⟨k, slot, rfl, slotAt, parameterAt⟩ := reverse position parameter found
    have inside : k < arguments.val.length := by
      rw [width]
      exact (List.getElem?_eq_some_iff.mp slotAt).1
    obtain ⟨argument, argumentAt⟩ : ∃ argument, arguments.val[k]? = some argument :=
      ⟨_, List.getElem?_eq_getElem inside⟩
    exact ⟨argument, bound k slot argument slotAt argumentAt, writes k parameter argument parameterAt argumentAt⟩
  unfold LiftFrame.RegistersAgree
  rw [layout, sameLayout]
  constructor
  · intro i inside parameter found
    obtain ⟨argument, before, moved⟩ := through i parameter found
    rw [moved]
    exact current.1 i inside argument before
  · intro i inside parameter found
    obtain ⟨argument, before, moved⟩ := through _ parameter found
    rw [moved]
    exact current.2 i inside argument before

/-- Within a production lift, the block parameter registers are those of the
schedule start, which lists each block's registers without repetition. So the
entry relation needs only the jump state, the edge and the destination start. -/
theorem LinkedLift.entry_registers {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {state blockIn : FnLift} {start : FnLift × Usize}
    {dest index : Usize} {arguments : alloc.vec.Vec ssa.ValId} {entry : List ssa.ValId}
    {source target written : RegFile} {id : U32} {row : ssa.SsaBlock}
    (current : LiftFrame.RegistersAgree state entry source target)
    (stateRows : state.param_regs = lifted.start.param_regs)
    (edge : FnLift.edge_args state lifted.input dest none index = ok (.Ok arguments))
    (path : LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, dest))
    (started : LiftLiteral.BlockStarts blockIn dest start)
    (numbered : blockIn.ssa_of.val[dest.val]? = some id) (atRow : blockIn.blocks.val[id.val]? = some row)
    (stateLay : state.lay = lifted.start.lay)
    (writes : ∀ (k : Nat) parameter argument, row.params.val[k]? = some parameter →
      arguments.val[k]? = some argument →
      written (CoreToFullSsa.slot entry parameter) = target (CoreToFullSsa.slot entry argument)) :
    LiftFrame.RegistersAgree start.1 entry source written := by
  have sameLayout : blockIn.lay = state.lay := (LiftEmissionGrowth.function_steps_grow path).1.trans stateLay.symm
  obtain ⟨slots, recorded, _, _⟩ := LiftCfgSim.lifted_edge_arguments edge
  have blockRows := (LiftEmissionGrowth.function_steps_frame path).1
  have atSlots : blockIn.param_regs.val[dest.val]? = some slots := by
    rw [show blockIn.param_regs = state.param_regs from blockRows.trans stateRows.symm]
    exact recorded
  have distinct : slots.val.Nodup := by
    rw [stateRows] at recorded
    exact lifted.startSlots slots (List.mem_of_getElem? recorded)
  exact block_entry_registers current edge started numbered atRow atSlots distinct recorded sameLayout writes

private theorem foldl_write_other {pairs : List (Nat × FullVal)} {regs : RegFile} {slot : Nat}
    (absent : slot ∉ pairs.map Prod.fst) :
    pairs.foldl (fun rs (slot, value) => rs.write slot value) regs slot = regs slot := by
  induction pairs generalizing regs with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    simp only [List.foldl_cons]
    rw [ih absent.2]
    simp [RegFile.write, Ne.symm absent.1]

private theorem foldl_write_at {pairs : List (Nat × FullVal)} {regs : RegFile}
    (distinct : (pairs.map Prod.fst).Nodup) {k slot : Nat} {value : FullVal}
    (found : pairs[k]? = some (slot, value)) :
    pairs.foldl (fun rs (slot, value) => rs.write slot value) regs slot = some value := by
  induction pairs generalizing regs k with
  | nil => cases found
  | cons head rest ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    simp only [List.foldl_cons]
    rcases k with _ | k
    · obtain rfl := Option.some.inj found
      rw [foldl_write_other distinct.1]
      simp [RegFile.write]
    · exact ih distinct.2 found

private theorem edge_reads {edges : List (Nat × FullSsa.Operand)} {regs : RegFile}
    {values : List (Nat × FullVal)}
    (read : edges.mapM (fun (slot, value) => (value.read regs).map (slot, ·)) = some values) :
    values.map Prod.fst = edges.map Prod.fst ∧
      ∀ (k slot : Nat) operand, edges[k]? = some (slot, operand) →
        ∃ value, operand.read regs = some value ∧ values[k]? = some (slot, value) := by
  induction edges generalizing values with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at read
    subst values
    exact ⟨rfl, fun _ _ _ found => nomatch found⟩
  | cons head rest ih =>
    obtain ⟨slot, operand⟩ := head
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at read
    cases first : operand.read regs with
    | none => simp [first] at read
    | some value =>
      cases tail : rest.mapM (fun (slot, value) => (value.read regs).map (slot, ·)) with
      | none => simp [first, tail] at read
      | some others =>
        simp only [first, tail, Option.map_some, Option.bind_some, Option.some.injEq] at read
        subst values
        obtain ⟨names, later⟩ := ih tail
        refine ⟨by simp [names], fun k slot' operand' found => ?_⟩
        rcases k with _ | k
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
          exact ⟨value, first, rfl⟩
        · exact later k slot' operand' found

/-- The target of a linked edge writes each destination parameter slot with
the value its argument had before the edge. -/
theorem edge_entry_writes {entry params args : List ssa.ValId} {regs : RegFile} {values : List (Nat × FullVal)}
    (distinct : params.Nodup) (length : params.length = args.length)
    (read : ((params.zip args).map fun (dst, arg) => (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg)).mapM
      (fun (slot, value) => (value.read regs).map (slot, ·)) = some values) :
    ∀ (k : Nat) parameter argument, params[k]? = some parameter → args[k]? = some argument →
      values.foldl (fun rs (slot, value) => rs.write slot value) regs (CoreToFullSsa.slot entry parameter) =
        regs (CoreToFullSsa.slot entry argument) := by
  obtain ⟨names, reads⟩ := edge_reads read
  intro k parameter argument parameterAt argumentAt
  have paired : ((params.zip args).map fun (dst, arg) =>
      (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg))[k]? =
      some (CoreToFullSsa.slot entry parameter, CoreToFullSsa.operand entry argument) := by
    simp [List.getElem?_zip_eq_some, parameterAt, argumentAt]
  obtain ⟨value, operandRead, valueAt⟩ := reads k _ _ paired
  have unique : (values.map Prod.fst).Nodup := by
    rw [names, List.map_map]
    have zipped : (params.zip args).map (Prod.fst ∘ fun (dst, arg) =>
        (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg)) =
        params.map (CoreToFullSsa.slot entry) := by
      rw [show (Prod.fst ∘ fun (x : ssa.ValId × ssa.ValId) =>
          (CoreToFullSsa.slot entry x.1, CoreToFullSsa.operand entry x.2)) =
          CoreToFullSsa.slot entry ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip (by omega)]
    rw [zipped]
    exact List.Nodup.map (fun _ _ same => CoreToFullSsa.slot_injective entry same) distinct
  rw [foldl_write_at unique valueAt]
  simpa [CoreToFullSsa.operand, FullSsa.Operand.read] using operandRead.symm

end BeamcProofs.Sim.BeamToSsa.LiftMixed
