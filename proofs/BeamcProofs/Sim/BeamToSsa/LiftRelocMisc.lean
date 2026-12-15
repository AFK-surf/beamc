import BeamcProofs.Sim.BeamToSsa.LiftRelocCallFrame
import BeamcProofs.Sim.BeamToSsa.LiftFuncInfoDispatch

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted

private def replaceTupleElement (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (index : Usize) : LiftResult Unit := do
  let source ← Slice.index_usize args 0#usize
  continueLift (FnLift.read state input source index) fun value ready => do
    let dest ← Slice.index_usize args 1#usize
    continueLift (FnLift.read ready input dest index) fun tuple ready => do
      let slot ← Slice.index_usize args 2#usize
      let number ← BeamcCore.Lift.ssa.lift.uval slot
      let operands := alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 2#usize [tuple, value]))
      let (dst, after) ← FnLift.prim1 ready (.TupleSetElement (UScalar.cast .U32 number)) operands .Term none
      writeOperand after input dest dst index

private theorem tuple_element_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (args : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => replaceTupleElement s input args index)
      (fun s => replaceTupleElement s shiftedInput args index) := by
  unfold replaceTupleElement
  apply relocating_bind; intro source
  apply relocating_continue (relocating_read sameContext prepared source index); intro value
  apply relocating_bind; intro dest
  apply relocating_continue (relocating_read sameContext prepared dest index); intro tuple
  apply relocating_bind; intro slot
  apply relocating_bind; intro number
  let operands := alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 2#usize [tuple, value]))
  dsimp only
  apply relocating_fresh (fresh := fun s =>
    FnLift.prim1 s (.TupleSetElement (UScalar.cast .U32 number)) operands .Term none) prim1_relocated
  intro dst
  exact write_operand_relocates dest dst index

private def emitLine (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg) (slot : Usize) :
    LiftResult Unit := do
  let arg ← Slice.index_usize args slot
  let raw ← BeamcCore.Lift.ssa.lift.uval arg
  let line := UScalar.cast .Usize raw
  if line > 0#usize then
    if line < input.m.lines.len then do
      let entry ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.LineEntry) input.m.lines line
      if entry.line > 0#u32 then do
        let after ← FnLift.emit state (.Line entry.line)
        ok (.Ok (), after)
      else ok (.Ok (), state)
    else ok (.Ok (), state)
  else ok (.Ok (), state)

private theorem emit_line_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (args : Slice beam.BeamArg) (slot : Usize) :
    RelocatingStep base delta (fun s => emitLine s input args slot) (fun s => emitLine s shiftedInput args slot) := by
  unfold emitLine
  apply relocating_bind; intro arg
  apply relocating_bind; intro raw
  have lines := congrArg beam.BeamModule.lines sameCode
  intro _ _ _ _ _ _ paired run movedRun
  simp only [← lines] at movedRun
  by_cases positive : UScalar.cast .Usize raw > 0#usize
  · simp only [ite_eq_left positive] at run movedRun
    by_cases inside : UScalar.cast .Usize raw < input.m.lines.len
    · simp only [ite_eq_left inside] at run movedRun
      obtain ⟨entry, loaded, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [loaded, bind_ok] at movedRun
      by_cases nonzero : entry.line > 0#u32
      · simp only [ite_eq_left nonzero] at run movedRun
        exact (relocating_state (left := fun s => FnLift.emit s (.Line entry.line))
          (right := fun s => FnLift.emit s (.Line entry.line)) (fun related => emit_relocated related (by rfl))
          (done_step_relocates ())) paired run movedRun
      · simp only [ite_eq_right nonzero] at run movedRun
        exact done_step_relocates () paired run movedRun
    · simp only [ite_eq_right inside] at run movedRun
      exact done_step_relocates () paired run movedRun
  · simp only [ite_eq_right positive] at run movedRun
    exact done_step_relocates () paired run movedRun

private def rewriteX0 (state : FnLift) (input : LiftInput) (op : ssa.PrimOp) (index : Usize) :
    LiftResult Unit :=
  continueLift (checkedStep (FnLift.reg_val state input 0#u32 index) state) fun value ready => do
    let (dst, after) ← FnLift.prim1 ready op (oneValue value) .Term none
    keepX0 after dst ()

private theorem rewrite_x0_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (op : ssa.PrimOp) (index : Usize) :
    RelocatingStep base delta (fun s => rewriteX0 s input op index) (fun s => rewriteX0 s shiftedInput op index) := by
  unfold rewriteX0
  apply relocating_continue (checked_eq_relocates (left := fun s => FnLift.reg_val s input 0#u32 index)
    (right := fun s => FnLift.reg_val s shiftedInput 0#u32 index)
    (fun paired => register_value_eq paired sameCode 0#u32 index)); intro value
  apply relocating_fresh (fresh := fun s => FnLift.prim1 s op (oneValue value) .Term none) prim1_relocated
  intro dst
  exact fun paired run movedRun => keep_x0_relocated paired run movedRun

private def closeFunctionClause (state : FnLift) : LiftResult Usize := do
  let (reason, ready) ← FnLift.const_atom_g state beamc_core.abi.ATOM_FUNCTION_CLAUSE
  let after ← FnLift.terminate ready (.Raise beamc_core.abi.EXC_ERROR reason)
  ok (.Ok 0#usize, after)

private theorem close_function_clause_relocates {base delta : U32} :
    RelocatingStep base delta closeFunctionClause closeFunctionClause := by
  unfold closeFunctionClause
  apply relocating_fresh (fresh := fun s => FnLift.const_atom_g s beamc_core.abi.ATOM_FUNCTION_CLAUSE)
    const_atom_relocated
  intro reason
  exact relocating_state (left := fun s => FnLift.terminate s (.Raise beamc_core.abi.EXC_ERROR reason))
    (right := fun s => FnLift.terminate s (.Raise beamc_core.abi.EXC_ERROR reason)) terminate_same_relocated
    (done_step_relocates 0#usize)

private theorem start_nif_blocks_relocates {base delta : U32} {state shifted : FnLift}
    (paired : RelatedStates base delta state shifted) (block : U32) :
    RelatedStates base delta { state with cur := some block } { shifted with cur := some block } :=
  ⟨paired.originalBase, paired.shiftedBase,
    congrArg (fun s : FnLift => { s with cur := some block }) paired.fields, paired.blockCount, paired.blocks⟩

private def addNifBlocks (state : FnLift) (loaded modVal funVal : ssa.ValId)
    (args : alloc.vec.Vec ssa.ValId) : LiftResult Unit := do
  let (nativeBlock, next) ← FnLift.new_block state
  let (cont, next) ← FnLift.new_block next
  let branch := ssa.SsaTerm.Branch loaded nativeBlock (alloc.vec.Vec.new ssa.ValId)
    cont (alloc.vec.Vec.new ssa.ValId)
  let joined ← FnLift.terminate next branch
  let after ← FnLift.terminate { joined with cur := some nativeBlock } (.TailCallApply modVal funVal args)
  ok (.Ok (), { after with cur := some cont })

private theorem add_nif_blocks_relocates {base delta : U32} (loaded modVal funVal : ssa.ValId)
    (args : alloc.vec.Vec ssa.ValId) :
    RelocatingStep base delta (fun s => addNifBlocks s loaded modVal funVal args)
      (fun s => addNifBlocks s loaded modVal funVal args) := by
  unfold addNifBlocks
  apply relocating_fresh (fresh := FnLift.new_block) new_block_relocated; intro nativeBlock
  apply relocating_fresh (fresh := FnLift.new_block) new_block_relocated; intro cont
  let branch := ssa.SsaTerm.Branch loaded nativeBlock (alloc.vec.Vec.new ssa.ValId)
    cont (alloc.vec.Vec.new ssa.ValId)
  apply relocating_state (left := fun s => FnLift.terminate s branch)
    (right := fun s => FnLift.terminate s branch) terminate_same_relocated
  apply relocating_state
  · intro _ _ _ _ paired run movedRun
    exact terminate_same_relocated (start_nif_blocks_relocates paired nativeBlock) run movedRun
  intro _ _ _ _ _ _ paired run movedRun
  exact done_step_relocates () (start_nif_blocks_relocates paired cont) run movedRun

private def emitNifStart (state : FnLift) (modAtom : U32) (arity : U32)
    (args : alloc.vec.Vec ssa.ValId) : LiftResult Unit := do
  let (modVal, ready) ← FnLift.const_atom_g state modAtom
  let (funVal, ready) ← FnLift.const_atom_g ready ready.fi.fun_atom
  let (arityVal, ready) ← FnLift.const_small ready (UScalar.hcast .I64 arity)
  let (loaded, ready) ← FnLift.new_val ready .Bool
  let params := alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 3#usize [modVal, funVal, arityVal]))
  let checked ← FnLift.emit ready (.Prim (oneValue loaded) .NifStart params none)
  addNifBlocks checked loaded modVal funVal args

private theorem emit_nif_start_relocates {base delta : U32} (modAtom arity : U32) (args : alloc.vec.Vec ssa.ValId) :
    RelocatingStep base delta (fun s => emitNifStart s modAtom arity args)
      (fun s => emitNifStart s modAtom arity args) := by
  unfold emitNifStart
  apply relocating_fresh (fresh := fun s => FnLift.const_atom_g s modAtom) const_atom_relocated; intro modVal
  apply relocating_fresh (fresh := fun s => FnLift.const_atom_g s s.fi.fun_atom)
  · intro left right _ _ _ _ paired run movedRun
    have funAtom := congrArg (fun s : FnLift => s.fi.fun_atom) paired.fields
    change right.fi.fun_atom = left.fi.fun_atom at funAtom
    rw [funAtom] at movedRun
    exact const_atom_relocated paired run movedRun
  intro funVal
  apply relocating_fresh (fresh := fun s => FnLift.const_small s (UScalar.hcast .I64 arity))
    small_constant_relocated
  intro arityVal
  apply relocating_fresh (fresh := fun s => FnLift.new_val s .Bool) new_value_relocated; intro loaded
  let params := alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 3#usize [modVal, funVal, arityVal]))
  apply relocating_state (left := fun s => FnLift.emit s (.Prim (oneValue loaded) .NifStart params none))
    (right := fun s => FnLift.emit s (.Prim (oneValue loaded) .NifStart params none))
    (fun paired => emit_relocated paired (by rfl))
  exact add_nif_blocks_relocates loaded modVal funVal args

private def nifProbe (state : FnLift) : LiftResult Unit := do
  let after ← FnLift.prim0 state .NifStart (alloc.vec.Vec.new ssa.ValId) none
  ok (.Ok (), after)

private theorem nif_probe_relocates {base delta : U32} :
    RelocatingStep base delta nifProbe nifProbe :=
  relocating_state (left := fun s => FnLift.prim0 s .NifStart (alloc.vec.Vec.new ssa.ValId) none)
    (right := fun s => FnLift.prim0 s .NifStart (alloc.vec.Vec.new ssa.ValId) none)
    prim0_relocated (done_step_relocates ())

private def nifStart (state : FnLift) (input : LiftInput) (index : Usize) : LiftResult Unit :=
  if UScalar.cast .Usize state.fi.arity >= beamc_core.abi.CTX_X_MAX_ARGS then nifProbe state
  else do
    let empty ← alloc.vec.Vec.is_empty state.hstack
    if empty then
      continueLift (checkedStep (FnLift.x_args state input state.fi.arity index) state) fun args ready =>
        emitNifStart ready input.mc.mod_atom state.fi.arity args
    else nifProbe state

private theorem nif_start_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc) (index : Usize) :
    RelocatingStep base delta (fun s => nifStart s input index) (fun s => nifStart s shiftedInput index) := by
  intro state moved _ _ _ _ paired run movedRun
  have arity := congrArg (fun s : FnLift => s.fi.arity) paired.fields
  change moved.fi.arity = state.fi.arity at arity
  have stack := congrArg FnLift.hstack paired.fields
  change moved.hstack = state.hstack at stack
  simp only [nifStart, arity, stack, ← sameContext] at movedRun
  unfold nifStart at run
  by_cases large : UScalar.cast .Usize state.fi.arity >= beamc_core.abi.CTX_X_MAX_ARGS
  · simp only [ite_eq_left large] at run movedRun
    exact nif_probe_relocates paired run movedRun
  · simp only [ite_eq_right large] at run movedRun
    obtain ⟨empty, inspected, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [inspected, bind_ok] at movedRun
    have aligned : RelocatingStep base delta
        (fun s => if empty then continueLift (checkedStep (FnLift.x_args s input state.fi.arity index) s)
          (fun args ready => emitNifStart ready input.mc.mod_atom state.fi.arity args) else nifProbe s)
        (fun s => if empty then continueLift (checkedStep (FnLift.x_args s shiftedInput state.fi.arity index) s)
          (fun args ready => emitNifStart ready input.mc.mod_atom state.fi.arity args) else nifProbe s) := by
      cases empty
      · exact nif_probe_relocates
      · apply relocating_continue (checked_eq_relocates
          (left := fun s => FnLift.x_args s input state.fi.arity index)
          (right := fun s => FnLift.x_args s shiftedInput state.fi.arity index)
          (fun pair => x_args_eq pair sameCode state.fi.arity index))
        intro args
        exact emit_nif_start_relocates input.mc.mod_atom state.fi.arity args
    exact aligned paired run movedRun

private theorem nif_start_eq (state : FnLift) (input : LiftInput) (index : Usize) :
    FnLift.lift_nif_start state input index = nifStart state input index := by
  unfold FnLift.lift_nif_start
  simp only [nifStart, nifProbe, checkedStep, continueLift, emitNifStart, addNifBlocks, oneValue, lift, bind_ok, Std.bind_assoc]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

inductive LineOpcode where
  | line
  | executable
  | debug

/-- The remaining metadata, startup, tuple update and function clause cases. -/
inductive MiscOpcode where
  | lineInfo (kind : LineOpcode)
  | nifStart
  | tupleSet
  | buildStacktrace
  | initWritable
  | functionClause

def miscOpcode : MiscOpcode → U16
  | .lineInfo .line => 153#u16
  | .lineInfo .executable => 183#u16
  | .lineInfo .debug => 184#u16
  | .nifStart => 179#u16
  | .tupleSet => 67#u16
  | .buildStacktrace => 160#u16
  | .initWritable => 133#u16
  | .functionClause => 2#u16

private def lineSlot : LineOpcode → Usize
  | .debug => 1#usize
  | _ => 0#usize

private def miscUnit (kind : MiscOpcode) (state : FnLift) (input : LiftInput)
    (args : Slice beam.BeamArg) (index : Usize) : LiftResult Unit :=
  match kind with
  | .lineInfo mode => emitLine state input args (lineSlot mode)
  | .nifStart => continueLift (nifStart state input index) (fun _ next => ok (.Ok (), next))
  | .tupleSet => replaceTupleElement state input args index
  | .buildStacktrace => rewriteX0 state input .BuildStacktrace index
  | .initWritable => rewriteX0 state input .BsInitWritable index
  | .functionClause => ok (.Ok (), state)

private def miscBody (kind : MiscOpcode) (state : FnLift) (input : LiftInput)
    (args : Slice beam.BeamArg) (index : Usize) : LiftResult Usize :=
  match kind with
  | .functionClause => closeFunctionClause state
  | _ => continueLift (miscUnit kind state input args index) (fun _ next => ok (.Ok 0#usize, next))

private theorem misc_body_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (args : Slice beam.BeamArg) (index : Usize) (kind : MiscOpcode) :
    RelocatingStep base delta (fun s => miscBody kind s input args index)
      (fun s => miscBody kind s shiftedInput args index) := by
  cases kind with
  | functionClause => exact close_function_clause_relocates
  | lineInfo mode =>
    exact relocating_continue (emit_line_relocates sameCode args (lineSlot mode))
      (fun _ => done_step_relocates 0#usize)
  | nifStart =>
    have step : RelocatingStep base delta
        (fun s => continueLift (nifStart s input index) (fun _ next => ok (.Ok (), next)))
        (fun s => continueLift (nifStart s shiftedInput index) (fun _ next => ok (.Ok (), next))) :=
      relocating_continue (nif_start_relocates sameCode sameContext index) (fun _ => done_step_relocates ())
    intro _ _ _ _ _ _ paired run movedRun
    exact relocating_continue step (fun _ => done_step_relocates 0#usize) paired run movedRun
  | tupleSet =>
    exact relocating_continue (tuple_element_relocates sameContext prepared args index)
      (fun _ => done_step_relocates 0#usize)
  | buildStacktrace =>
    exact relocating_continue (rewrite_x0_relocates sameCode .BuildStacktrace index)
      (fun _ => done_step_relocates 0#usize)
  | initWritable =>
    exact relocating_continue (rewrite_x0_relocates sameCode .BsInitWritable index)
      (fun _ => done_step_relocates 0#usize)

private theorem clause_dispatch_eq (state : FnLift) (input : LiftInput) {ins : beam.BeamInstr}
    {index block : Usize} (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 2#u16)
    (empty : state.hstack.val = []) :
    FnLift.lift_instr state input index block = closeFunctionClause state := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have flag : alloc.vec.Vec.is_empty state.hstack = ok true := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, empty]
  rw [FnLift.lift_instr, indexed, bind_ok, opcode]
  change (_ : LiftResult Usize) = closeFunctionClause state
  beamc_lift_reduce_head
  simp only [closeFunctionClause, FnLift.terminate, ssa.lift.finish_raise, lift, bind_ok]
  rw [flag, bind_ok]
  simp only [↓reduceIte]
  apply bind_cont_congr
  rintro ⟨reason, ready⟩
  let terminating := ssa.lift.terminate_block ready.blocks.slice ready.cur (.Raise beamc_core.abi.EXC_ERROR reason)
  change Std.bind terminating _ = Std.bind (Std.bind terminating _) _
  rw [Std.bind_assoc]
  apply bind_cont_congr
  rintro ⟨blocks, cur⟩
  let after := { ready with blocks := alloc.slice.Slice.into_vec blocks, cur }
  change ok (core.result.Result.Ok (E := CompileError) 0#usize, after) = Std.bind (ok after) _
  rw [bind_ok]

private def miscFamily (kind : MiscOpcode) (state : FnLift) (input : LiftInput)
    (args : Slice beam.BeamArg) (index : Usize) : LiftResult Unit :=
  match kind with
  | .lineInfo _ | .nifStart => FnLift.lift_metadata state input args (miscOpcode kind) index
  | .tupleSet => FnLift.lift_data state input args (miscOpcode kind) index
  | .buildStacktrace | .initWritable => FnLift.lift_runtime state input args (miscOpcode kind) index
  | .functionClause => ok (.Ok (), state)

private theorem misc_family_eq (kind : MiscOpcode) (state : FnLift) (input : LiftInput)
    (args : Slice beam.BeamArg) (index : Usize) :
    miscFamily kind state input args index = miscUnit kind state input args index := by
  cases kind
  case functionClause => rfl
  all_goals
    try cases ‹LineOpcode›
  all_goals
    simp only [miscFamily, miscOpcode]
    first | unfold FnLift.lift_metadata | unfold FnLift.lift_runtime | unfold FnLift.lift_data
    beamc_lift_reduce_head
    simp only [miscUnit, emitLine, lineSlot, replaceTupleElement, rewriteX0, checkedStep, keepX0,
      writeOperand, oneValue, continueLift, lift, bind_ok, Std.bind_assoc, nif_start_eq]
    repeat' first
      | rfl
      | (apply bind_cont_congr; intro value)
      | split

set_option maxHeartbeats 600000 in
private theorem misc_dispatch_eq (kind : MiscOpcode) (state : FnLift) (input : LiftInput)
    {ins : beam.BeamInstr} {index block : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = miscOpcode kind)
    (empty : kind = .functionClause → state.hstack.val = []) :
    FnLift.lift_instr state input index block = miscBody kind state input ins.args.deref index := by
  by_cases clause : kind = .functionClause
  · subst kind
    exact clause_dispatch_eq state input found opcode (empty rfl)
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have dispatch : FnLift.lift_instr state input index block =
      continueLift (miscFamily kind state input ins.args.deref index) (fun _ next => ok (.Ok 0#usize, next)) := by
    cases kind
    case functionClause => contradiction
    all_goals
      try cases ‹LineOpcode›
    all_goals
      rw [FnLift.lift_instr, indexed, bind_ok, opcode]
      dsimp only [miscOpcode, miscFamily]
      beamc_lift_reduce_head
      unfold continueLift
      repeat' first
        | rfl
        | (apply bind_cont_congr; intro value)
        | split
  rw [dispatch, misc_family_eq]
  cases kind
  case functionClause => contradiction
  all_goals rfl

/-- Relocate both the emitted instruction and the control transfers produced
by the remaining metadata, NIF entry, tuple update and runtime instructions. -/
theorem misc_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {ins : beam.BeamInstr} {kind : MiscOpcode}
    {index block skip movedSkip : Usize}
    (paired : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = miscOpcode kind)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  have sourceEmpty : kind = .functionClause → source.hstack.val = [] := fun clause =>
    LiftFuncInfo.func_info_dispatch_empty found (by subst clause; exact opcode) run
  have shiftedEmpty : kind = .functionClause → shifted.hstack.val = [] := fun clause =>
    LiftFuncInfo.func_info_dispatch_empty (sameCode ▸ found) (by subst clause; exact opcode) movedRun
  rw [misc_dispatch_eq kind source input found opcode sourceEmpty] at run
  rw [misc_dispatch_eq kind shifted shiftedInput (sameCode ▸ found) opcode shiftedEmpty] at movedRun
  exact misc_body_relocates sameCode sameContext prepared ins.args.deref index kind paired run movedRun

/-- `build_stacktrace` (160) reads X0, appends one `BuildStacktrace` primitive with a fresh value,
clears the X bindings and names X0 with the fresh value. -/
theorem build_stacktrace_dispatch_parts {state after : FnLift} {input : LiftInput}
    {ins : beam.BeamInstr} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 160#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ (value dst : ssa.ValId) (emitted cleared : FnLift),
      FnLift.reg_val state input 0#u32 index = ok (.Ok value) ∧
      FnLift.prim1 state .BuildStacktrace (oneValue value) .Term none = ok (dst, emitted) ∧
      FnLift.clobber_x emitted = ok cleared ∧
      after.regs.val = cleared.regs.val.set 0 (some dst) ∧ after = { cleared with regs := after.regs } ∧
      0 < cleared.regs.val.length := by
  rw [misc_dispatch_eq .buildStacktrace state input found opcode (fun h => by cases h)] at run
  simp only [miscBody] at run
  obtain ⟨⟨⟩, next, unit, finished⟩ := lift_continue_success run
  obtain ⟨skipEq, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  simp only [miscUnit, rewriteX0] at unit
  obtain ⟨value, ready, read, unit⟩ := lift_continue_success unit
  unfold checkedStep at read
  obtain ⟨status, regRead, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  obtain ⟨⟨dst, emitted⟩, prim, unit⟩ := (bind_eq_ok _ _ _).mp unit
  unfold keepX0 at unit
  obtain ⟨cleared, clobbered, unit⟩ := (bind_eq_ok _ _ _).mp unit
  obtain ⟨⟨_, put⟩, writable, unit⟩ := (bind_eq_ok _ _ _).mp unit
  obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ writable
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective unit)
  exact ⟨(core.result.Result.Ok.inj skipEq).symm, value, dst, emitted, cleared, regRead, prim, clobbered,
    by rw [alloc.vec.Vec.set_val_eq]; rfl, rfl, inside⟩

end BeamcProofs.Sim.BeamToSsa.LiftLiteral
