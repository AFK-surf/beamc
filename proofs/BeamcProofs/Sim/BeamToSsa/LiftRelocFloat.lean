import BeamcProofs.Sim.BeamToSsa.LiftRelocData

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted

private theorem relocating_float_read {base delta : U32} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (arg : beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.read_f s input arg index)
      (fun s => FnLift.read_f s shiftedInput arg index) := by
  obtain ⟨_, prefixEq⟩ := pool.suffix
  intro _ _ _ _ _ _ paired run movedRun
  exact read_unboxed_relocated paired sameContext prefixEq pool.baseEq (prepared _) run movedRun

private def writeFloatResult (state : FnLift) (input : LiftInput) (dest : beam.BeamArg)
    (value : ssa.ValId) (index : Usize) : LiftResult Unit :=
  continueLift (FnLift.write state input dest value index) fun _ done => ok (.Ok (), done)

private theorem write_float_result_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (dest : beam.BeamArg) (value : ssa.ValId) (index : Usize) :
    RelocatingStep base delta (fun s => writeFloatResult s input dest value index)
      (fun s => writeFloatResult s shiftedInput dest value index) :=
  relocating_continue (relocating_write dest value index) (fun _ => done_step_relocates ())

private def floatPrimWrite (state : FnLift) (input : LiftInput) (op : ssa.PrimOp)
    (ty : ssa.ValType) (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId)
    (dest : Result beam.BeamArg) (index : Usize) : LiftResult Unit := do
  let (value, emitted) ← FnLift.prim1 state op args ty edge
  let destination ← dest
  writeFloatResult emitted input destination value index

private theorem float_prim_write_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (op : ssa.PrimOp) (ty : ssa.ValType) (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId)
    (dest : Result beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => floatPrimWrite s input op ty args edge dest index)
      (fun s => floatPrimWrite s shiftedInput op ty args edge dest index) := by
  unfold floatPrimWrite
  apply relocating_fresh (fresh := fun s => FnLift.prim1 s op args ty edge) prim1_relocated
  intro value
  apply relocating_bind; intro destination
  exact write_float_result_relocates destination value index

private def checkedFloat (state : FnLift) (input : LiftInput) (op : ssa.PrimOp)
    (args : Slice ssa.ValId) (dest : Result beam.BeamArg) (index : Usize) : LiftResult Unit :=
  continueLift (FnLift.exc_edge state input index) fun edge ready => do
    let operands ← lift args
    floatPrimWrite ready input op .F64 (alloc.slice.Slice.into_vec operands) edge dest index

private theorem checked_float_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (op : ssa.PrimOp) (args : Slice ssa.ValId)
    (dest : Result beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => checkedFloat s input op args dest index)
      (fun s => checkedFloat s shiftedInput op args dest index) := by
  unfold checkedFloat
  apply relocating_continue (left := fun s => FnLift.exc_edge s input index)
    (right := fun s => FnLift.exc_edge s shiftedInput index)
  · intro _ _ _ _ _ _ paired run movedRun
    exact exception_edge_relocated paired sameCode run movedRun
  intro edge
  apply relocating_bind; intro operands
  exact float_prim_write_relocates op .F64 (alloc.slice.Slice.into_vec operands) edge dest index

private def floatRegister (arg : beam.BeamArg) : Bool :=
  match arg with
  | .FReg _ => true
  | _ => false

private def floatRegisterFlag (arg : beam.BeamArg) : Result Bool :=
  match arg with
  | .LiteralInt _ | .BigInt _ | .Atom _ | .XReg _ | .YReg _ => ok false
  | .FReg _ => ok true
  | .Label _ | .LiteralRef _ | .FloatBits _ | .List _ | .AllocList _ => ok false
  | .TypedReg _ _ _ | .Unsigned _ | .Nil | .Char _ => ok false

private theorem float_register_flag_eq (arg : beam.BeamArg) :
    floatRegisterFlag arg = ok (floatRegister arg) := by
  cases arg <;> rfl

private def moveFloatValue (state : FnLift) (input : LiftInput) (source dest : beam.BeamArg)
    (index : Usize) (srcFloat dstFloat : Bool) : LiftResult Unit :=
  match srcFloat, dstFloat with
  | true, false =>
    continueLift (FnLift.read_f state input source index) fun value ready => do
      let args ← lift (Std.Array.to_slice (Array.make 1#usize [value] : Array ssa.ValId 1#usize))
      floatPrimWrite ready input .FloatBox .Term (alloc.slice.Slice.into_vec args) none (ok dest) index
  | false, false =>
    continueLift (FnLift.read state input source index) fun value ready =>
      writeFloatResult ready input dest value index
  | _, true =>
    continueLift (FnLift.read_f state input source index) fun value ready =>
      writeFloatResult ready input dest value index

private theorem move_float_value_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (source dest : beam.BeamArg) (index : Usize) (srcFloat dstFloat : Bool) :
    RelocatingStep base delta (fun s => moveFloatValue s input source dest index srcFloat dstFloat)
      (fun s => moveFloatValue s shiftedInput source dest index srcFloat dstFloat) := by
  cases srcFloat <;> cases dstFloat
  case true.false =>
    apply relocating_continue (relocating_float_read sameContext pool prepared source index)
    intro value
    apply relocating_bind; intro args
    exact float_prim_write_relocates .FloatBox .Term (alloc.slice.Slice.into_vec args) none (ok dest) index
  case false.false =>
    exact relocating_continue (relocating_read sameContext prepared source index)
      (fun value => write_float_result_relocates dest value index)
  all_goals
    exact relocating_continue (relocating_float_read sameContext pool prepared source index)
      (fun value => write_float_result_relocates dest value index)

private def lowerFMove (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) : LiftResult Unit := do
  let source ← Slice.index_usize operands 0#usize
  let dest ← Slice.index_usize operands 1#usize
  moveFloatValue state input source dest index (floatRegister source) (floatRegister dest)

private theorem lower_fmove_eq (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) : FnLift.lift_float state input operands 96#u16 index =
      lowerFMove state input operands index := by
  unfold FnLift.lift_float
  beamc_lift_reduce_head
  unfold lowerFMove
  apply bind_cont_congr
  intro source
  change Std.bind (floatRegisterFlag source) _ = _
  rw [float_register_flag_eq, bind_ok]
  apply bind_cont_congr
  intro dest
  change Std.bind (floatRegisterFlag dest) _ = _
  rw [float_register_flag_eq, bind_ok]
  unfold moveFloatValue
  cases floatRegister source <;> cases floatRegister dest <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, continueLift,
      writeFloatResult, floatPrimWrite, lift, bind_ok]
  all_goals repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

inductive BinaryFloatOpcode where
  | add
  | sub
  | mul
  | div

private def binaryFloatOp : BinaryFloatOpcode → ssa.FloatOp
  | .add => .Add
  | .sub => .Sub
  | .mul => .Mul
  | .div => .Div

/-- Floating-point operations recognized by the real lifting dispatcher. -/
inductive FloatOpcode where
  | move
  | convert
  | binary (op : BinaryFloatOpcode)
  | negate

def floatOpcode : FloatOpcode → U16
  | .move => 96#u16
  | .convert => 97#u16
  | .binary .add => 98#u16
  | .binary .sub => 99#u16
  | .binary .mul => 100#u16
  | .binary .div => 101#u16
  | .negate => 102#u16

private def floatBody (kind : FloatOpcode) (state : FnLift) (input : LiftInput)
    (operands : Slice beam.BeamArg) (index : Usize) : LiftResult Unit :=
  match kind with
  | .move => lowerFMove state input operands index
  | .convert => do
    let source ← Slice.index_usize operands 0#usize
    continueLift (FnLift.read state input source index) fun value ready =>
      checkedFloat ready input .FloatFromTerm (Std.Array.to_slice (Array.make 1#usize [value]))
        (Slice.index_usize operands 1#usize) index
  | .negate => do
    let source ← Slice.index_usize operands 1#usize
    continueLift (FnLift.read_f state input source index) fun value ready =>
      checkedFloat ready input (.FloatArith .Neg) (Std.Array.to_slice (Array.make 1#usize [value]))
        (Slice.index_usize operands 2#usize) index
  | .binary op => do
    let leftArg ← Slice.index_usize operands 1#usize
    continueLift (FnLift.read_f state input leftArg index) fun left ready => do
      let rightArg ← Slice.index_usize operands 2#usize
      continueLift (FnLift.read_f ready input rightArg index) fun right ready =>
        checkedFloat ready input (.FloatArith (binaryFloatOp op)) (Std.Array.to_slice (Array.make 2#usize [left, right]))
          (Slice.index_usize operands 3#usize) index

private theorem float_body_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) (kind : FloatOpcode) :
    RelocatingStep base delta (fun s => floatBody kind s input operands index)
      (fun s => floatBody kind s shiftedInput operands index) := by
  cases kind with
  | move =>
    unfold floatBody lowerFMove
    apply relocating_bind; intro source
    apply relocating_bind; intro dest
    exact move_float_value_relocates sameContext pool prepared source dest index _ _
  | convert =>
    apply relocating_bind; intro source
    apply relocating_continue (relocating_read sameContext prepared source index); intro value
    exact checked_float_relocates sameCode .FloatFromTerm _ _ index
  | negate =>
    apply relocating_bind; intro source
    apply relocating_continue (relocating_float_read sameContext pool prepared source index); intro value
    exact checked_float_relocates sameCode (.FloatArith .Neg) _ _ index
  | binary op =>
    apply relocating_bind; intro leftArg
    apply relocating_continue (relocating_float_read sameContext pool prepared leftArg index); intro left
    apply relocating_bind; intro rightArg
    apply relocating_continue (relocating_float_read sameContext pool prepared rightArg index); intro right
    exact checked_float_relocates sameCode (.FloatArith (binaryFloatOp op)) _ _ index

private theorem float_family_eq (kind : FloatOpcode) (state : FnLift) (input : LiftInput)
    (operands : Slice beam.BeamArg) (index : Usize) :
    FnLift.lift_float state input operands (floatOpcode kind) index =
      floatBody kind state input operands index := by
  cases kind
  case move => exact lower_fmove_eq state input operands index
  all_goals
    try cases ‹BinaryFloatOpcode›
  all_goals
    simp only [floatOpcode]
    unfold FnLift.lift_float
    beamc_lift_reduce_head
    try change Std.bind (ok (_ : ssa.FloatOp)) _ = _
    simp only [floatBody, binaryFloatOp, checkedFloat, floatPrimWrite, writeFloatResult, continueLift,
      lift, bind_ok]
    repeat' first
      | rfl
      | (apply bind_cont_congr; intro value)
      | split

private theorem float_dispatch_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {kind : FloatOpcode} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = floatOpcode kind)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    floatBody kind state input ins.args.deref index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have dispatch : FnLift.lift_instr state input index block =
      continueLift (FnLift.lift_float state input ins.args.deref (floatOpcode kind) index)
        (fun _ next => ok (.Ok 0#usize, next)) := by
    cases kind <;> (try cases ‹BinaryFloatOpcode›)
    all_goals
      rw [FnLift.lift_instr, indexed, bind_ok, opcode]
      dsimp only [floatOpcode]
      beamc_lift_reduce_head
      unfold continueLift
      repeat' first
        | rfl
        | (apply bind_cont_congr; intro value)
        | split
  rw [dispatch, float_family_eq] at run
  obtain ⟨⟨⟩, _, lowered, finished⟩ := lift_continue_success run
  obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  exact ⟨lowered, (core.result.Result.Ok.inj width).symm⟩

/-- Pairs ordinary and floating register moves, conversions and all five
arithmetic selections through the production float dispatch. -/
theorem float_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {ins : beam.BeamInstr} {kind : FloatOpcode}
    {index block skip movedSkip : Usize}
    (paired : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = floatOpcode kind)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨lowered, rfl⟩ := float_dispatch_parts found opcode run
  obtain ⟨movedLowered, rfl⟩ := float_dispatch_parts (sameCode ▸ found) opcode movedRun
  exact ⟨rfl, (float_body_relocates sameCode sameContext pool prepared ins.args.deref index kind
    paired lowered movedLowered).2⟩

end BeamcProofs.Sim.BeamToSsa.LiftLiteral
