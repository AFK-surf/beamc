import BeamcProofs.Sim.BeamToSsa.LiftRelocCallFrame

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted

private theorem relocating_state {base delta : U32} {left right : FnLift → Result FnLift}
    {next movedNext : FnLift → LiftResult α}
    (first : ∀ {source shifted after movedAfter}, RelatedStates base delta source shifted →
      left source = ok after → right shifted = ok movedAfter → RelatedStates base delta after movedAfter)
    (rest : RelocatingStep base delta next movedNext) :
    RelocatingStep base delta (fun state => Std.bind (left state) next)
      (fun state => Std.bind (right state) movedNext) := by
  intro _ _ _ _ _ _ paired run movedRun
  obtain ⟨_, leftRun, continued⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rightRun, movedContinued⟩ := (bind_eq_ok _ _ _).mp movedRun
  exact rest (first paired leftRun rightRun) continued movedContinued

private def emitSend (state : FnLift) (input : LiftInput) (dst pid msg : ssa.ValId)
    (edge : Option ssa.BlockId) : Result FnLift :=
  match edge with
  | none => do
    let ins ← ssa.lift.send_instr dst pid msg
    FnLift.emit state ins
  | some _ => do
    let modAtom ← Array.index_usize input.extra BeamcCore.Lift.ssa.program.XA_ERLANG
    let funAtom ← Array.index_usize input.extra BeamcCore.Lift.ssa.program.XA_SEND
    let args ← lift (Std.Array.to_slice (Array.make 2#usize [pid, msg] : Array ssa.ValId 2#usize))
    FnLift.emit state (.CallBif dst modAtom funAtom (alloc.slice.Slice.into_vec args) edge)

private theorem emit_send_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {edge : Option ssa.BlockId} {dst pid msg : ssa.ValId}
    (extra : input.extra = shiftedInput.extra) (paired : RelatedStates base delta source shifted)
    (run : emitSend source input dst pid msg edge = ok after)
    (movedRun : emitSend shifted shiftedInput dst pid msg edge = ok movedAfter) :
    RelatedStates base delta after movedAfter := by
  cases edge with
  | none =>
    simp only [emitSend, ssa.lift.send_instr, bind_ok] at run movedRun
    exact emit_relocated paired (by rfl) run movedRun
  | some target =>
    simp only [emitSend, ← extra] at run movedRun
    obtain ⟨_, moduleAt, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [moduleAt, bind_ok] at movedRun
    obtain ⟨_, functionAt, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [functionAt, bind_ok] at movedRun
    simp only [lift, bind_ok] at run movedRun
    exact emit_relocated paired (by rfl) run movedRun

private def lowerSend (state : FnLift) (input : LiftInput) (index : Usize) : LiftResult Unit :=
  continueLift (checkedStep (FnLift.reg_val state input 0#u32 index) state) fun pid ready =>
    continueLift (checkedStep (FnLift.reg_val ready input 1#u32 index) ready) fun msg ready =>
      continueLift (FnLift.exc_edge ready input index) fun edge ready => do
        let (dst, allocated) ← FnLift.new_val ready .Term
        let sent ← emitSend allocated input dst pid msg edge
        keepX0 sent dst ()

private theorem lower_send_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (extra : input.extra = shiftedInput.extra) (index : Usize) :
    RelocatingStep base delta (fun s => lowerSend s input index) (fun s => lowerSend s shiftedInput index) := by
  unfold lowerSend
  apply relocating_continue (checked_eq_relocates
    (left := fun s => FnLift.reg_val s input 0#u32 index)
    (right := fun s => FnLift.reg_val s shiftedInput 0#u32 index)
    (fun paired => register_value_eq paired sameCode 0#u32 index))
  intro pid
  apply relocating_continue (checked_eq_relocates
    (left := fun s => FnLift.reg_val s input 1#u32 index)
    (right := fun s => FnLift.reg_val s shiftedInput 1#u32 index)
    (fun paired => register_value_eq paired sameCode 1#u32 index))
  intro msg
  apply relocating_continue (left := fun s => FnLift.exc_edge s input index)
    (right := fun s => FnLift.exc_edge s shiftedInput index)
  · intro _ _ _ _ _ _ paired run movedRun
    exact exception_edge_relocated paired sameCode run movedRun
  intro edge
  apply relocating_fresh (fresh := fun s => FnLift.new_val s .Term) new_value_relocated
  intro dst
  apply relocating_state (emit_send_relocated extra)
  exact fun paired run movedRun => keep_x0_relocated paired run movedRun

private def jumpToLabel (state : FnLift) (input : LiftInput) (label : U32) (index : Usize)
    (continuation : Option U32 := none) : LiftResult Unit :=
  continueLift (checkedStep (FnLift.target state input label index) state) fun (target, args) ready => do
    let closed ← FnLift.terminate ready (.Jump target args)
    match continuation with
    | none => ok (.Ok (), closed)
    | some block => ok (.Ok (), { closed with cur := some block })

private theorem jump_to_label_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (label : U32) (index : Usize) (continuation : Option U32) :
    RelocatingStep base delta (fun s => jumpToLabel s input label index continuation)
      (fun s => jumpToLabel s shiftedInput label index continuation) := by
  unfold jumpToLabel
  apply relocating_continue (checked_eq_relocates
    (fun paired => (label_target_relocated paired sameCode label index).symm))
  rintro ⟨target, args⟩
  apply relocating_state (left := fun s => FnLift.terminate s (.Jump target args))
    (right := fun s => FnLift.terminate s (.Jump target args)) terminate_same_relocated
  cases continuation with
  | none => exact done_step_relocates ()
  | some block =>
    intro source shifted _ _ _ _ paired run movedRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective movedRun)
    exact ⟨rfl, paired.originalBase, paired.shiftedBase,
      congrArg (fun s : FnLift => { s with cur := some block }) paired.fields,
      paired.blockCount, paired.blocks⟩

private def lowerPeek (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) : LiftResult Unit := do
  let (msg, ready) ← FnLift.new_val state .Term
  let (flag, ready) ← FnLift.new_val ready .Bool
  let ins ← ssa.lift.receive_peek_instr msg flag
  let emitted ← FnLift.emit ready ins
  let failure ← Slice.index_usize operands 0#usize
  let label ← BeamcCore.Lift.ssa.lift.label_of failure
  continueLift (FnLift.branch_on emitted input flag label index) fun _ branched => do
    let destination ← Slice.index_usize operands 1#usize
    continueLift (FnLift.write branched input destination msg index) (fun _ done => ok (.Ok (), done))

private theorem lower_peek_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => lowerPeek s input operands index)
      (fun s => lowerPeek s shiftedInput operands index) := by
  unfold lowerPeek
  apply relocating_fresh (fresh := fun s => FnLift.new_val s .Term) new_value_relocated
  intro msg
  apply relocating_fresh (fresh := fun s => FnLift.new_val s .Bool) new_value_relocated
  intro flag
  simp only [ssa.lift.receive_peek_instr, bind_ok]
  apply relocating_state (left := fun s => FnLift.emit s (.RecvPeek msg flag))
    (right := fun s => FnLift.emit s (.RecvPeek msg flag)) (fun paired => emit_relocated paired (by rfl))
  apply relocating_bind; intro failure
  apply relocating_bind; intro label
  apply relocating_continue (left := fun s => FnLift.branch_on s input flag label index)
    (right := fun s => FnLift.branch_on s shiftedInput flag label index)
  · intro _ _ _ _ ⟨⟩ ⟨⟩ paired run movedRun
    exact ⟨rfl, branch_on_relocated paired sameCode run movedRun⟩
  intro _
  apply relocating_bind; intro destination
  apply relocating_continue (relocating_write destination msg index)
  intro _
  exact done_step_relocates ()

private def lowerReceiveJump (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (wait : Bool) : LiftResult Unit := do
  let ready ← if wait then do
    let ins ← ssa.lift.receive_wait_instr none none
    FnLift.emit state ins
  else FnLift.prim0 state .RecvNext (alloc.vec.Vec.new ssa.ValId) none
  let arg ← Slice.index_usize operands 0#usize
  let label ← BeamcCore.Lift.ssa.lift.label_of arg
  jumpToLabel ready input label index

private theorem lower_receive_jump_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (operands : Slice beam.BeamArg) (index : Usize) (wait : Bool) :
    RelocatingStep base delta (fun s => lowerReceiveJump s input operands index wait)
      (fun s => lowerReceiveJump s shiftedInput operands index wait) := by
  unfold lowerReceiveJump
  apply relocating_state
  · intro _ _ _ _ paired run movedRun
    cases wait
    · exact prim0_relocated paired run movedRun
    · simp only [ite_true, ssa.lift.receive_wait_instr, bind_ok] at run movedRun
      exact emit_relocated paired (by rfl) run movedRun
  apply relocating_bind; intro arg
  apply relocating_bind; intro label
  exact jump_to_label_relocates sameCode label index none

private def lowerTimedWait (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) : LiftResult Unit := do
  let timeoutArg ← Slice.index_usize operands 1#usize
  continueLift (FnLift.read state input timeoutArg index) fun timeout ready =>
    continueLift (FnLift.exc_edge ready input index) fun edge ready => do
      let args ← lift (Std.Array.to_slice (Array.make 1#usize [timeout] : Array ssa.ValId 1#usize))
      let validated ← FnLift.prim0 ready .CheckTimeout (alloc.slice.Slice.into_vec args) edge
      let (cont, allocated) ← FnLift.new_block validated
      let ins ← ssa.lift.receive_wait_instr (some timeout) (some cont)
      let emitted ← FnLift.emit allocated ins
      let arg ← Slice.index_usize operands 0#usize
      let label ← BeamcCore.Lift.ssa.lift.label_of arg
      jumpToLabel emitted input label index (some cont)

private theorem lower_timed_wait_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => lowerTimedWait s input operands index)
      (fun s => lowerTimedWait s shiftedInput operands index) := by
  unfold lowerTimedWait
  apply relocating_bind; intro timeoutArg
  apply relocating_continue (relocating_read sameContext prepared timeoutArg index)
  intro timeout
  apply relocating_continue (left := fun s => FnLift.exc_edge s input index)
    (right := fun s => FnLift.exc_edge s shiftedInput index)
  · intro _ _ _ _ _ _ paired run movedRun
    exact exception_edge_relocated paired sameCode run movedRun
  intro edge
  apply relocating_bind; intro args
  apply relocating_state (left := fun s => FnLift.prim0 s .CheckTimeout (alloc.slice.Slice.into_vec args) edge)
    (right := fun s => FnLift.prim0 s .CheckTimeout (alloc.slice.Slice.into_vec args) edge) prim0_relocated
  apply relocating_fresh (fresh := FnLift.new_block) new_block_relocated
  intro cont
  simp only [ssa.lift.receive_wait_instr, bind_ok]
  apply relocating_state (left := fun s => FnLift.emit s (.RecvWait (some timeout) (some cont)))
    (right := fun s => FnLift.emit s (.RecvWait (some timeout) (some cont)))
    (fun paired => emit_relocated paired (by rfl))
  apply relocating_bind; intro arg
  apply relocating_bind; intro label
  exact jump_to_label_relocates sameCode label index (some cont)

private def writeMarker (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (state : FnLift) : LiftResult Unit := do
  let (marker, ready) ← FnLift.prim1 state .RecvMarkerReserve (alloc.vec.Vec.new ssa.ValId) .Term none
  let destination ← Slice.index_usize operands 0#usize
  continueLift (FnLift.write ready input destination marker index) (fun _ done => ok (.Ok (), done))

private theorem write_marker_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (writeMarker input operands index) (writeMarker shiftedInput operands index) := by
  unfold writeMarker
  apply relocating_fresh (fresh := fun s =>
    FnLift.prim1 s .RecvMarkerReserve (alloc.vec.Vec.new ssa.ValId) .Term none) prim1_relocated
  intro marker
  apply relocating_bind; intro destination
  apply relocating_continue (relocating_write destination marker index)
  intro _
  exact done_step_relocates ()

private def bindMarker (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (state : FnLift) : LiftResult Unit := do
  let markerArg ← Slice.index_usize operands 0#usize
  continueLift (FnLift.read state input markerArg index) fun marker ready => do
    let referenceArg ← Slice.index_usize operands 1#usize
    continueLift (FnLift.read ready input referenceArg index) fun ref ready => do
      let args ← lift (Std.Array.to_slice (Array.make 2#usize [marker, ref] : Array ssa.ValId 2#usize))
      let after ← FnLift.prim0 ready .RecvMarkerBind (alloc.slice.Slice.into_vec args) none
      ok (.Ok (), after)

private theorem bind_marker_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (bindMarker input operands index) (bindMarker shiftedInput operands index) := by
  unfold bindMarker
  apply relocating_bind; intro markerArg
  apply relocating_continue (relocating_read sameContext prepared markerArg index); intro marker
  apply relocating_bind; intro referenceArg
  apply relocating_continue (relocating_read sameContext prepared referenceArg index); intro ref
  apply relocating_bind; intro args
  apply relocating_state (left := fun s => FnLift.prim0 s .RecvMarkerBind (alloc.slice.Slice.into_vec args) none)
    (right := fun s => FnLift.prim0 s .RecvMarkerBind (alloc.slice.Slice.into_vec args) none) prim0_relocated
  exact done_step_relocates ()

private def alterMarker (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) (use : Bool) (state : FnLift) : LiftResult Unit := do
  let referenceArg ← Slice.index_usize operands 0#usize
  continueLift (FnLift.read state input referenceArg index) fun ref ready => do
    let args ← lift (Std.Array.to_slice (Array.make 1#usize [ref] : Array ssa.ValId 1#usize))
    let op := if use then ssa.PrimOp.RecvMarkerUse else .RecvMarkerClear
    let after ← FnLift.prim0 ready op (alloc.slice.Slice.into_vec args) none
    ok (.Ok (), after)

private theorem alter_marker_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) (use : Bool) :
    RelocatingStep base delta (alterMarker input operands index use) (alterMarker shiftedInput operands index use) := by
  unfold alterMarker
  apply relocating_bind; intro referenceArg
  apply relocating_continue (relocating_read sameContext prepared referenceArg index); intro ref
  apply relocating_bind; intro args
  let op := if use then ssa.PrimOp.RecvMarkerUse else .RecvMarkerClear
  apply relocating_state (left := fun s => FnLift.prim0 s op (alloc.slice.Slice.into_vec args) none)
    (right := fun s => FnLift.prim0 s op (alloc.slice.Slice.into_vec args) none) prim0_relocated
  exact done_step_relocates ()

/-- The seven send and receive opcodes and the four receive marker opcodes. -/
inductive MessageOpcode where
  | send
  | remove
  | timeout
  | peek
  | receiveJump (wait : Bool)
  | timedWait
  | markerReserve
  | markerBind
  | markerUpdate (use : Bool)

def messageOpcode : MessageOpcode → U16
  | .send => 20#u16
  | .remove => 21#u16
  | .timeout => 22#u16
  | .peek => 23#u16
  | .receiveJump wait => if wait then 25#u16 else 24#u16
  | .timedWait => 26#u16
  | .markerReserve => 175#u16
  | .markerBind => 173#u16
  | .markerUpdate use => if use then 176#u16 else 174#u16

private def messageBody (kind : MessageOpcode) (state : FnLift)
    (input : LiftInput) (operands : Slice beam.BeamArg) (index : Usize) : LiftResult Unit :=
  match kind with
  | .send => lowerSend state input index
  | .remove => do
    let after ← FnLift.emit state .RecvRemove
    ok (.Ok (), after)
  | .timeout => do
    let after ← FnLift.prim0 state .RecvTimeout (alloc.vec.Vec.new ssa.ValId) none
    ok (.Ok (), after)
  | .peek => lowerPeek state input operands index
  | .receiveJump wait => lowerReceiveJump state input operands index wait
  | .timedWait => lowerTimedWait state input operands index
  | .markerReserve => writeMarker input operands index state
  | .markerBind => bindMarker input operands index state
  | .markerUpdate use => alterMarker input operands index use state

private theorem message_body_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (extra : input.extra = shiftedInput.extra)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) (kind : MessageOpcode) :
    RelocatingStep base delta (fun s => messageBody kind s input operands index)
      (fun s => messageBody kind s shiftedInput operands index) := by
  cases kind with
  | send => exact lower_send_relocates sameCode extra index
  | remove =>
    apply relocating_state (left := fun s => FnLift.emit s .RecvRemove)
      (right := fun s => FnLift.emit s .RecvRemove) (fun paired => emit_relocated paired (by rfl))
    exact done_step_relocates ()
  | timeout =>
    apply relocating_state (left := fun s => FnLift.prim0 s .RecvTimeout (alloc.vec.Vec.new ssa.ValId) none)
      (right := fun s => FnLift.prim0 s .RecvTimeout (alloc.vec.Vec.new ssa.ValId) none) prim0_relocated
    exact done_step_relocates ()
  | peek => exact lower_peek_relocates sameCode operands index
  | receiveJump wait => exact lower_receive_jump_relocates sameCode operands index wait
  | timedWait => exact lower_timed_wait_relocates sameCode sameContext prepared operands index
  | markerReserve => exact write_marker_relocates operands index
  | markerBind => exact bind_marker_relocates sameContext prepared operands index
  | markerUpdate use => exact alter_marker_relocates sameContext prepared operands index use

private def messageFamily (kind : MessageOpcode) (state : FnLift) (input : LiftInput)
    (operands : Slice beam.BeamArg) (index : Usize) : LiftResult Unit :=
  match kind with
  | .markerReserve | .markerBind | .markerUpdate _ =>
    FnLift.lift_runtime state input operands (messageOpcode kind) index
  | _ => FnLift.lift_receive state input operands (messageOpcode kind) index

private theorem message_family_eq (kind : MessageOpcode) (state : FnLift) (input : LiftInput)
    (operands : Slice beam.BeamArg) (index : Usize) :
    messageFamily kind state input operands index = messageBody kind state input operands index := by
  cases kind <;> (try cases ‹Bool›)
  all_goals
    simp only [messageFamily, messageOpcode, Bool.false_eq_true, ite_true, ite_false]
    first | unfold FnLift.lift_receive | unfold FnLift.lift_runtime
    beamc_lift_reduce_head
    simp only [messageBody, lowerSend, emitSend, keepX0, lowerPeek, lowerReceiveJump,
      lowerTimedWait, jumpToLabel, writeMarker, bindMarker, alterMarker, checkedStep, continueLift,
      Std.bind_assoc, lift, bind_ok, Bool.false_eq_true, ite_true, ite_false,
      BeamcCore.Lift.beam.opcodes.OP_RECV_MARKER_USE, ite_eq_right (by decide : (174#u16) ≠ 176#u16)]
    repeat' first
      | rfl
      | (apply bind_cont_congr; intro value)
      | split

private theorem message_dispatch_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {kind : MessageOpcode} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = messageOpcode kind)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    messageBody kind state input ins.args.deref index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have dispatch : FnLift.lift_instr state input index block =
      continueLift (messageFamily kind state input ins.args.deref index)
        (fun _ next => ok (.Ok 0#usize, next)) := by
    cases kind <;> (try cases ‹Bool›)
    all_goals
      rw [FnLift.lift_instr, indexed, bind_ok, opcode]
      dsimp only [messageOpcode, messageFamily, Bool.false_eq_true, ite_true, ite_false]
      beamc_lift_reduce_head
      unfold continueLift
      repeat' first
        | rfl
        | (apply bind_cont_congr; intro value)
        | split
  rw [dispatch, message_family_eq] at run
  obtain ⟨⟨⟩, _, lowered, finished⟩ := lift_continue_success run
  obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  exact ⟨lowered, (core.result.Result.Ok.inj width).symm⟩

/-- Pairs the real receive and marker dispatches, including the protected send
and the checked timer that switches emission to its new continuation block. -/
theorem message_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {ins : beam.BeamInstr} {kind : MessageOpcode}
    {index block skip movedSkip : Usize}
    (paired : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (extra : input.extra = shiftedInput.extra)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = messageOpcode kind)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨lowered, rfl⟩ := message_dispatch_parts found opcode run
  obtain ⟨movedLowered, rfl⟩ := message_dispatch_parts (sameCode ▸ found) opcode movedRun
  exact ⟨rfl, (message_body_relocates sameCode sameContext extra prepared ins.args.deref index kind
    paired lowered movedLowered).2⟩

end BeamcProofs.Sim.BeamToSsa.LiftLiteral
