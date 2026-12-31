import BeamcProofs.Sim.BeamToSsa.FullTrace

namespace BeamcProofs.Sim.BeamToSsa.FullTrace

open BeamcProofs.Spec FullMachine

private def pid : EntityId := ⟨0, 0, 1, 0⟩
private def reference : EntityId := ⟨0, 0, 2, 0⟩
private def atoms : CallerSensitiveAtoms := ⟨30, 31⟩
private def path : FullVal := .bitstring (BitSlice.ofBytes [47, 120])
private def failure : Exception := ⟨.throw, .int 3, .nil⟩

private def runtime : Runtime Unit where
  atoms := atoms
  tryClauseAtom := 32
  exceptionExitAtom := 33
  infinityAtom := 34
  timeoutValueAtom := 35
  allAtom := 36
  invokeBif := fun world request =>
    (if request.callerMod = some 50 then .raised failure else .returned (.atom atomBadarg), world)
  send := fun world _ _ msg => (.returned msg, world)

/-- The world counts the looks: the third, the wait's after the marker's and the scan's, finds two messages. -/
private def recvRuntime : Runtime Nat where
  atoms := atoms
  tryClauseAtom := 32
  exceptionExitAtom := 33
  infinityAtom := 34
  timeoutValueAtom := 35
  allAtom := 36
  invokeBif := fun world _ => (.returned .nil, world)
  send := fun world _ _ msg => (.returned msg, world)
  look := fun world _ => some (if world = 2 then [(false, .atom 90), (false, .atom 91)] else [], world + 1)

private def exports : Exports := fun _ _ _ => .undefined

private def nifProgram : FullBeam.Program where
  exports := exports
  funs := fun modAtom index => if modAtom = 50 ∧ index = 13 then some ⟨0, ⟨1, 1⟩⟩ else none
  code := fun modAtom =>
    if modAtom = 40 then #[
      .tryEnter 7 5,
      .exec (.makeFun (.local 50 13 1)) [.lit path] [4],
      .callFun (.reg 4) [.lit (.bitstring ⟨[true, false, true]⟩)] (.keep 0),
      .tryEnd 7,
      .ret (.reg 0),
      .tryCase 7,
      .ret (.reg 1)]
    else if modAtom = 50 then #[
      .exec .bsStartMatch [.reg 0] [0],
      .exec (.bsEnsure 3 none) [.reg 0] [],
      .exec (.bsGetInteger 1 .big false) [.reg 0, .lit (.int 3)] [0],
      .exec (.callBif 30 31) [.reg 1, .reg 0] [0],
      .ret (.reg 0)]
    else #[]

private def nifState : State Unit := State.initial ⟨40, 0⟩ ⟨pid, 0, #[], {}, ()⟩

private def nifTrace : Trace :=
  [ .evYield, .evFunCall (.local 50 13 1) [.bitstring ⟨[true, false, true]⟩],
    .evBif (some 50) 30 31 [path, .int 5] (.raised failure), .evReturn (.int 3) ]

/-- A captured path and a 3-bit integer are passed to a caller-sensitive BIF in
module 50. Its exception unwinds to the handler in module 40. -/
theorem bitMatch_nif_exception :
    TracedStep.run (FullBeam.step runtime nifProgram) 9 nifState =
      (nifTrace, some (.inl (.returned (.int 3)))) ∧
    TracedStep.run (FullSsa.step runtime (compile nifProgram)) 9 nifState =
      (nifTrace, some (.inl (.returned (.int 3)))) := by
  rw [run_simulates]
  constructor <;> with_unfolding_all rfl

private def recvProgram : FullBeam.Program where
  exports := exports
  code := fun modAtom => if modAtom = 40 then #[
    .exec .recvMarkerReserve [] [1],
    .exec .recvMarkerBind [.reg 1, .lit (.ref reference)] [],
    .exec .recvMarkerUse [.lit (.ref reference)] [],
    .exec .loopRec [] [0] (some 8),
    .exec .requireExact [.reg 0, .lit (.atom 91)] [] (some 10),
    .exec .removeMessage [] [],
    .exec .recvMarkerClear [.lit (.ref reference)] [],
    .ret (.reg 0),
    .waitTimeout 3 (.lit (.int 5)),
    .ret (.lit .nil),
    .exec .recvNext [] [],
    .jump 3] else #[]

private def recvState : State Nat :=
  State.initial ⟨40, 0⟩ ⟨pid, 1, #[], ({} : Mailbox).enqueue false (.atom 91), 0⟩

private def recvTrace : Trace :=
  [.evYield, .evYield, .evRecv pid (.atom 91), .evReturn (.atom 91)]

/-- An old matching message precedes the marker. Waiting delivers a nonmatching
message and a new matching message; the scan skips the former and removes the latter. -/
theorem selective_receive_after_marker :
    TracedStep.run (FullBeam.step recvRuntime recvProgram) 16 recvState =
      (recvTrace, some (.inl (.returned (.atom 91)))) ∧
    TracedStep.run (FullSsa.step recvRuntime (compile recvProgram)) 16 recvState =
      (recvTrace, some (.inl (.returned (.atom 91)))) := by
  rw [run_simulates]
  constructor <;> with_unfolding_all rfl

/-- The receive really removes the new message: the old match and the new
nonmatching message are both still queued. -/
theorem selective_receive_retains_skipped_messages :
    (match (TracedStep.run (FullSsa.step recvRuntime (compile recvProgram)) 13 recvState).2 with
     | some (.inr state) => state.process.mailbox.messages
     | _ => []) = [⟨0, false, .atom 91⟩, ⟨1, false, .atom 90⟩] := by
  rw [run_simulates]
  with_unfolding_all rfl

private def layout : RecordLayout := ⟨40, 80, .privateFields, [(42, some .nil)]⟩

private def recordProgram : FullBeam.Program where
  exports := exports
  code := fun modAtom => if modAtom = 40 then #[
    .exec (.bsCreateBin [.integer (.fromOperand 1) .big, .float (.fixedBits 16) .big, .utf8])
      [.lit (.int 5), .lit (.int 3), .lit (.floatBits 0x3FF0_0000_0000_0000), .lit (.int 65)] [0],
    .exec (.gcSafepoint 24) [] [],
    .exec .putMapAssoc [.lit (.map []), .lit (.atom 77), .reg 0] [1],
    .exec .getMapElements [.reg 1, .lit (.atom 77)] [2],
    .exec (.putRecord layout true [42]) [.reg 2] [3],
    .exec (.getRecordElements [42]) [.reg 3] [4],
    .ret (.reg 4)] else #[]

private def constructed : FullVal :=
  .bitstring ⟨[true, false, true] ++ (BitSlice.ofBytes [0x3C, 0, 65]).bits⟩

/-- A dynamic integer width, binary16 segment and UTF-8 segment form a non-byte-aligned value.
The map and native record carry those same bits across the safepoint to the return. -/
theorem constructed_bitstring_survives_map_and_record :
    TracedStep.run (FullSsa.step runtime (compile recordProgram)) 7 nifState =
      ([.evGcSafepoint 24, .evReturn constructed], some (.inl (.returned constructed))) := by
  rw [run_simulates]
  with_unfolding_all rfl


private def workerProgram : FullSsa.Program where
  exports := fun _ _ _ => .undefined
  blocks := fun _ => #[
    .control (.callWorker 6 [.i64] [.constant (.i64 5)] (.keepMany [0, 1])),
    .control (.condBr (.param 2) ⟨2, [(2, .param 1)]⟩ ⟨5, []⟩),
    .prim ⟨.boxI64, [.param 3], [0], none⟩,
    .control (.ret (.param 1)),
    .control (.ret (.constant .nil)),
    .control (.ret (.constant .nil)),
    .prim ⟨.checkedI64 .add, [.param 1, .constant (.i64 2)], [0], none⟩,
    .control (.retMany [.param 1, .constant (.bool true)])]

/-- A worker returns a raw integer and a branch flag. The caller branches on
the flag, forwards the integer into an edge parameter, and boxes the result. -/
theorem worker_multi_return_branch :
    let initial := State.initial ⟨0, 0⟩ (⟨pid, 2, #[], {}, ()⟩ : Process Unit)
    TracedStep.run (FullSsa.step runtime workerProgram) 7 initial =
      ([.evReturn (.int 7)], some (.inl (.returned (.int 7)))) := by
  rfl

private def overflowProgram : FullSsa.Program where
  exports := fun _ _ _ => .undefined
  blocks := fun _ => #[
    .prim ⟨.checkedI64 .add, [.constant (.i64 Int64.maxValue), .constant (.i64 1)], [0], some 2⟩,
    .control (.ret (.param 1)),
    .control (.ret (.constant (.atom atomBadarith)))]

theorem checked_i64_overflow_follows_failure_edge :
    let initial := State.initial ⟨0, 0⟩ (⟨pid, 2, #[], {}, ()⟩ : Process Unit)
    TracedStep.run (FullSsa.step runtime overflowProgram) 2 initial =
      ([.evReturn (.atom atomBadarith)], some (.inl (.returned (.atom atomBadarith)))) := by
  rfl

end BeamcProofs.Sim.BeamToSsa.FullTrace
