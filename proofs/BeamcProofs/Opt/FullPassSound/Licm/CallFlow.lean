import BeamcProofs.Opt.FullPassSound.Licm.RoundRelation
import BeamcProofs.Opt.FullPassSound.Licm.CallPositions
import BeamcProofs.Opt.FullPassSound.Gvn.WholeExecution

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (blockPc)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

theorem LinkedInsertion.control_not_moved (insertion : LinkedInsertion linked)
    {point : SourcePoint round.source} {control : Term}
    (found : (source.blocks round.source.mod_atom.val)[point.pc linked.edit.referenceBase]? =
      some (.control control)) :
    candidateAt round.candidates.val point.row.val point.column = false := by
  cases selected : candidateAt round.candidates.val point.row.val point.column with
  | false => rfl
  | true =>
    obtain ⟨coordinate, member, exactLocation⟩ := List.any_eq_true.mp selected
    obtain ⟨index, located⟩ := List.mem_iff_getElem?.mp member
    have within : index < insertion.bodies.length :=
      insertion.length.symm ▸ (List.getElem?_eq_some_iff.mp located).1
    obtain ⟨coord, atCoord, _, old, _⟩ := insertion.origin (List.getElem?_eq_getElem within)
    have equal := Option.some.inj (atCoord.symm.trans located)
    subst coord
    have location := Bool.and_eq_true_iff.mp exactLocation
    have rows := beq_iff_eq.mp location.1
    have columns := beq_iff_eq.mp location.2
    rw [rows, columns] at old
    rw [SourcePoint.pc, old] at found
    cases found

private theorem RoundActivation.resume_registers {insertion : LinkedInsertion linked}
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    {before after callee : State World} {saved : Continuation}
    (activation : RoundActivation linked runtime before)
    (resumed : RoundActivation linked runtime after) (sameEntry : resumed.start = activation.start)
    {term : Term} {mode : CallMode} {values : List FullVal} {trace : Trace}
    (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (modeAt : controlCallMode term = some mode)
    (saves : callDestinations mode = some (saved.workerDsts.getD [saved.dst]))
    (stack : callee.stack = saved :: before.stack) (frame : saved.frame = before.advance.frame)
    (takes : FullMachine.returnValues callee values = .next trace after)
    {old new : RegFile}
    (facts : activation.registers insertion old)
    (beforeAgreement : RegistersAgree (insertion.maskAt activation.start) before.frame.regs old)
    (afterAgreement : RegistersAgree (insertion.maskAt activation.start) after.frame.regs new)
    (effect : RegisterEffect old new (saved.workerDsts.getD [saved.dst])) :
    resumed.registers insertion new := by
  intro selected
  have beforeSelected := sameEntry.symm.trans selected
  obtain ⟨initial, args, history⟩ := activation.selected_run beforeSelected
  have inModule : before.currentModule = round.source.mod_atom.val := history.functionRun.inModule
  have inside := history.functionRun.inFunction linked.original.closed
  obtain ⟨code, readCode, position⟩ := linked.original.instruction_location inside
  have sourceAt := read
  rw [inModule, readCode] at sourceAt
  obtain rfl := Option.some.inj sourceAt
  have point := congrArg Point.pc (returnValues_register_effect callee values stack takes).1
  rw [frame] at point
  change after.frame.point.pc = before.frame.point.pc + 1 at point
  have continues := call_continuation modeAt saves before.frame.point.pc
  have edge : linked.original.cfg.edge before.frame.point.pc (before.frame.point.pc + 1)
      (saved.workerDsts.getD [saved.dst]) := by
    change (before.frame.point.pc + 1, saved.workerDsts.getD [saved.dst]) ∈
      (match (source.blocks round.source.mod_atom.val)[before.frame.point.pc]? with
       | none => []
       | some (.prim body) => primitiveSuccessors before.frame.point.pc [] body
       | some (.control block) => controlSuccessors before.frame.point.pc [] block
       | some (.ext body) => extSuccessors before.frame.point.pc [] body)
    rw [readCode]
    exact continues
  obtain ⟨prior, following, fromPc, nextPc, sameRow, transfer⟩ :=
    ReferenceInstructionAt.saved_row position modeAt saves rowsFit edge
  have toPc := nextPc.trans point.symm
  have retained := insertion.control_not_moved (point := prior) (by rwa [fromPc])
  have actual : FunctionTransfer runtime source before after (saved.workerDsts.getD [saved.dst]) :=
    .resumed stack frame takes
  have oldAgree : RegistersAgree insertion.mask before.frame.regs old := by
    simpa only [LinkedInsertion.maskAt, beforeSelected, ite_true] using beforeAgreement
  have newAgree : RegistersAgree insertion.mask after.frame.regs new := by
    simpa only [LinkedInsertion.maskAt, beforeSelected, ite_true] using afterAgreement
  exact RoundRegisters.retained checked fits fromPc toPc inside (point.symm ▸ edge) transfer actual retained
    (fun inside => sameRow ▸ inside) (facts beforeSelected) oldAgree newAgree effect

private theorem return_not_blocked {state : State World} {values : List FullVal}
    {trace : Trace} {after : State World} : FullMachine.returnValues state values ≠ .blocked trace after := by
  intro blocked
  unfold FullMachine.returnValues at blocked
  cases stack : state.stack with
  | nil =>
    rw [stack] at blocked
    simp only at blocked
    split at blocked <;> cases blocked
  | cons caller rest =>
    rw [stack] at blocked
    simp only at blocked
    split at blocked <;> cases blocked

private theorem RoundCallers.restore {insertion : LinkedInsertion linked}
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    {old new oldAfter newAfter : State World} {masks : List (Nat → Bool)} {mask : Nat → Bool}
    {trace : Trace} {values : List FullVal}
    (history : RoundCallers insertion runtime masks old.stack new.stack)
    (returned : FullMachine.returnValues old values = .next trace oldAfter)
    (returnedTarget : FullMachine.returnValues new values = .next trace newAfter)
    (agreement : StateAgreement (roundLayout linked.edit round.candidates.val)
      (masks.head?.getD mask) masks.tail oldAfter newAfter) :
    PairedRound insertion runtime oldAfter newAfter := by
  generalize oldStack : old.stack = callerStack at history
  generalize newStack : new.stack = targetStack at history
  cases history with
  | nil =>
    simp only [FullMachine.returnValues, oldStack] at returned
    split at returned <;> cases returned
  | cons activation facts beforeAgreement targetsDsts read frame continuation mode previous =>
    obtain ⟨m, modeAt, saves⟩ := mode
    obtain ⟨active, entry⟩ := activation.resume read (call_mode_nonlocal modeAt) frame continuation oldStack returned
    have sourceReturn := returnValues_register_effect _ values oldStack returned
    have targetReturn := returnValues_register_effect _ values newStack returnedTarget
    have afterAgreement := agreement.frame.registers
    change RegistersAgree (insertion.maskAt activation.start) oldAfter.frame.regs newAfter.frame.regs at afterAgreement
    have effect := targetReturn.2.2
    rw [targetsDsts] at effect
    refine ⟨active, _, sourceReturn.2.1.symm ▸ targetReturn.2.1.symm ▸ previous, ?_, ?_⟩
    · rw [entry]
      exact agreement
    · exact activation.resume_registers checked fits rowsFit active entry read modeAt saves oldStack frame
        returned facts beforeAgreement afterAgreement effect

theorem RoundCallers.match_return {insertion : LinkedInsertion linked}
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    {old new : State World} {masks : List (Nat → Bool)} {mask : Nat → Bool}
    (history : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) mask masks old new)
    (values : List FullVal) :
    MatchedMachineResult (PairedRound insertion runtime)
      (FullMachine.returnValues old values) (FullMachine.returnValues new values) :=
  (same.returnValues values).mapBoth
    (fun left right equal => history.restore checked fits rowsFit left right equal)
    (fun left _ _ => False.elim (return_not_blocked left))

private theorem enter_pair {insertion : LinkedInsertion linked}
    (nonempty : 0 < round.graph.succs.val.length)
    (graphFits : round.graph.succs.val.length ≤ opt.cfg.NONE.val)
    {old new : State World} {masks : List (Nat → Bool)} {term : Term} {mode : CallMode}
    (activation : RoundActivation linked runtime old)
    (facts : activation.registers insertion new.frame.regs)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val)
      (insertion.maskAt activation.start) masks old new)
    (read : (source.blocks old.currentModule)[old.frame.point.pc]? = some (.control term))
    (modeAt : controlCallMode term = some mode) (process : Process World)
    (point : Point) (args : List FullVal) (entry : ReferenceEntry p point)
    {a b : State World}
    (entered : FullMachine.enterCall {old with process} point args mode = .next [] a)
    (enteredTarget : FullMachine.enterCall {new with process}
      ((roundLayout linked.edit round.candidates.val).point point) args mode = .next [] b)
    (matched : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt point)
      (savedMasks mode (insertion.maskAt activation.start) masks) a b) :
    PairedRound insertion runtime a b := by
  cases mode with
  | tail =>
    have left : a = {State.initial point process args with stack := old.stack} :=
      (TracedStep.next.inj entered).2.symm
    have right : b = {State.initial ((roundLayout linked.edit round.candidates.val).point point)
        process args with stack := new.stack} := (TracedStep.next.inj enteredTarget).2.symm
    subst a b
    obtain ⟨active, starts⟩ := RoundActivation.initial (linked := linked) (runtime := runtime)
      point entry process args old.stack
    exact ⟨active, masks, callers, by rwa [starts], active.entry_registers nonempty graphFits starts⟩
  | keep dst =>
    let caller : Continuation := ⟨old.advance.frame, dst, none, none⟩
    let saved : Continuation := ⟨new.advance.frame, dst, none, none⟩
    have left : a = {State.initial point process args with stack := caller :: old.stack} :=
      (TracedStep.next.inj entered).2.symm
    have right : b = {State.initial ((roundLayout linked.edit round.candidates.val).point point)
        process args with stack := saved :: new.stack} := (TracedStep.next.inj enteredTarget).2.symm
    subst a b
    obtain ⟨active, starts⟩ := RoundActivation.initial (linked := linked) (runtime := runtime)
      point entry process args (caller :: old.stack)
    have continuing := call_continuation modeAt (dsts := [dst]) rfl old.frame.point.pc
    exact ⟨active, insertion.maskAt activation.start :: masks,
      .cons activation facts same.frame.registers rfl read rfl continuing ⟨.keep dst, modeAt, rfl⟩ callers,
      by rwa [starts], active.entry_registers nonempty graphFits starts⟩
  | keepMany dsts =>
    let caller : Continuation := ⟨old.advance.frame, 0, some dsts, none⟩
    let saved : Continuation := ⟨new.advance.frame, 0, some dsts, none⟩
    have left : a = {State.initial point process args with stack := caller :: old.stack} :=
      (TracedStep.next.inj entered).2.symm
    have right : b = {State.initial ((roundLayout linked.edit round.candidates.val).point point)
        process args with stack := saved :: new.stack} := (TracedStep.next.inj enteredTarget).2.symm
    subst a b
    obtain ⟨active, starts⟩ := RoundActivation.initial (linked := linked) (runtime := runtime)
      point entry process args (caller :: old.stack)
    have continuing := call_continuation modeAt (dsts := dsts) rfl old.frame.point.pc
    exact ⟨active, insertion.maskAt activation.start :: masks,
      .cons activation facts same.frame.registers rfl read rfl continuing ⟨.keepMany dsts, modeAt, rfl⟩ callers,
      by rwa [starts], active.entry_registers nonempty graphFits starts⟩

theorem RoundActivation.call_post {insertion : LinkedInsertion linked}
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (nonempty : 0 < round.graph.succs.val.length)
    (graphFits : round.graph.succs.val.length ≤ opt.cfg.NONE.val)
    {old new : State World} {masks : List (Nat → Bool)} {term : Term} {mode : CallMode}
    (activation : RoundActivation linked runtime old)
    (facts : activation.registers insertion new.frame.regs)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val)
      (insertion.maskAt activation.start) masks old new)
    (read : (source.blocks old.currentModule)[old.frame.point.pc]? = some (.control term))
    (modeAt : controlCallMode term = some mode) :
    CallPost (roundLayout linked.edit round.candidates.val) (insertion.maskAt activation.start) masks
      insertion.maskAt (ReferenceEntry p) mode old new (PairedRound insertion runtime) := by
  constructor
  · intro process point args a b entry entered targetEntered related
    exact enter_pair nonempty graphFits activation facts callers same read modeAt process point args
      entry entered targetEntered related
  · intro process dst value slotAt
    dsimp only
    intro related
    let continuation : Continuation := ⟨old.advance.frame, dst, none, none⟩
    let callee : State World := {old with process, stack := continuation :: old.stack}
    let after := ({old with process} : State World).advance.withRegs (old.frame.regs.write dst value)
    have returned : FullMachine.returnValues callee [value] = .next [] after := rfl
    have destinations := inline_call_destination slotAt
    have edge := call_continuation modeAt destinations old.frame.point.pc
    obtain ⟨active, entry⟩ := activation.resume (callee := callee) (saved := continuation)
      read (call_mode_nonlocal modeAt) rfl edge rfl returned
    refine ⟨active, masks, callers, ?_, ?_⟩
    · rwa [entry]
    · exact activation.resume_registers checked fits rowsFit active entry (saved := continuation) read modeAt destinations
        rfl rfl returned facts same.frame.registers related.frame.registers (RegisterEffect.write _ _ _)
  · intro process values a b trace _ returned targetReturned related
    exact callers.restore checked fits rowsFit
      (old := {old with process}) (new := {new with process}) returned targetReturned related

/-- The two reference calls advance the same activation relation, including
recursion, tail calls, BIF results and resumption of an edited caller. -/
theorem RoundActivation.match_nonlocal {insertion : LinkedInsertion linked}
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (nonempty : 0 < round.graph.succs.val.length)
    (graphFits : round.graph.succs.val.length ≤ opt.cfg.NONE.val)
    (externalEntries : ReferenceExternalEntries p external)
    {old new : State World} {masks : List (Nat → Bool)} {term : Term}
    (activation : RoundActivation linked runtime old)
    (facts : activation.registers insertion new.frame.regs)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val)
      (insertion.maskAt activation.start) masks old new)
    (noHandlers : NoReferenceHandlers old)
    (read : (source.blocks old.currentModule)[old.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false)
    (targetAt : (target.blocks new.currentModule)[new.frame.point.pc]? =
      some (rewriteBlock (roundLayout linked.edit round.candidates.val old.currentModule) id (.control term)))
    (adjacent : ∀ mode, controlCallMode term = some mode → mode ≠ .tail →
      roundLayout linked.edit round.candidates.val old.currentModule (old.frame.point.pc + 1) =
        new.frame.point.pc + 1)
    (reads : ∀ arg ∈ Compaction.blockOperands (.control term),
      arg.read new.frame.regs = arg.read old.frame.regs) :
    MatchedMachineResult (PairedRound insertion runtime)
      (FullSsa.step runtime source old) (FullSsa.step runtime target new) := by
  have supported := reference_code_shape linked.lowerSource read
  obtain ⟨block, oldAt, point⟩ := activation.location
  have blockEq := Option.some.inj (oldAt.symm.trans read)
  subst block
  have direct := point.direct_entry activation.originalLink activation.originalResolve
  have inModule : old.currentModule = activation.originalFunction.mod_atom.val :=
    activation.history.functionRun.inModule
  rw [← inModule] at direct
  have targetHandlers := same.empty_handlers noHandlers
  have ctx (mode : CallMode) (modeAt : controlCallMode term = some mode) :
      MatchedCallContext (roundLayout linked.edit round.candidates.val)
        (insertion.maskAt activation.start) masks insertion.maskAt (ReferenceEntry p) mode
        old new (PairedRound insertion runtime) :=
    ⟨same, adjacent mode modeAt, noHandlers.1, targetHandlers.1, noHandlers.2, targetHandlers.2,
      activation.call_post checked fits rowsFit nonempty graphFits facts callers same read modeAt⟩
  obtain ⟨exports, closures, _⟩ := linked.edit.reference_tables linked.relocates
    (linked.linked_closures fits rowsFit) linked.lowerSource linked.lowerTarget
  rw [FullSsa.step, FullSsa.step, read, targetAt]
  exact reference_nonlocal_matches runtime supported nonlocal direct ctx exports closures
    (fun _ _ _ _ found => linked_reference_function_entry linked.lowerSource externalEntries found)
    (fun _ _ _ found => linked_reference_closure_entry linked.lowerSource found)
    (callers.match_return checked fits rowsFit same) id reads

end BeamcProofs.Opt.FullPassSound.Licm
