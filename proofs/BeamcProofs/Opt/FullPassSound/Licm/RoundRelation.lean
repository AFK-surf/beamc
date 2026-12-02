import BeamcProofs.Opt.FullPassSound.Licm.Activation
import BeamcProofs.Opt.FullPassSound.Licm.RoundRegisters
import BeamcProofs.Opt.FullPassSound.Gvn.CallAgreement

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (slot blockPc)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

def selectedEntry (linked : LinkedHoistRound round source target external) : Point :=
  ⟨round.source.mod_atom.val, linked.edit.referenceBase⟩

def LinkedInsertion.maskAt (insertion : LinkedInsertion linked) (atEntry : Point) : Nat → Bool :=
  if atEntry = selectedEntry linked then insertion.mask else fun _ => false

def RoundActivation.registers {state : State World} (activation : RoundActivation linked runtime state)
    (insertion : LinkedInsertion linked) (actual : RegFile) : Prop :=
  activation.start = selectedEntry linked → RoundRegisters insertion runtime state actual

/-- Saved frames retain the original activation and the cached values in the
paired caller. On resumption the write comes from the actual saved instruction. -/
inductive RoundCallers (insertion : LinkedInsertion linked) (runtime : Runtime World) :
    List (Nat → Bool) → List Continuation → List Continuation → Prop where
  | nil : RoundCallers insertion runtime [] [] []
  | cons {before : State World} {caller saved : Continuation} {masks : List (Nat → Bool)}
      {targets : List Continuation} {term : Term}
      (activation : RoundActivation linked runtime before)
      (facts : activation.registers insertion saved.frame.regs)
      (beforeAgreement : RegistersAgree (insertion.maskAt activation.start)
        before.frame.regs saved.frame.regs)
      (targetDsts : saved.workerDsts.getD [saved.dst] = caller.workerDsts.getD [caller.dst])
      (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
      (frame : caller.frame = before.advance.frame)
      (continuation : (before.frame.point.pc + 1, caller.workerDsts.getD [caller.dst]) ∈
        controlSuccessors before.frame.point.pc [] term)
      (mode : ∃ m, controlCallMode term = some m ∧
        callDestinations m = some (caller.workerDsts.getD [caller.dst]))
      (earlier : RoundCallers insertion runtime masks before.stack targets) :
      RoundCallers insertion runtime (insertion.maskAt activation.start :: masks)
        (caller :: before.stack) (saved :: targets)

/-- A canonical pair uses the relocated PC and compares every register the
source can read. The selected frame also carries its loop-value history. -/
def PairedRound (insertion : LinkedInsertion linked) (runtime : Runtime World)
    (old new : State World) : Prop :=
  ∃ (activation : RoundActivation linked runtime old) (masks : List (Nat → Bool)),
    RoundCallers insertion runtime masks old.stack new.stack ∧
    StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt activation.start)
      masks old new ∧ activation.registers insertion new.frame.regs

theorem RoundActivation.entry_registers {insertion : LinkedInsertion linked}
    (nonempty : 0 < round.graph.succs.val.length)
    (fits : round.graph.succs.val.length ≤ opt.cfg.NONE.val)
    {point : Point} {initial : Process World} {args : List FullVal} {saved : List Continuation}
    (activation : RoundActivation linked runtime {State.initial point initial args with stack := saved})
    (starts : activation.start = point) :
    activation.registers insertion (State.initial point initial args).frame.regs := by
  intro selected
  refine ⟨PendingWrites.equal rfl, ?_⟩
  intro current address inside
  have initialPc : point.pc = linked.edit.referenceBase := congrArg Point.pc (starts.symm.trans selected)
  change current.pc linked.edit.referenceBase = point.pc at address
  rw [initialPc] at address
  have atRow : round.source.blocks.val[0]? = some linked.original.entry := by
    simpa only [List.head?_eq_getElem?] using linked.original.entryRead
  let entry : SourcePoint round.source :=
    ⟨0#u32, linked.original.entry, atRow, 0, Nat.zero_le _⟩
  have entryPc : entry.pc linked.edit.referenceBase = linked.edit.referenceBase := by
    simp [entry, SourcePoint.pc, blockPc]
  have equal := SourcePoint.pc_injective (address.trans entryPc.symm)
  subst current
  have outside := round.entry_outside nonempty fits
  change bmem round.body (0 : Nat) = true at inside
  rw [outside] at inside
  cases inside

theorem PairedRound.initial {insertion : LinkedInsertion linked}
    (nonempty : 0 < round.graph.succs.val.length)
    (fits : round.graph.succs.val.length ≤ opt.cfg.NONE.val)
    {point : Point} (entry : ReferenceEntry p point) (initial : Process World) (args : List FullVal) :
    PairedRound insertion runtime (State.initial point initial args)
      (State.initial ((roundLayout linked.edit round.candidates.val).point point) initial args) := by
  obtain ⟨activation, starts⟩ := RoundActivation.initial
    (linked := linked) (runtime := runtime) point entry initial args []
  exact ⟨activation, [], .nil, ⟨⟨rfl, RegistersAgree.refl _ _⟩, .nil, rfl⟩,
    activation.entry_registers nonempty fits starts⟩

/-- The deleted source PC is one of the coordinates the production scan
actually recorded, in the selected activation. -/
def AtMovedInstruction {state : State World} (activation : RoundActivation linked runtime state) : Prop :=
  activation.start = selectedEntry linked ∧
    ∃ (index : Nat) (position : U32 × U32), round.candidates.val[index]? = some position ∧
      state.frame.point.pc = blockPc round.source linked.edit.referenceBase position.1.val + position.2.val

theorem PairedRound.replay_one {insertion : LinkedInsertion linked} (rows : LinkedRetainedRows linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments round.source = ok graph → graph.slist.val.length < 2 ^ 32)
    {old new : State World} {activation : RoundActivation linked runtime old}
    {masks : List (Nat → Bool)}
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val)
      (insertion.maskAt activation.start) masks old new)
    (registers : activation.registers insertion new.frame.regs)
    (noHandlers : old.frame.handlers = [])
    (moved : AtMovedInstruction activation) :
    ∃ after, FullSsa.step runtime source old = .next [] after ∧ PairedRound insertion runtime after new ∧
      after.currentModule = old.currentModule ∧ after.frame.point.pc = old.frame.point.pc + 1 := by
  obtain ⟨selected, index, position, atIndex, currentPc⟩ := moved
  obtain ⟨initial, args, history⟩ := activation.selected_run selected
  have atModule : old.currentModule = round.source.mod_atom.val := history.functionRun.inModule
  have inside := history.functionRun.inFunction linked.original.closed
  have bounded : index < insertion.bodies.length :=
    insertion.length.symm ▸ (List.getElem?_eq_some_iff.mp atIndex).1
  obtain ⟨candidate, origin, inLoop, _, ⟨shape⟩⟩ :=
    insertion.origin (List.getElem?_eq_getElem bounded)
  have sameCandidate := Option.some.inj (origin.symm.trans atIndex)
  subst candidate
  let point : SourcePoint round.source := ⟨position.1, shape.row, shape.rowAt, position.2.val,
    (List.getElem?_eq_some_iff.mp shape.operationAt).1.le⟩
  have cache := (registers selected).loop point currentPc.symm inLoop
  obtain ⟨after, runs, localStep, pc, modAtom, process, stack, pending, cached, address,
    physical, member, value, follows⟩ :=
    insertion.replay_flow rows checked fits rowsFit edgesFit atModule inside cache
      (registers selected).pending atIndex currentPc
  obtain ⟨active, remains⟩ := activation.localStep noHandlers localStep
  have nextRelation : StateAgreement (roundLayout linked.edit round.candidates.val)
      (insertion.maskAt active.start) masks after new := by
    rw [remains]
    refine ⟨⟨?_, ?_⟩, stack.symm ▸ same.callers, same.process.trans process.symm⟩
    · calc
        {new.frame with regs := after.frame.regs} =
            {(roundLayout linked.edit round.candidates.val).frame old.frame with regs := after.frame.regs} :=
          congrArg (fun frame : Frame => {frame with regs := after.frame.regs}) same.frame.control
        _ = (roundLayout linked.edit round.candidates.val).frame after.frame := by
          have nextPc : roundLayout linked.edit round.candidates.val old.currentModule (old.frame.point.pc + 1) =
              roundLayout linked.edit round.candidates.val old.currentModule old.frame.point.pc := by simpa only [pc] using address
          rw [follows]
          simp only [PcLayout.frame, PcLayout.point, State.advance, State.atPc, State.withRegs]
          change roundLayout linked.edit round.candidates.val old.frame.point.modAtom (old.frame.point.pc + 1) =
            roundLayout linked.edit round.candidates.val old.frame.point.modAtom old.frame.point.pc at nextPc
          rw [nextPc]
    · intro slot kept
      have unmodified : slot ∉ insertion.bodies.flatMap PrimBlock.replacements := by
        intro appeared
        simp [LinkedInsertion.maskAt, selected, LinkedInsertion.mask, appeared] at kept
      rw [follows]
      change old.frame.regs.write physical value slot = _
      rw [(RegisterEffect.write _ _ _).unchanged slot (by
        intro written
        have eq := List.mem_singleton.mp written
        exact unmodified (eq.symm ▸ member))]
      exact same.frame.registers slot kept
  exact ⟨after, runs, ⟨active, masks, stack.symm ▸ callers, nextRelation,
    fun _ => ⟨pending, fun _ _ _ => cached⟩⟩, modAtom, pc⟩

theorem replay_until_retained {insertion : LinkedInsertion linked} (rows : LinkedRetainedRows linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments round.source = ok graph → graph.slist.val.length < 2 ^ 32)
    {old new : State World} (reached : ProgramReachable runtime source old)
    (paired : PairedRound insertion runtime old new) :
    ∃ n retained, Segment (FullSsa.step runtime source) old n [] retained ∧
      ProgramReachable runtime source retained ∧
      ∃ (activation : RoundActivation linked runtime retained) (masks : List (Nat → Bool)),
        RoundCallers insertion runtime masks retained.stack new.stack ∧
        StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt activation.start)
          masks retained new ∧ activation.registers insertion new.frame.regs ∧ ¬ AtMovedInstruction activation := by
  classical
  obtain ⟨activation, masks, callers, same, facts⟩ := paired
  by_cases atMoved : AtMovedInstruction activation
  · obtain ⟨after, runs, agrees, inModule, advances⟩ :=
      PairedRound.replay_one rows checked fits rowsFit edgesFit callers same facts
        (empty_reference_handlers linked.lowerSource reached).1 atMoved
    obtain ⟨n, retained, later, found, active⟩ :=
      replay_until_retained rows checked fits rowsFit edgesFit (.next reached runs) agrees
    exact ⟨n + 1, retained, .cons runs later, found, active⟩
  · exact ⟨0, old, .nil _, reached, activation, masks, callers, same, facts, atMoved⟩
termination_by (source.blocks old.currentModule).size - old.frame.point.pc
decreasing_by
  obtain ⟨_, code, _⟩ := activation.location
  have within := (Array.getElem?_eq_some_iff.mp code).1
  rw [inModule, advances]
  omega

end BeamcProofs.Opt.FullPassSound.Licm
