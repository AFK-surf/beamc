import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePreemption

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Spec FullMachine FullSsa
open Compaction (blockOperands)

/-- Only surviving registers of the activation are compared. -/
def RegistersAgree (omitted : Nat → Bool) (source target : RegFile) : Prop :=
  ∀ slot, omitted slot = false → source slot = target slot

theorem RegistersAgree.refl (omitted : Nat → Bool) (regs : RegFile) :
    RegistersAgree omitted regs regs :=
  fun _ _ => rfl

theorem RegistersAgree.forget_eq {omitted : Nat → Bool} {source target : RegFile}
    (related : RegistersAgree omitted source target) :
    forgetRegisters omitted source = forgetRegisters omitted target := by
  funext slot
  cases forgotten : omitted slot with
  | false => simp [forgetRegisters, forgotten, related slot forgotten]
  | true => simp [forgetRegisters, forgotten]

theorem RegistersAgree.of_forget_eq {omitted : Nat → Bool} {source target : RegFile}
    (equal : forgetRegisters omitted source = forgetRegisters omitted target) :
    RegistersAgree omitted source target := by
  intro slot retained
  have same := congrFun equal slot
  simpa only [forgetRegisters, retained, Bool.false_eq_true, ite_false] using same

theorem RegistersAgree.write {omitted : Nat → Bool} {source target : RegFile}
    (related : RegistersAgree omitted source target) (slot : Nat) (value : FullVal) :
    RegistersAgree omitted (source.write slot value) (target.write slot value) := by
  intro index keep
  unfold RegFile.write
  split
  · rfl
  · exact related index keep

theorem RegistersAgree.writeMany {omitted : Nat → Bool} {source target updated : RegFile}
    (related : RegistersAgree omitted source target) {destinations : List Nat} {values : List FullVal}
    (written : source.writeMany destinations values = some updated) :
    ∃ next, target.writeMany destinations values = some next ∧ RegistersAgree omitted updated next := by
  induction destinations generalizing source target updated values with
  | nil =>
    cases values with
    | nil =>
      have same : source = updated := Option.some.inj written
      subst updated
      exact ⟨target, rfl, related⟩
    | cons value rest => cases written
  | cons first rest ih =>
    cases values with
    | nil => cases written
    | cons value values =>
      exact ih (related.write first value) written

private theorem RegistersAgree.foldWrites {omitted : Nat → Bool} {source target : RegFile}
    (related : RegistersAgree omitted source target) (writes : List (Nat × FullVal)) :
    let write := fun (regs : RegFile) (dst : Nat × FullVal) => regs.write dst.1 dst.2
    RegistersAgree omitted (writes.foldl write source) (writes.foldl write target) := by
  induction writes generalizing source target with
  | nil => exact related
  | cons update rest ih => exact ih (related.write update.1 update.2)

theorem RegistersAgree.bindResults {omitted : Nat → Bool} {source target updated : RegFile}
    (related : RegistersAgree omitted source target) {destinations : List Nat} {values : List FullVal}
    (written : FullSsa.bindResults source destinations values = some updated) :
    ∃ next, FullSsa.bindResults target destinations values = some next ∧ RegistersAgree omitted updated next := by
  unfold FullSsa.bindResults at written ⊢
  split at written
  · next length =>
    rw [ite_eq_left length]
    cases Option.some.inj written
    exact ⟨_, rfl, related.foldWrites _⟩
  · cases written

/-- A literal or retained operand can be read in either register file. -/
theorem RegistersAgree.read {omitted : Nat → Bool} {source target : RegFile}
    (related : RegistersAgree omitted source target) {operand : Operand}
    (live : ∀ slot ∈ operandSlots operand, omitted slot = false) :
    operand.read source = operand.read target := by
  cases operand with
  | constant => rfl
  | param index =>
    cases index with
    | zero => rfl
    | succ index => exact related index (live index (by simp [operandSlots]))

/-- Relocated frames have the same control fields and agree on the
registers retained by this individual activation. -/
structure FrameAgreement (layout : PcLayout) (omitted : Nat → Bool)
    (source target : Frame) : Prop where
  control : { target with regs := source.regs } = layout.frame source
  registers : RegistersAgree omitted source.regs target.regs

theorem FrameAgreement.atPc {layout : PcLayout} {omitted : Nat → Bool}
    {source target : Frame} (same : FrameAgreement layout omitted source target) (pc : Nat) :
    FrameAgreement layout omitted { source with point := { source.point with pc } }
      { target with point := { target.point with pc := layout source.point.modAtom pc } } := by
  obtain ⟨control, regs⟩ := same
  refine ⟨?_, regs⟩
  have sameModule : target.point.modAtom = source.point.modAtom := congrArg (fun f => f.point.modAtom) control
  have transported := congrArg
    (fun frame : Frame => { frame with point := { frame.point with pc := layout source.point.modAtom pc } }) control
  exact transported

theorem FrameAgreement.write {layout : PcLayout} {omitted : Nat → Bool} {source target : Frame}
    (same : FrameAgreement layout omitted source target) {first second : RegFile}
    (regs : RegistersAgree omitted first second) :
    FrameAgreement layout omitted { source with regs := first } { target with regs := second } := by
  exact ⟨congrArg (fun frame : Frame => { frame with regs := first }) same.control, regs⟩

/-- A saved caller remembers its own mask, independently of the callee's. -/
structure ContinuationAgreement (layout : PcLayout) (omitted : Nat → Bool)
    (source target : Continuation) : Prop where
  frame : FrameAgreement layout omitted source.frame target.frame
  destination : target.dst = source.dst
  worker : target.workerDsts = source.workerDsts
  /-- A relocated caller saves the protected-call exception edge relocated with its frame, as
  `PcLayout.continuation` does. -/
  handler : target.callHandler = source.callHandler.map (layout.handler source.frame.point.modAtom)

inductive StackAgreement (layout : PcLayout) :
    List (Nat → Bool) → List Continuation → List Continuation → Prop
  | nil : StackAgreement layout [] [] []
  | cons {omitted : Nat → Bool} {masks : List (Nat → Bool)} {source target : Continuation}
      {sources targets : List Continuation} :
      ContinuationAgreement layout omitted source target →
      StackAgreement layout masks sources targets →
      StackAgreement layout (omitted :: masks) (source :: sources) (target :: targets)

/-- The stack preserves caller-local register agreements while the active
frame has its own retained slots. -/
structure StateAgreement (layout : PcLayout) (omitted : Nat → Bool) (masks : List (Nat → Bool))
    (source target : State World) : Prop where
  frame : FrameAgreement layout omitted source.frame target.frame
  callers : StackAgreement layout masks source.stack target.stack
  process : target.process = source.process

theorem StateAgreement.atPc {layout : PcLayout} {omitted : Nat → Bool} {masks : List (Nat → Bool)}
    {source target : State World} (same : StateAgreement layout omitted masks source target) (pc : Nat) :
    StateAgreement layout omitted masks (source.atPc pc) (target.atPc (layout source.currentModule pc)) :=
  ⟨same.frame.atPc pc, same.callers, same.process⟩

theorem StateAgreement.withRegs {layout : PcLayout} {omitted : Nat → Bool} {masks : List (Nat → Bool)}
    {source target : State World} (same : StateAgreement layout omitted masks source target)
    {left right : RegFile} (regs : RegistersAgree omitted left right) :
    StateAgreement layout omitted masks (source.withRegs left) (target.withRegs right) :=
  ⟨same.frame.write regs, same.callers, same.process⟩

theorem StateAgreement.advance {layout : PcLayout} {omitted : Nat → Bool} {masks : List (Nat → Bool)}
    {source target : State World} (same : StateAgreement layout omitted masks source target)
    (adjacent : layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1) :
    StateAgreement layout omitted masks source.advance target.advance := by
  unfold State.advance
  rw [← adjacent]
  exact same.atPc _

theorem StateAgreement.withProcess {layout : PcLayout} {omitted : Nat → Bool} {masks : List (Nat → Bool)}
    {source target : State World} (same : StateAgreement layout omitted masks source target)
    (process : Process World) :
    StateAgreement layout omitted masks { source with process } { target with process } :=
  ⟨same.frame, same.callers, rfl⟩

theorem StateAgreement.charge {layout : PcLayout} {omitted : Nat → Bool} {masks : List (Nat → Bool)}
    {source target : State World} (same : StateAgreement layout omitted masks source target)
    (runtime : Runtime World) (cost : Nat) :
    (target.charge runtime cost).1 = (source.charge runtime cost).1 ∧
      StateAgreement layout omitted masks (source.charge runtime cost).2 (target.charge runtime cost).2 := by
  simp only [State.charge, same.process]
  exact ⟨True.intro, same.withProcess _⟩

theorem StateAgreement.point {layout : PcLayout} {omitted : Nat → Bool} {masks : List (Nat → Bool)}
    {source target : State World} (same : StateAgreement layout omitted masks source target) :
    target.frame.point = layout.point source.frame.point :=
  congrArg Frame.point same.frame.control

theorem StateAgreement.moduleAtom {layout : PcLayout} {omitted : Nat → Bool} {masks : List (Nat → Bool)}
    {source target : State World} (same : StateAgreement layout omitted masks source target) :
    target.currentModule = source.currentModule :=
  by simpa only [PcLayout.point, State.currentModule] using congrArg Point.modAtom same.point

/-- Observable step results agree, and continuing frames preserve the masks
associated with the actual local transfer, call or return. -/
inductive StepAgreement (layout : PcLayout) (omitted : Nat → Bool) (masks : List (Nat → Bool)) :
    TracedStep (State World) → TracedStep (State World) → Prop
  | stuck : StepAgreement layout omitted masks .stuck .stuck
  | done trace exit : StepAgreement layout omitted masks (.done trace exit) (.done trace exit)
  | next {trace source target} : StateAgreement layout omitted masks source target →
      StepAgreement layout omitted masks (.next trace source) (.next trace target)
  | blocked {trace source target} : StateAgreement layout omitted masks source target →
      StepAgreement layout omitted masks (.blocked trace source) (.blocked trace target)

theorem StepAgreement.prepend {layout : PcLayout} {omitted : Nat → Bool} {masks : List (Nat → Bool)}
    {source target : TracedStep (State World)} (same : StepAgreement layout omitted masks source target)
    (trace : Trace) : StepAgreement layout omitted masks (source.prepend trace) (target.prepend trace) := by
  cases same
  · exact .stuck
  · exact .done _ _
  · exact .next ‹_›
  · exact .blocked ‹_›

theorem StateAgreement.jump {layout : PcLayout} {omitted : Nat → Bool} {masks : List (Nat → Bool)}
    {source target : State World} (same : StateAgreement layout omitted masks source target)
    (runtime : Runtime World) (pc : Nat)
    (direction : layout source.currentModule pc ≤ target.frame.point.pc ↔ pc ≤ source.frame.point.pc) :
    StepAgreement layout omitted masks (FullMachine.jump runtime source pc)
      (FullMachine.jump runtime target (layout source.currentModule pc)) := by
  unfold FullMachine.jump
  by_cases backwards : pc ≤ source.frame.point.pc
  · rw [ite_eq_left backwards, ite_eq_left (direction.mpr backwards)]
    obtain ⟨trace, step⟩ := same.charge runtime 1
    change StepAgreement layout omitted masks
      (.next (source.charge runtime 1).1 ((source.charge runtime 1).2.atPc pc))
      (.next (target.charge runtime 1).1 ((target.charge runtime 1).2.atPc (layout source.currentModule pc)))
    rw [trace]
    exact .next (step.atPc pc)
  · rw [ite_eq_right backwards, ite_eq_right (mt direction.mp backwards)]
    exact .next (same.atPc pc)

def savedMasks (mode : CallMode) (current : Nat → Bool) (masks : List (Nat → Bool)) :
    List (Nat → Bool) :=
  match mode with
  | .tail => masks
  | _ => current :: masks

theorem StateAgreement.enterCall {layout : PcLayout} {omitted calleeMask : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World}
    (same : StateAgreement layout omitted masks source target)
    (adjacent : layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1)
    (pc : Point) (values : List FullVal) (mode : CallMode) :
    StepAgreement layout calleeMask (savedMasks mode omitted masks)
      (FullMachine.enterCall source pc values mode)
      (FullMachine.enterCall target (layout.point pc) values mode) := by
  have frame : FrameAgreement layout calleeMask ⟨pc, fun slot => values[slot]?, [], none⟩
      ⟨layout.point pc, fun slot => values[slot]?, [], none⟩ :=
    ⟨rfl, RegistersAgree.refl _ _⟩
  have caller := (same.advance adjacent).frame
  cases mode
  · exact .next ⟨frame, .cons ⟨caller, rfl, rfl, rfl⟩ same.callers, same.process⟩
  · exact .next ⟨frame, .cons ⟨caller, rfl, rfl, rfl⟩ same.callers, same.process⟩
  · exact .next ⟨frame, same.callers, same.process⟩

theorem StateAgreement.returnValues {layout : PcLayout} {omitted : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World}
    (same : StateAgreement layout omitted masks source target) (values : List FullVal) :
    StepAgreement layout (masks.head?.getD omitted) masks.tail
      (FullMachine.returnValues source values) (FullMachine.returnValues target values) := by
  obtain ⟨frame, callers, process⟩ := same
  cases source with
  | mk sourceFrame sourceStack sourceProcess =>
    cases target with
    | mk targetFrame targetStack targetProcess =>
      dsimp only at callers process
      cases callers with
      | nil =>
        cases values with
        | nil => exact .stuck
        | cons value tail =>
          cases tail
          · exact .done _ _
          · exact .stuck
      | @cons callerMask remaining old new left right paired tail =>
        simp only [FullMachine.returnValues]
        rw [paired.destination, paired.worker]
        cases written : old.frame.regs.writeMany (old.workerDsts.getD [old.dst]) values with
        | none =>
          have noResult : new.frame.regs.writeMany (old.workerDsts.getD [old.dst]) values = none := by
            cases h : new.frame.regs.writeMany (old.workerDsts.getD [old.dst]) values with
            | none => rfl
            | some updated =>
              have opposite : RegistersAgree callerMask new.frame.regs old.frame.regs :=
                fun slot keep => (paired.frame.registers slot keep).symm
              obtain ⟨_, existsWrite, _⟩ := opposite.writeMany h
              rw [written] at existsWrite
              cases existsWrite
          rw [noResult]
          exact .stuck
        | some updated =>
          obtain ⟨newRegs, written, both⟩ := paired.frame.registers.writeMany written
          rw [written]
          exact .next ⟨paired.frame.write both, tail, process⟩

theorem mapM_read_agreement {source target : RegFile} {rewrite : Operand → Operand}
    (operands : List Operand)
    (reads : ∀ arg ∈ operands, (rewrite arg).read target = arg.read source) :
    (operands.map rewrite).mapM (Operand.read target) = operands.mapM (Operand.read source) := by
  induction operands with
  | nil => rfl
  | cons arg rest ih =>
    simp only [List.map_cons, List.mapM_cons, reads arg List.mem_cons_self,
      ih (fun arg member => reads arg (List.mem_cons_of_mem _ member))]

private theorem RegistersAgree.bindBoth {omitted : Nat → Bool} {source target : RegFile}
    (same : RegistersAgree omitted source target) (destinations : List Nat)
    (values : List FullVal) :
    match FullSsa.bindResults source destinations values, FullSsa.bindResults target destinations values with
    | some left, some right => RegistersAgree omitted left right
    | none, none => True
    | _, _ => False := by
  unfold FullSsa.bindResults
  by_cases length : destinations.length = values.length
  · simpa only [ite_eq_left length] using same.foldWrites (destinations.zip values)
  · simp only [ite_eq_right length]

theorem StateAgreement.prim {layout : PcLayout} {omitted : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World}
    (same : StateAgreement layout omitted masks source target)
    (runtime : Runtime World) (block : PrimBlock) (rewrite : Operand → Operand)
    (sourceHandlers : source.frame.handlers = [])
    (targetHandlers : target.frame.handlers = [])
    (sourceSaved : ∀ saved ∈ source.stack, saved.frame.handlers = [] ∧ saved.callHandler = none)
    (targetSaved : ∀ saved ∈ target.stack, saved.frame.handlers = [] ∧ saved.callHandler = none)
    (adjacent : layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1)
    (direction : ∀ pc, block.failBlock = some pc →
      (layout source.currentModule pc ≤ target.frame.point.pc ↔
      pc ≤ source.frame.point.pc))
    (reads : ∀ arg ∈ block.args, (rewrite arg).read target.frame.regs = arg.read source.frame.regs) :
    StepAgreement layout omitted masks (execPrim runtime source block)
      (execPrim runtime target
        { block with args := block.args.map rewrite, failBlock := block.failBlock.map (layout source.currentModule) }) := by
  unfold execPrim
  simp only [mapM_read_agreement block.args reads, same.process, same.moduleAtom]
  cases evaluated : block.args.mapM (Operand.read source.frame.regs) with
  | none => exact .stuck
  | some args =>
    simp only
    cases outcome : block.op.eval runtime source.currentModule source.process args
    case malformed => exact .stuck
    case values definitions process trace =>
      have agree := same.frame.registers.bindBoth block.replacements definitions
      dsimp only
      cases writtenSource : bindResults source.frame.regs block.replacements definitions <;>
        cases writtenTarget : bindResults target.frame.regs block.replacements definitions <;>
        simp (config := {failIfUnchanged := false}) only [writtenSource, writtenTarget] at agree
      · exact .stuck
      · exact .next (((same.withProcess process).advance adjacent).withRegs agree)
    case failed exception process trace =>
      apply StepAgreement.prepend
      cases failedAt : block.failBlock with
      | some pc => exact (same.withProcess process).jump runtime pc (direction pc failedAt)
      | none =>
        change StepAgreement layout omitted masks
          ({source with process}.raise exception) ({target with process}.raise exception)
        unfold State.raise
        rw [unwind_empty_handlers process exception sourceHandlers sourceSaved,
          unwind_empty_handlers process exception targetHandlers targetSaved]
        exact .done _ _

/-- A primitive without a failure continuation may execute after a silent
prefix. The relation anchors the target at the beginning of the chunk, and
box or arithmetic evaluation occurs at its last instruction. -/
theorem StateAgreement.prim_without_failure_at_end {layout : PcLayout} {omitted : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World}
    (same : StateAgreement layout omitted masks source
      (target.atPc (layout source.currentModule source.frame.point.pc)))
    (runtime : Runtime World) (block : PrimBlock) (rewrite : Operand → Operand)
    (sourceHandlers : source.frame.handlers = [])
    (targetHandlers : target.frame.handlers = [])
    (sourceSaved : ∀ saved ∈ source.stack, saved.frame.handlers = [] ∧ saved.callHandler = none)
    (targetSaved : ∀ saved ∈ target.stack, saved.frame.handlers = [] ∧ saved.callHandler = none)
    (adjacent : layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1)
    (noFailure : block.failBlock = none)
    (reads : ∀ arg ∈ block.args, (rewrite arg).read target.frame.regs = arg.read source.frame.regs) :
    StepAgreement layout omitted masks (execPrim runtime source block)
      (execPrim runtime target {block with args := block.args.map rewrite, failBlock := none}) := by
  have moduleAt : target.currentModule = source.currentModule := same.moduleAtom
  have processAt : target.process = source.process := same.process
  unfold execPrim
  simp only [mapM_read_agreement block.args reads, moduleAt, processAt]
  cases evaluated : block.args.mapM (Operand.read source.frame.regs) with
  | none => exact .stuck
  | some args =>
    simp only
    cases outcome : block.op.eval runtime source.currentModule source.process args
    case malformed => exact .stuck
    case values definitions process trace =>
      have agree := same.frame.registers.bindBoth block.replacements definitions
      dsimp only
      cases writtenSource : bindResults source.frame.regs block.replacements definitions <;>
        cases writtenTarget : bindResults target.frame.regs block.replacements definitions <;>
        simp (config := {failIfUnchanged := false}) only [State.atPc, writtenSource, writtenTarget] at agree
      · exact .stuck
      · rename_i sourceRegs targetRegs
        have advanced := ((same.withProcess process).atPc (source.frame.point.pc + 1)).withRegs agree
        have targetAfter : (({target with process} : State World).advance.withRegs targetRegs) =
            ((({target with process} : State World).atPc
              (layout source.currentModule source.frame.point.pc)).atPc
                (layout source.currentModule (source.frame.point.pc + 1))).withRegs targetRegs := by
          simp only [State.advance, adjacent]
          rfl
        exact .next (targetAfter.symm ▸ advanced)
    case failed exception process trace =>
      apply StepAgreement.prepend
      simp only [noFailure]
      unfold State.raise
      rw [unwind_empty_handlers process exception sourceHandlers sourceSaved,
        unwind_empty_handlers process exception targetHandlers targetSaved]
      exact .done _ _

private theorem edge_read_agreement {source target : RegFile} {rewrite : Operand → Operand}
    (arguments : List (Nat × Operand))
    (reads : ∀ pair ∈ arguments, (rewrite pair.2).read target = pair.2.read source) :
    (arguments.map (fun pair => (pair.1, rewrite pair.2))).mapM
        (fun (dst, arg) => (arg.read target).map (dst, ·)) =
      arguments.mapM (fun (dst, arg) => (arg.read source).map (dst, ·)) := by
  induction arguments with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.map_cons, List.mapM_cons, reads first List.mem_cons_self,
      ih (fun pair member => reads pair (List.mem_cons_of_mem _ member))]

private theorem StateAgreement.edge {layout : PcLayout} {omitted : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World}
    (same : StateAgreement layout omitted masks source target) (runtime : Runtime World)
    (edge : Edge) (rewrite : Operand → Operand)
    (direction : layout source.currentModule edge.target ≤ target.frame.point.pc ↔
      edge.target ≤ source.frame.point.pc)
    (reads : ∀ pair ∈ edge.arguments, (rewrite pair.2).read target.frame.regs =
      pair.2.read source.frame.regs) :
    StepAgreement layout omitted masks (execEdge runtime source edge)
      (execEdge runtime target ⟨layout source.currentModule edge.target,
        edge.arguments.map (fun pair => (pair.1, rewrite pair.2))⟩) := by
  unfold execEdge
  simp only [edge_read_agreement edge.arguments reads]
  cases evaluated : edge.arguments.mapM
      (fun (dst, arg) => (arg.read source.frame.regs).map (dst, ·)) with
  | none => exact .stuck
  | some values => exact (same.withRegs (same.frame.registers.foldWrites values)).jump runtime _ direction

theorem StateAgreement.conditional {layout : PcLayout} {omitted : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World} {a b : Program}
    (same : StateAgreement layout omitted masks source target) (runtime : Runtime World)
    (condition : Operand) (yes no : Edge) (rewrite : Operand → Operand)
    (direction : ∀ pc, pc = yes.target ∨ pc = no.target →
      (layout source.currentModule pc ≤ target.frame.point.pc ↔
      pc ≤ source.frame.point.pc))
    (reads : ∀ arg ∈ controlOperands (.condBr condition yes no),
      (rewrite arg).read target.frame.regs = arg.read source.frame.regs) :
    StepAgreement layout omitted masks (execTerm runtime a source (.condBr condition yes no))
      (execTerm runtime b target (.condBr (rewrite condition)
        ⟨layout source.currentModule yes.target,
          yes.arguments.map (fun pair => (pair.1, rewrite pair.2))⟩
        ⟨layout source.currentModule no.target,
          no.arguments.map (fun pair => (pair.1, rewrite pair.2))⟩)) := by
  simp only [execTerm, reads condition (by simp [controlOperands])]
  split
  · rename_i side found
    cases side
    · exact same.edge runtime no rewrite (direction _ (.inr rfl)) (fun pair m =>
        reads pair.2 (by simp [controlOperands, List.mem_map_of_mem m]))
    · exact same.edge runtime yes rewrite (direction _ (.inl rfl)) (fun pair m =>
        reads pair.2 (by simp [controlOperands, List.mem_map_of_mem m]))
  · exact .stuck

theorem StateAgreement.folded_conditional {layout : PcLayout} {omitted : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World} {a b : Program}
    (same : StateAgreement layout omitted masks source target) (runtime : Runtime World)
    (condition : Operand) (yes no : Edge) (truth : Bool) (rewrite : Operand → Operand)
    (condHolds : condition.read source.frame.regs = some (.bool truth))
    (direction : ∀ pc, pc = (if truth then yes else no).target →
      (layout source.currentModule pc ≤ target.frame.point.pc ↔
      pc ≤ source.frame.point.pc))
    (reads : ∀ arg ∈ controlOperands (.condBr condition yes no),
      (rewrite arg).read target.frame.regs = arg.read source.frame.regs) :
    StepAgreement layout omitted masks (execTerm runtime a source (.condBr condition yes no))
      (execTerm runtime b target (.condBr (.constant (.bool true))
        ⟨layout source.currentModule (if truth then yes else no).target,
          (if truth then yes else no).arguments.map (fun pair => (pair.1, rewrite pair.2))⟩
        ⟨layout source.currentModule (if truth then yes else no).target,
          (if truth then yes else no).arguments.map (fun pair => (pair.1, rewrite pair.2))⟩)) := by
  simp only [execTerm, condHolds]
  simp only [Operand.read]
  cases truth
  · exact same.edge runtime no rewrite (direction _ rfl) (fun pair m =>
      reads pair.2 (by simp [controlOperands, List.mem_map_of_mem m]))
  · exact same.edge runtime yes rewrite (direction _ rfl) (fun pair m =>
      reads pair.2 (by simp [controlOperands, List.mem_map_of_mem m]))

theorem StateAgreement.checkReductions {layout : PcLayout} {omitted : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World} {a b : Program}
    (same : StateAgreement layout omitted masks source target) (runtime : Runtime World)
    (cost : Nat)
    (adjacent : layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1) :
    StepAgreement layout omitted masks (execTerm runtime a source (.checkReductions cost))
      (execTerm runtime b target (.checkReductions cost)) := by
  obtain ⟨trace, steps⟩ := same.charge runtime cost
  change StepAgreement layout omitted masks
    (.next (source.charge runtime cost).1 (source.charge runtime cost).2.advance)
    (.next (target.charge runtime cost).1 (target.charge runtime cost).2.advance)
  rw [trace]
  exact .next (steps.advance adjacent)

end BeamcProofs.Opt.FullPassSound.Gvn
