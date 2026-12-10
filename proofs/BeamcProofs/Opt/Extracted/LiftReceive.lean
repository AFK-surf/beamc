import BeamcProofs.Opt.Extracted.LiftCompare

namespace BeamcProofs.Opt.Extracted.LiftReceive

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine Result

private theorem wait_trace {α : Type} (step : TracedStep α) : step.prepend [] = step := by
  cases step <;> rfl

theorem lower_loop_rec (ctx : Frontend.Context) (pc : Nat)
    (ins : beamc_core.beam.BeamInstr) (label dst : beamc_core.beam.BeamArg)
    (opcode : ins.opcode.val = 23) (shape : ins.args.val = [label, dst])
    (failure slot : Nat)
    (jumpTarget : ctx.jumpTarget label = some failure)
    (register : Frontend.register dst = some slot) :
    Frontend.lowerInstruction ctx pc ins = some [.exec .loopRec [] [slot] (some failure)] := by
  simp only [Frontend.lowerInstruction, opcode, shape]
  change (Option.map (· :: []) (do
    let slot ← Frontend.register dst
    let failure ← ctx.jumpTarget label
    return FullBeam.Instr.exec .loopRec [] [slot] (some failure))) = _
  simp [jumpTarget, register]

theorem lower_wait_timeout (ctx : Frontend.Context) (pc : Nat)
    (ins : beamc_core.beam.BeamInstr) (label duration : beamc_core.beam.BeamArg)
    (opcode : ins.opcode.val = 26) (shape : ins.args.val = [label, duration])
    (resume : Nat) (timeout : FullBeam.Src)
    (jumpTarget : ctx.jumpTarget label = some resume)
    (read : ctx.src duration = some timeout) :
    Frontend.lowerInstruction ctx pc ins = some [.waitTimeout resume timeout] := by
  simp only [Frontend.lowerInstruction, opcode, shape]
  change (Option.map (· :: []) (do
    let resume ← ctx.jumpTarget label
    let timeout ← ctx.src duration
    return FullBeam.Instr.waitTimeout resume timeout)) = _
  simp [jumpTarget, read]

/-- The receive primitive falls through to a jump to the success block. The
failure jump is part of the primitive and both edges take no arguments. -/
def peekProjection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (emitted : ssa.SsaInstr) (term : ssa.SsaTerm) : Option (FullSsa.PrimBlock × FullSsa.Term) := do
  let .RecvPeek dst flag := emitted | none
  let .Branch cond yes yesArgs no noArgs := term | none
  if flag ≠ cond ∨ !yesArgs.val.isEmpty ∨ !noArgs.val.isEmpty then none else
    let success ← CoreToFullSsa.edge f base entry yes []
    let failure ← CoreToFullSsa.edge f base entry no []
    some (⟨.loopRec, [], [CoreToFullSsa.slot entry dst], some failure.target⟩,
      .branch success.target)

theorem peek_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (msg flag : ssa.ValId) (yes no : ssa.BlockId) (failureArgs : alloc.vec.Vec ssa.ValId)
    (emitted : ssa.SsaInstr) (success failure : FullSsa.Edge)
    (emission : ssa.lift.receive_peek_instr msg flag = ok emitted)
    (yesEdge : CoreToFullSsa.edge f base entry yes [] = some success)
    (noEdge : CoreToFullSsa.edge f base entry no [] = some failure)
    (noArgs : failureArgs.val = []) :
    peekProjection f base entry emitted
        (.Branch flag yes (alloc.vec.Vec.new ssa.ValId) no failureArgs) =
      some (⟨.loopRec, [], [CoreToFullSsa.slot entry msg], some failure.target⟩,
        .branch success.target) := by
  have shape : emitted = .RecvPeek msg flag := (Result.ok_injective emission).symm
  subst emitted
  simp [peekProjection, yesEdge, noEdge, noArgs]

theorem finish_peek_branch (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (blocks out : Slice ssa.SsaBlock) (current : U32)
    (msg flag : ssa.ValId) (yes no : ssa.BlockId) (failureArgs : alloc.vec.Vec ssa.ValId)
    (emitted : ssa.SsaInstr) (success failure : FullSsa.Edge)
    (inside : current.val < blocks.val.length)
    (emission : ssa.lift.receive_peek_instr msg flag = ok emitted)
    (finished : ssa.lift.finish_branch blocks (some current) flag yes no failureArgs =
      ok (out, some yes))
    (yesEdge : CoreToFullSsa.edge f base entry yes [] = some success)
    (noEdge : CoreToFullSsa.edge f base entry no [] = some failure)
    (noArgs : failureArgs.val = []) :
    ∃ block, out.val[current.val]? = some block ∧
      peekProjection f base entry emitted block.term =
        some (⟨.loopRec, [], [CoreToFullSsa.slot entry msg], some failure.target⟩,
          .branch success.target) := by
  obtain ⟨updated, run, shape⟩ :=
    LiftCompare.finish_branch_block blocks current flag yes no failureArgs inside
  rw [finished] at run
  have same : out = updated := by simpa using run
  subst updated
  refine ⟨_, by rw [shape, List.getElem?_set_self inside], ?_⟩
  exact peek_projection f base entry msg flag yes no failureArgs emitted success failure
    emission yesEdge noEdge noArgs

theorem peek_success_steps (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (beamDst ssaDst sourceFail targetFail : Nat) (msg : Message)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec .loopRec [] [beamDst] (some sourceFail)))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.prim ⟨.loopRec, [], [ssaDst], some targetFail⟩))
    (beamPeek : (source.process.fetchSignals runtime).mailbox.peek = some msg)
    (ssaPeek : (target.process.fetchSignals runtime).mailbox.peek = some msg) :
    FullBeam.step runtime beam source =
      .next [] { source.advance.withRegs (source.frame.regs.write beamDst msg.value) with
        process := { (source.process.fetchSignals runtime) with mailbox := { (source.process.fetchSignals runtime).mailbox with peeked := some msg } } } ∧
    FullSsa.step runtime ssap target =
      .next [] { target.advance.withRegs (target.frame.regs.write ssaDst msg.value) with
        process := { (target.process.fetchSignals runtime) with mailbox := { (target.process.fetchSignals runtime).mailbox with peeked := some msg } } } := by
  constructor
  · simp [FullBeam.step, beamCode, FullBeam.exec, Prim.eval, beamPeek, RegFile.writeMany]
  · simp [FullSsa.step, ssaCode, FullSsa.exec, FullSsa.execPrim, Prim.eval, ssaPeek, FullSsa.bindResults]
    rfl

theorem peek_empty_steps (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (beamDst ssaDst sourceFail targetFail : Nat)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec .loopRec [] [beamDst] (some sourceFail)))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.prim ⟨.loopRec, [], [ssaDst], some targetFail⟩))
    (beamEmpty : (source.process.fetchSignals runtime).mailbox.peek = none)
    (ssaEmpty : (target.process.fetchSignals runtime).mailbox.peek = none) :
    FullBeam.step runtime beam source =
      jump runtime { source with process :=
        { (source.process.fetchSignals runtime) with mailbox := { (source.process.fetchSignals runtime).mailbox with peeked := none } } } sourceFail ∧
    FullSsa.step runtime ssap target =
      jump runtime { target with process :=
        { (target.process.fetchSignals runtime) with mailbox := { (target.process.fetchSignals runtime).mailbox with peeked := none } } } targetFail := by
  constructor
  · simp [FullBeam.step, beamCode, FullBeam.exec, Prim.eval, beamEmpty, wait_trace]
  · simp [FullSsa.step, ssaCode, FullSsa.exec, FullSsa.execPrim, Prim.eval, ssaEmpty, wait_trace]

/-- The following jump supplies the resume edge for a waiting instruction.
The timeout fall-through of a timed wait takes a separate jump. -/
def waitProjection (runtime : Runtime World) (f : ssa.SsaFunction)
    (base : Nat) (entry : List ssa.ValId)
    (emitted : ssa.SsaInstr) (term : ssa.SsaTerm) : Option (FullSsa.Term × Option FullSsa.Term) := do
  let .RecvWait timeout timeoutBlock := emitted | none
  let .Jump resume resumeArgs := term | none
  if !resumeArgs.val.isEmpty then none else
    let destination ← CoreToFullSsa.edge f base entry resume []
    match timeout, timeoutBlock with
    | none, none => some (.recvWait destination.target (.constant (.atom runtime.infinityAtom)), none)
    | some duration, some target => do
      let onTimeout ← CoreToFullSsa.edge f base entry target []
      some (.recvWait destination.target (CoreToFullSsa.operand entry duration),
        some (.branch onTimeout.target))
    | _, _ => none

theorem wait_projection (runtime : Runtime World) (f : ssa.SsaFunction)
    (base : Nat) (entry : List ssa.ValId) (resume timedOut : ssa.BlockId)
    (resumeArgs : alloc.vec.Vec ssa.ValId) (duration : ssa.ValId) (emitted : ssa.SsaInstr)
    (destination timeout : FullSsa.Edge)
    (emission : ssa.lift.receive_wait_instr (some duration) (some timedOut) = ok emitted)
    (resumeEdge : CoreToFullSsa.edge f base entry resume [] = some destination)
    (timeoutEdge : CoreToFullSsa.edge f base entry timedOut [] = some timeout)
    (noArgs : resumeArgs.val = []) :
    waitProjection runtime f base entry emitted (.Jump resume resumeArgs) =
      some (.recvWait destination.target (CoreToFullSsa.operand entry duration),
        some (.branch timeout.target)) := by
  have shape : emitted = .RecvWait (some duration) (some timedOut) := (Result.ok_injective emission).symm
  subst emitted
  simp [waitProjection, resumeEdge, timeoutEdge, noArgs]

theorem wait_steps (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (src : FullBeam.Src) (op : FullSsa.Operand) (sourceResume targetResume : Nat) (duration : FullVal)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.waitTimeout sourceResume src))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.recvWait targetResume op)))
    (beamRead : src.read source.frame.regs = some duration)
    (ssaRead : op.read target.frame.regs = some duration) :
    FullBeam.step runtime beam source = waitTimeout runtime source sourceResume duration ∧
    FullSsa.step runtime ssap target = waitTimeout runtime target targetResume duration := by
  constructor
  · simp [FullBeam.step, beamCode, FullBeam.exec, beamRead]
  · simp [FullSsa.step, ssaCode, FullSsa.exec, FullSsa.execTerm, ssaRead]

theorem lift_wait_timeout (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (resume timedOut : ssa.BlockId) (resumeArgs : alloc.vec.Vec ssa.ValId)
    (duration : ssa.ValId) (emitted : ssa.SsaInstr) (destination timeout : FullSsa.Edge)
    (emission : ssa.lift.receive_wait_instr (some duration) (some timedOut) = ok emitted)
    (resumeEdge : CoreToFullSsa.edge f base entry resume [] = some destination)
    (timeoutEdge : CoreToFullSsa.edge f base entry timedOut [] = some timeout)
    (noArgs : resumeArgs.val = []) (src : FullBeam.Src) (sourceResume : Nat) (value : FullVal)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.waitTimeout sourceResume src))
    (layout : ∀ head tail, waitProjection runtime f base entry emitted (.Jump resume resumeArgs) =
      some (head, tail) → (ssap.blocks target.currentModule)[target.frame.point.pc]? = some (.control head))
    (beamRead : src.read source.frame.regs = some value)
    (ssaRead : (CoreToFullSsa.operand entry duration).read target.frame.regs = some value) :
    FullBeam.step runtime beam source = waitTimeout runtime source sourceResume value ∧
    FullSsa.step runtime ssap target = waitTimeout runtime target destination.target value := by
  exact wait_steps runtime beam ssap source target _ _ _ _ _ beamCode
    (layout _ _ (wait_projection runtime f base entry resume timedOut resumeArgs duration emitted
      destination timeout emission resumeEdge timeoutEdge noArgs)) beamRead ssaRead

end BeamcProofs.Opt.Extracted.LiftReceive
