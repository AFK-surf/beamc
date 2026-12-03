import BeamcProofs.Opt.Extracted.LiftPure
import BeamcProofs.Opt.Extracted.ProgramSimulation
import BeamcProofs.Opt.Extracted.LiftCompare

namespace BeamcProofs.Opt.Extracted.LiftBlock

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine Result
open ProgramSimulation (Steps)

/-- Pair consecutive continuing steps without dropping observable events. -/
inductive StepsTogether (runtime : Runtime World) (beam : FullBeam.Program)
    (ssap : FullSsa.Program) : State World → State World → Trace → State World → State World → Prop
  | endBlock (source target) : StepsTogether runtime beam ssap source target [] source target
  | instruction {source target source' target' sourceEnd targetEnd} {events rest} :
      FullBeam.step runtime beam source = .next events source' →
      FullSsa.step runtime ssap target = .next events target' →
      StepsTogether runtime beam ssap source' target' rest sourceEnd targetEnd →
      StepsTogether runtime beam ssap source target (events ++ rest) sourceEnd targetEnd

theorem StepsTogether.append
    {runtime : Runtime World} {beam : FullBeam.Program} {ssap : FullSsa.Program}
    {source target sourceMid targetMid sourceEnd targetEnd : State World} {first last : Trace}
    (initial : StepsTogether runtime beam ssap source target first sourceMid targetMid)
    (suffix : StepsTogether runtime beam ssap sourceMid targetMid last sourceEnd targetEnd) :
    StepsTogether runtime beam ssap source target (first ++ last) sourceEnd targetEnd := by
  induction initial with
  | endBlock => exact suffix
  | instruction beamStep ssaStep _ rest =>
    simpa only [List.append_assoc] using StepsTogether.instruction beamStep ssaStep (rest suffix)

theorem StepsTogether.project
    {runtime : Runtime World} {beam : FullBeam.Program} {ssap : FullSsa.Program}
    {source target sourceEnd targetEnd : State World} {events : Trace}
    (steps : StepsTogether runtime beam ssap source target events sourceEnd targetEnd) :
    Steps (FullBeam.step runtime beam) source events sourceEnd ∧
    Steps (FullSsa.step runtime ssap) target events targetEnd := by
  induction steps with
  | endBlock => exact ⟨.refl _, .refl _⟩
  | instruction beamStep ssaStep _ rest =>
    exact ⟨.next beamStep rest.1, .next ssaStep rest.2⟩

/-- Continue a paired execution at the successor of a production forward jump.
The target continuation sees the block parameters written by the SSA edge. -/
theorem StepsTogether.follow_forward_jump
    {runtime : Runtime World} {beam : FullBeam.Program} {ssap : FullSsa.Program}
    {source target sourceEnd targetEnd : State World} {events : Trace}
    {pc : Nat} {edge : FullSsa.Edge} {args : List (Nat × FullVal)}
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? = some (.jump pc))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.condBr (.constant (.bool true)) edge edge)))
    (read : edge.arguments.mapM (fun (dst, operand) =>
      (operand.read target.frame.regs).map (dst, ·)) = some args)
    (beamForward : source.frame.point.pc < pc)
    (ssaForward : target.frame.point.pc < edge.target)
    (suffix : StepsTogether runtime beam ssap (source.atPc pc)
      ((target.withRegs (args.foldl (fun regs (dst, value) => regs.write dst value)
        target.frame.regs)).atPc edge.target) events sourceEnd targetEnd) :
    StepsTogether runtime beam ssap source target events sourceEnd targetEnd := by
  obtain ⟨beamStep, ssaStep⟩ := LiftBridge.forward_jump_steps runtime beam ssap source target
    pc edge args beamCode ssaCode read beamForward ssaForward
  simpa only [List.nil_append] using StepsTogether.instruction beamStep ssaStep suffix

/-- Paired execution can continue from either successor chosen by the
reference projection of the production comparison guard. -/
theorem StepsTogether.follow_comparison_guard
    {runtime : Runtime World} {beam : FullBeam.Program} {ssap : FullSsa.Program}
    {source target sourceEnd targetEnd : State World} {events : Trace}
    {kind : ssa.CmpOp} {names : List String} {a b : FullBeam.Src}
    {left right : FullSsa.Operand} {x y : FullVal} {sourceFail targetFail : Nat}
    {passes : Bool}
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec (LiftCompare.comparisonPrim names kind) [a, b] [] (some sourceFail)))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.prim ⟨LiftCompare.comparisonPrim names kind, [left, right], [], some targetFail⟩))
    (beamLeft : a.read source.frame.regs = some x) (beamRight : b.read source.frame.regs = some y)
    (leftRead : left.read target.frame.regs = some x) (rightRead : right.read target.frame.regs = some y)
    (beamForward : source.frame.point.pc < sourceFail)
    (ssaForward : target.frame.point.pc < targetFail)
    (decides : LiftCompare.comparisonResult names x y kind = some passes)
    (suffix : StepsTogether runtime beam ssap
      (if passes then source.advance else source.atPc sourceFail)
      (if passes then target.advance else target.atPc targetFail) events sourceEnd targetEnd) :
    StepsTogether runtime beam ssap source target events sourceEnd targetEnd := by
  obtain ⟨beamStep, ssaStep⟩ := LiftCompare.guard_steps runtime beam ssap source target
    kind names a b left right x y sourceFail targetFail beamCode ssaCode beamLeft beamRight
    leftRead rightRead beamForward ssaForward passes decides
  simpa only [List.nil_append] using StepsTogether.instruction beamStep ssaStep suffix

/-- The singleton tuple consumes the result of the preceding constant on both machines.
The operand agreement at the second instruction follows from the first instruction's writes. -/
theorem lift_constant_then_tuple (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (constDst tupleDst : ssa.ValId) (constant : ssa.lift.TermConstant)
    (constCode tupleCode : ssa.SsaInstr) (tupleArgs : alloc.vec.Vec ssa.ValId)
    (beamConst beamTuple : Nat) (value : FullVal)
    (constantEmission : ssa.lift.constant_instr constDst constant = ok constCode)
    (constantType : f.val_types.val[constDst.val]? = some .Term)
    (resolved : LiftPure.constantValue link constant = some value)
    (tupleEmission : ssa.lift.make_tuple_instr tupleDst tupleArgs = ok tupleCode)
    (tupleFields : tupleArgs.val = [constDst])
    (beamFirst : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec .move [.lit value] [beamConst]))
    (beamSecond : (beam.code source.currentModule)[source.frame.point.pc + 1]? =
      some (.exec .makeTuple [.reg beamConst] [beamTuple]))
    (ssaFirst : ∀ code, CoreToFullSsa.instr f base entry constCode link = some code →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some code)
    (ssaSecond : ∀ code, CoreToFullSsa.instr f base entry tupleCode link = some code →
      (ssap.blocks target.currentModule)[target.frame.point.pc + 1]? = some code) :
    let source' := source.advance.withRegs (source.frame.regs.write beamConst value)
    let target' := target.advance.withRegs
      (target.frame.regs.write (CoreToFullSsa.slot entry constDst) value)
    StepsTogether runtime beam ssap source target []
      (source'.advance.withRegs (source'.frame.regs.write beamTuple (.tuple [value])))
      (target'.advance.withRegs
        (target'.frame.regs.write (CoreToFullSsa.slot entry tupleDst) (.tuple [value]))) := by
  dsimp only
  let source' := source.advance.withRegs (source.frame.regs.write beamConst value)
  let target' := target.advance.withRegs
    (target.frame.regs.write (CoreToFullSsa.slot entry constDst) value)
  change StepsTogether runtime beam ssap source target [] _ _
  obtain ⟨b₁, s₁⟩ := LiftPure.lift_constant runtime beam ssap source target f base entry link
    constDst constant constCode beamConst value constantEmission constantType resolved beamFirst ssaFirst
  obtain ⟨b₂, s₂⟩ := LiftPure.lift_make_tuple runtime beam ssap source' target' f base entry link
    tupleDst tupleArgs tupleCode [.reg beamConst] beamTuple [value] tupleEmission
    beamSecond ssaSecond
    (by simp [source', FullBeam.Src.read, RegFile.write, State.withRegs, State.advance, State.atPc])
    (by simp [target', tupleFields, CoreToFullSsa.operand, FullSsa.Operand.read, RegFile.write,
      State.withRegs, State.advance, State.atPc])
  exact .instruction b₁ s₁ (.instruction b₂ s₂ (.endBlock _ _))

end BeamcProofs.Opt.Extracted.LiftBlock
