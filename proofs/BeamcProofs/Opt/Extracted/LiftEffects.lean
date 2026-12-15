import BeamcCore.Abi.Funs
import BeamcProofs.Opt.Extracted.LiftCalls
import BeamcProofs.Opt.Extracted.LiftPure

namespace BeamcProofs.Opt.Extracted.LiftEffects

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine Result

theorem lower_send (ctx : Frontend.Context) (pc : Nat)
    (ins : beamc_core.beam.BeamInstr) (opcode : ins.opcode.val = 20)
    (shape : ins.args.val = []) :
    Frontend.lowerInstruction ctx pc ins = some [.exec .send [.reg 0, .reg 1] [0]] := by
  simp only [Frontend.lowerInstruction, opcode, shape]
  rfl

theorem lift_send (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (dst pid msg : ssa.ValId) (emitted : ssa.SsaInstr)
    (destination value reply : FullVal) (world : World)
    (emission : ssa.lift.send_instr dst pid msg = ok emitted)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec .send [.reg 0, .reg 1] [0]))
    (layout : ∀ code, CoreToFullSsa.instr f base entry emitted link = some code →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some code)
    (beamPid : source.frame.regs 0 = some destination)
    (beamMsg : source.frame.regs 1 = some value)
    (ssaPid : (CoreToFullSsa.operand entry pid).read target.frame.regs = some destination)
    (ssaMsg : (CoreToFullSsa.operand entry msg).read target.frame.regs = some value)
    (process : target.process = source.process)
    (send : runtime.send source.process.world source.process.pid destination value =
      (.returned reply, world)) :
    FullBeam.step runtime beam source =
      .next [.evSend source.process.pid destination value]
        { source.advance.withRegs (source.frame.regs.write 0 value) with
          process := { source.process with world } } ∧
    FullSsa.step runtime ssap target =
      .next [.evSend source.process.pid destination value]
        { target.advance.withRegs (target.frame.regs.write (CoreToFullSsa.slot entry dst) value) with
          process := { target.process with world } } := by
  have shape : emitted = .Send dst pid msg false := by
    simpa only [ssa.lift.send_instr, Result.ok.injEq] using emission.symm
  subst emitted
  have ssaCode := layout (.prim ⟨.send, [CoreToFullSsa.operand entry pid,
    CoreToFullSsa.operand entry msg], [CoreToFullSsa.slot entry dst], none⟩) rfl
  constructor
  · simp [FullBeam.step, beamCode, FullBeam.exec, FullBeam.Src.read, Prim.eval,
      beamPid, beamMsg, send, RegFile.writeMany]
  · simp [FullSsa.step, ssaCode, FullSsa.exec, FullSsa.execPrim, Prim.eval,
      ssaPid, ssaMsg, process, send, FullSsa.bindResults]
    rfl

theorem lower_call_fun (ctx : Frontend.Context) (pc : Nat)
    (ins : beamc_core.beam.BeamInstr) (arity : U64) (opcode : ins.opcode.val = 75)
    (shape : ins.args.val = [.Unsigned arity]) (valid : arity.val ≤ 255) :
    Frontend.lowerInstruction ctx pc ins =
      some [.callFun (.reg arity.val) ((List.range arity.val).map FullBeam.Src.reg) (.keep 0)] := by
  simp only [Frontend.lowerInstruction, opcode, shape]
  change (Option.map (· :: [])
    ((if arity.val ≤ 255 then some ((List.range arity.val).map FullBeam.Src.reg) else none).bind
      fun args => some (FullBeam.Instr.callFun (.reg arity.val) args (.keep 0)))) = _
  simp [valid]

theorem closure_call_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) (dst funId : ssa.ValId) (args : alloc.vec.Vec ssa.ValId)
    (emitted : ssa.SsaInstr)
    (emission : ssa.lift.call_instr dst (.Closure funId) args none = ok emitted) :
    CoreToFullSsa.instr f base entry emitted link =
      some (.control (.callClosure (CoreToFullSsa.operand entry funId)
        (args.val.map (CoreToFullSsa.operand entry)) (.keep (CoreToFullSsa.slot entry dst)))) := by
  have shape : emitted = .CallFun dst funId args none := by
    simpa only [ssa.lift.call_instr, Result.ok.injEq] using emission.symm
  subst emitted
  rfl

theorem closure_steps (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (src : FullBeam.Src) (operand : FullSsa.Operand)
    (sources : List FullBeam.Src) (operands : List FullSsa.Operand)
    (sourceMode targetMode : CallMode) (closure : FullVal) (values : List FullVal)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.callFun src sources sourceMode))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.callClosure operand operands targetMode)))
    (beamFun : src.read source.frame.regs = some closure)
    (ssaFun : operand.read target.frame.regs = some closure)
    (beamRead : sources.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (ssaRead : operands.mapM (FullSsa.Operand.read target.frame.regs) = some values) :
    FullBeam.step runtime beam source =
      callFun runtime beam.exports beam.funs source closure values sourceMode ∧
    FullSsa.step runtime ssap target =
      callFun runtime ssap.exports ssap.funs target closure values targetMode := by
  constructor
  · simp [FullBeam.step, beamCode, FullBeam.exec, beamFun, beamRead]
  · simp [FullSsa.step, ssaCode, FullSsa.exec, FullSsa.execTerm, ssaFun, ssaRead]

theorem lift_call_closure (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (dst funId : ssa.ValId) (args : alloc.vec.Vec ssa.ValId) (emitted : ssa.SsaInstr)
    (funSrc : FullBeam.Src) (sources : List FullBeam.Src) (closure : FullVal)
    (values : List FullVal)
    (emission : ssa.lift.call_instr dst (.Closure funId) args none = ok emitted)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.callFun funSrc sources (.keep 0)))
    (layout : ∀ code, CoreToFullSsa.instr f base entry emitted link = some code →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some code)
    (beamFun : funSrc.read source.frame.regs = some closure)
    (ssaFun : (CoreToFullSsa.operand entry funId).read target.frame.regs = some closure)
    (beamRead : sources.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (ssaRead : (args.val.map (CoreToFullSsa.operand entry)).mapM
      (FullSsa.Operand.read target.frame.regs) = some values) :
    FullBeam.step runtime beam source =
      callFun runtime beam.exports beam.funs source closure values (.keep 0) ∧
    FullSsa.step runtime ssap target =
      callFun runtime ssap.exports ssap.funs target closure values (.keep (CoreToFullSsa.slot entry dst)) := by
  exact closure_steps runtime beam ssap source target _ _ _ _ _ _ _ _ beamCode
    (layout _ (closure_call_projection f base entry link dst funId args emitted emission))
    beamFun ssaFun beamRead ssaRead

theorem lift_make_fun (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (f callee : ssa.SsaFunction) (base pc : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) (fnEntry : LocalFunEntry)
    (dst : ssa.ValId) (id : ssa.FuncId) (free : alloc.vec.Vec ssa.ValId) (emitted : ssa.SsaInstr)
    (sources : List FullBeam.Src) (beamDst : Nat) (values : List FullVal)
    (emission : ssa.lift.make_fun_instr dst id free = ok emitted)
    (resolved : link.callee id = some (callee, pc))
    (funEntry : link.funs callee.mod_atom.val (link.closureKey callee.mod_atom.val id.val) = some fnEntry)
    (captures : fnEntry.signature.captures = free.val.length)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec (.makeFun (.local callee.mod_atom.val (link.closureKey callee.mod_atom.val id.val) fnEntry.signature.arity))
        sources [beamDst]))
    (layout : ∀ code, CoreToFullSsa.instr f base entry emitted link = some code →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some code)
    (beamRead : sources.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (ssaRead : (free.val.map (CoreToFullSsa.operand entry)).mapM
      (FullSsa.Operand.read target.frame.regs) = some values) :
    let closure := FullVal.fn (.local callee.mod_atom.val (link.closureKey callee.mod_atom.val id.val) fnEntry.signature.arity) values
    FullBeam.step runtime beam source =
      .next [] (source.advance.withRegs (source.frame.regs.write beamDst closure)) ∧
    FullSsa.step runtime ssap target =
      .next [] (target.advance.withRegs
        (target.frame.regs.write (CoreToFullSsa.slot entry dst) closure)) := by
  have shape : emitted = .MakeFun dst id free := by
    simpa only [ssa.lift.make_fun_instr, Result.ok.injEq] using emission.symm
  subst emitted
  exact LiftPure.pure_steps runtime beam ssap source target
    (.makeFun (.local callee.mod_atom.val (link.closureKey callee.mod_atom.val id.val) fnEntry.signature.arity)) _ _ _ _ _ _
    beamCode (layout _ (by simp [CoreToFullSsa.instr, resolved, funEntry, captures]; rfl))
    beamRead ssaRead rfl rfl

theorem lower_function_clause (ctx : Frontend.Context) (pc : Nat)
    (ins : beamc_core.beam.BeamInstr) (m n : U32) (arity : U64) (opcode : ins.opcode.val = 2)
    (shape : ins.args.val = [.Atom m, .Atom n, .Unsigned arity]) :
    Frontend.lowerInstruction ctx pc ins =
      some [.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)] := by
  simp only [Frontend.lowerInstruction, opcode, shape]
  rfl

theorem lower_reraise (ctx : Frontend.Context) (pc : Nat)
    (ins : beamc_core.beam.BeamInstr) (traceArg reasonArg : beamc_core.beam.BeamArg)
    (traceSrc reasonSrc : FullBeam.Src) (opcode : ins.opcode.val = 108)
    (shape : ins.args.val = [traceArg, reasonArg])
    (traceRead : ctx.src traceArg = some traceSrc) (reasonRead : ctx.src reasonArg = some reasonSrc) :
    Frontend.lowerInstruction ctx pc ins = some [.exec .reRaise [traceSrc, reasonSrc] []] := by
  simp only [Frontend.lowerInstruction, opcode, shape]
  change (Option.map (· :: []) (do
    let traceSrc ← ctx.src traceArg
    let reasonSrc ← ctx.src reasonArg
    return FullBeam.Instr.exec .reRaise [traceSrc, reasonSrc] [])) = _
  simp [traceRead, reasonRead]

theorem lift_reraise (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (traceId reasonId : ssa.ValId) (args : alloc.vec.Vec ssa.ValId) (emitted : ssa.SsaInstr)
    (traceSrc reasonSrc : FullBeam.Src) (raw reason : FullVal)
    (emission : ssa.lift.effect_primitive .ReRaise args none = ok emitted)
    (argumentOrder : args.val = [traceId, reasonId])
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec .reRaise [traceSrc, reasonSrc] []))
    (layout : ∀ code, CoreToFullSsa.instr f base entry emitted link = some code →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some code)
    (beamTrace : traceSrc.read source.frame.regs = some raw)
    (beamReason : reasonSrc.read source.frame.regs = some reason)
    (ssaTrace : (CoreToFullSsa.operand entry traceId).read target.frame.regs = some raw)
    (ssaReason : (CoreToFullSsa.operand entry reasonId).read target.frame.regs = some reason) :
    let exception := { cls := (unpackStacktrace raw).1, reason, stacktrace := (unpackStacktrace raw).2 }
    FullBeam.step runtime beam source = (source.raise exception).prepend [] ∧
    FullSsa.step runtime ssap target = (target.raise exception).prepend [] := by
  have shape : emitted = .Prim (alloc.vec.Vec.new ssa.ValId) .ReRaise args none :=
    (Result.ok_injective emission).symm
  subst emitted
  have ssaCode := layout (.prim ⟨.reRaise, [CoreToFullSsa.operand entry traceId,
    CoreToFullSsa.operand entry reasonId], [], none⟩) (by
      change some (FullSsa.Block.prim ⟨.reRaise, args.val.map (CoreToFullSsa.operand entry), [], none⟩) = _
      simp [argumentOrder])
  constructor
  · simp [FullBeam.step, beamCode, FullBeam.exec, Prim.eval, beamTrace, beamReason]
  · simp [FullSsa.step, ssaCode, FullSsa.exec, FullSsa.execPrim, Prim.eval, ssaTrace, ssaReason]

theorem finish_raise_block (blocks : Slice ssa.SsaBlock) (current : U32)
    (cls : U64) (reason : ssa.ValId) (inside : current.val < blocks.val.length) :
    ∃ out, ssa.lift.finish_raise blocks (some current) cls reason = ok (out, none) ∧
      out.val = blocks.val.set current.val
        { blocks.val[current.val] with term := .Raise cls reason } := by
  simpa only [ssa.lift.finish_raise] using
    LiftEmission.terminate_block_spec blocks current (.Raise cls reason) inside

/-- Project the lifter's error terminator using the ordinary SSA operand layout. -/
def raiseTerm (entry : List ssa.ValId) : ssa.SsaTerm → Option FullSsa.Term
  | .Raise cls reason =>
    if cls = beamc_core.abi.EXC_ERROR then
      some (.throwException .error (CoreToFullSsa.operand entry reason) (.constant .nil))
    else none
  | _ => none

theorem lift_function_clause (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (entry : List ssa.ValId)
    (blocks out : Slice ssa.SsaBlock) (current : U32) (reason : ssa.ValId)
    (inside : current.val < blocks.val.length)
    (emission : ssa.lift.finish_raise blocks (some current) 2#u64 reason = ok (out, none))
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)))
    (layout : ∀ b term, out.val[current.val]? = some b →
      raiseTerm entry b.term = some term →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some (.control term))
    (reasonRead : (CoreToFullSsa.operand entry reason).read target.frame.regs =
      some (.atom atomFunctionClause)) :
    FullBeam.step runtime beam source = source.raise ⟨.error, .atom atomFunctionClause, .nil⟩ ∧
    FullSsa.step runtime ssap target = target.raise ⟨.error, .atom atomFunctionClause, .nil⟩ := by
  obtain ⟨updated, same, shape⟩ := finish_raise_block blocks current 2#u64 reason inside
  rw [emission] at same
  have eq : out = updated := by simpa using same
  subst updated
  have actualBlock : out.val[current.val]? =
      some { blocks.val[current.val] with term := .Raise 2#u64 reason } := by
    rw [shape, List.getElem?_set_self inside]
  have ssaCode := layout _ _ actualBlock
    (show raiseTerm entry (.Raise 2#u64 reason) =
      some (.throwException .error (CoreToFullSsa.operand entry reason) (.constant .nil)) by
        simp [raiseTerm, beamc_core.abi.EXC_ERROR])
  constructor
  · simp [FullBeam.step, beamCode, FullBeam.exec, FullBeam.Src.read]
  · simp only [FullSsa.step, ssaCode, FullSsa.exec, FullSsa.execTerm, reasonRead]
    rfl

end BeamcProofs.Opt.Extracted.LiftEffects
