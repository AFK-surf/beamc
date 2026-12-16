import BeamcProofs.Opt.Extracted.LiftBridge

namespace BeamcProofs.Opt.Extracted.LiftCalls

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open Result ControlFlow
open BeamcProofs.Ssa (bind_eq_ok loop_ind push_ok)

private abbrev Arguments := alloc.vec.Vec ssa.ValId

private def mode (tail : Bool) : CallMode := if tail then .tail else .keep 0

theorem lower_import_call (ctx : Frontend.Context) (pc : Nat) (ins : beamc_core.beam.BeamInstr)
    (tail : Bool) (arity index : U64) (m n : Nat) (bound : arity.val ≤ 255)
    (op : ins.opcode.val = if tail then 78 else 7)
    (shape : ins.args.val = [.Unsigned arity, .Unsigned index])
    (resolved : ctx.import index.val = some (m, n, arity.val)) :
    Frontend.lowerInstruction ctx pc ins =
      some [.callExt m n ((List.range arity.val).map FullBeam.Src.reg) (mode tail)] := by
  let arguments := fun (declared : Nat) => if declared ≤ 255 then
    some ((List.range declared).map FullBeam.Src.reg) else none
  let decode : CallMode → Option FullBeam.Instr := fun callMode => do
    let (modAtom, funAtom, declared) ← ctx.import index.val
    if arity.val ≠ declared then none else
      return .callExt modAtom funAtom (← arguments declared) callMode
  have decoded (callMode : CallMode) :
      (decode callMode).map (· :: []) =
        some [.callExt m n ((List.range arity.val).map FullBeam.Src.reg) callMode] := by
    simp [decode, arguments, resolved, bound]
  cases tail
  · simp only [Bool.false_eq_true, ite_false, Frontend.lowerInstruction, op, shape]
    exact decoded (.keep 0)
  · simp only [ite_true, Frontend.lowerInstruction, op, shape]
    exact decoded .tail

theorem lower_local_call (ctx : Frontend.Context) (pc : Nat) (ins : beamc_core.beam.BeamInstr)
    (tail : Bool) (arity : U64) (label : U32) (index entryPc : Nat)
    (metadata : beamc_core.beam.BeamInstr) (m n : U32) (bound : arity.val ≤ 255)
    (op : ins.opcode.val = if tail then 6 else 4)
    (shape : ins.args.val = [.Unsigned arity, .Label label])
    (nonzero : label.val ≠ 0) (resolved : Frontend.target ctx.module label.val = some index)
    (positive : index ≠ 0) (header : ctx.module.code.val[index - 1]? = some metadata)
    (headerOp : metadata.opcode.val = 2)
    (headerArgs : metadata.args.val = [.Atom m, .Atom n, .Unsigned arity])
    (offset : ctx.offsets[index]? = some entryPc) :
    Frontend.lowerInstruction ctx pc ins =
      some [.callLocal entryPc ((List.range arity.val).map FullBeam.Src.reg) (mode tail)] := by
  let arguments := fun (declared : Nat) => if declared ≤ 255 then
    some ((List.range declared).map FullBeam.Src.reg) else none
  let decode : CallMode → Option FullBeam.Instr := fun callMode =>
    if label.val = 0 then none else do
      let index ← Frontend.target ctx.module label.val
      if index = 0 then none else
        let info ← ctx.module.code.val[index - 1]?
        let [.Atom _, .Atom _, .Unsigned declared] := info.args.val | none
        if info.opcode.val ≠ 2 ∨ declared.val ≠ arity.val then none else
          return .callLocal (← ctx.offsets[index]?) (← arguments arity.val) callMode
  have decoded (callMode : CallMode) :
      (decode callMode).map (· :: []) =
        some [.callLocal entryPc ((List.range arity.val).map FullBeam.Src.reg) callMode] := by
    simp [decode, arguments, nonzero, resolved, positive, header, headerOp, headerArgs,
      offset, bound]
  cases tail
  · simp only [Bool.false_eq_true, ite_false, Frontend.lowerInstruction, op, shape]
    exact decoded (.keep 0)
  · simp only [ite_true, Frontend.lowerInstruction, op, shape]
    exact decoded .tail

/-- A successful production argument scan of the contiguous x-register
prefix preserves the slot order, including a zero-argument call. -/
theorem collect_call_args_spec {regs : Slice (Option ssa.ValId)} {count : U32}
    {args : Arguments} (ids : List ssa.ValId)
    (countEq : ids.length = count.val)
    (defined : ∀ (i : Nat) (inside : i < ids.length),
      regs.val[i]? = some (some ids[i]))
    (run : ssa.lift.collect_call_args regs count = ok (.Ok args)) :
    args.val = ids := by
  simp only [ssa.lift.collect_call_args, lift, bind_ok] at run
  obtain ⟨⟨collected, error⟩, scanned, result⟩ := (bind_eq_ok _ _ _).mp run
  cases error
  case some failure => simp at result
  case none =>
    have same : collected = args := by simpa using result
    subst collected
    unfold ssa.lift.collect_call_args_loop at scanned
    have ordered : args.val = ids ∧ (none : Option ssa.lift.RegisterReadError) = none := by
      refine loop_ind _ (fun (state : Arguments × U32 × Option ssa.lift.RegisterReadError) =>
        count.val - state.2.1.val)
        (fun (acc, i, error) => i.val ≤ count.val ∧ error = none ∧ acc.val = ids.take i.val)
        (fun (acc, error) => acc.val = ids ∧ error = none)
        ?_ _ _ (by simp [alloc.vec.Vec.with_capacity]) scanned
      rintro ⟨acc, i, error⟩ ⟨bounded, rfl, collectedPrefix⟩
      by_cases more : i < count
      · have inside : i.val < ids.length := by rwa [countEq]
        have read := LiftEmission.read_register_value (reg := i) (defined i.val inside)
        constructor
        · intro result step
          simp [ssa.lift.collect_call_args_loop.body, more, read, bind_eq_ok] at step
        · intro result step
          have noError : core.option.Option.is_none (none : Option ssa.lift.RegisterReadError) =
              true := rfl
          simp only [ssa.lift.collect_call_args_loop.body, more, ite_true, noError,
            read, bind_ok] at step
          obtain ⟨⟨acc', error⟩, pushing, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨stored, pushed, pushedPair⟩ := (bind_eq_ok _ _ _).mp pushing
          have samePair : (stored, none) = (acc', error) := by simpa using pushedPair
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj samePair
          obtain ⟨i', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
          have same : (stored, i', none) = result := by simpa using step
          subst result
          have succ : i'.val = i.val + 1 := by
            have eq := UScalar.add_equiv i 1#u32
            rw [advanced] at eq
            simpa using eq.2.1
          refine ⟨⟨by omega, rfl, ?_⟩, by simp only; omega⟩
          rw [push_ok _ _ _ pushed, collectedPrefix, succ, List.take_succ_eq_append_getElem inside]
      · constructor
        · intro result step
          have same : (acc, none) = result := by
            simpa [ssa.lift.collect_call_args_loop.body, more] using step
          subst result
          have ended : count.val ≤ i.val := Nat.le_of_not_gt more
          have atEnd : i.val = ids.length := by omega
          simp [collectedPrefix, atEnd]
        · intro result step
          simp [ssa.lift.collect_call_args_loop.body, more] at step
    exact ordered.1

theorem direct_call_emission {dst : ssa.ValId} {callee : ssa.FuncId} {args : Arguments}
    {exc : Option ssa.BlockId} {emitted : ssa.SsaInstr}
    (run : ssa.lift.call_instr dst (.Direct callee) args exc = ok emitted) :
    ∃ dsts, emitted = .CallDirect dsts callee args exc ∧ dsts.val = [dst] := by
  unfold ssa.lift.call_instr at run
  dsimp only at run
  obtain ⟨dsts, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  refine ⟨dsts, by simpa using run.symm, ?_⟩
  rw [push_ok _ _ _ pushed]
  rfl

theorem local_call_translation {f callee : ssa.SsaFunction} {base pc : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {id : ssa.FuncId}
    {dst : ssa.ValId} {args : Arguments} {emitted : ssa.SsaInstr}
    (emission : ssa.lift.call_instr dst (.Direct id) args none = ok emitted)
    (resolved : link.callee id = some (callee, pc))
    (sameModule : callee.mod_atom.val = f.mod_atom.val) (conv : callee.conv = .Boxed)
    (arity : callee.param_types.val.length = args.val.length)
    (results : callee.ret_types.val.length = 1) :
    CoreToFullSsa.instr f base entry emitted link =
      some (.control (.callDirect pc (args.val.map (CoreToFullSsa.operand entry))
        (.keepMany [CoreToFullSsa.slot entry dst]))) := by
  obtain ⟨dsts, rfl, slots⟩ := direct_call_emission emission
  have retCount : callee.ret_types.val.length = dsts.val.length := by simp [results, slots]
  simpa only [slots, List.map_cons, List.map_nil] using
    (CoreToFullSsa.instr_boxed_local_call (base := base) (entry := entry)
      resolved sameModule conv arity retCount)

def tailTerm (args : Arguments) : ssa.lift.CallTarget → ssa.SsaTerm
  | .Direct callee => .TailCallDirect callee args
  | .Import m n => .TailCallBif m n args
  | .Apply m n => .TailCallApply m n args
  | .Closure funId => .TailCallFun funId args

theorem finish_tail_call_block (blocks : Slice ssa.SsaBlock) (current : U32)
    (target : ssa.lift.CallTarget) (args : Arguments) (inside : current.val < blocks.val.length) :
    ∃ out, ssa.lift.finish_tail_call blocks (some current) target args = ok (out, none) ∧
      out.val = blocks.val.set current.val
        { blocks.val[current.val] with term := tailTerm args target } := by
  obtain ⟨out, closed, shape⟩ :=
    LiftEmission.terminate_block_spec blocks current (tailTerm args target) inside
  refine ⟨out, ?_, shape⟩
  cases target <;> simpa only [ssa.lift.finish_tail_call, tailTerm, bind_ok] using closed

/-- The production terminator update exposes the selected tail-call form to
the same function link and argument projection used by the full SSA model. -/
theorem finish_tail_call_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (link : CoreToFullSsa.Link)
    (blocks out : Slice ssa.SsaBlock) (current : U32)
    (target : ssa.lift.CallTarget) (args : Arguments) (inside : current.val < blocks.val.length)
    (run : ssa.lift.finish_tail_call blocks (some current) target args = ok (out, none)) :
    ∃ block, out.val[current.val]? = some block ∧
      CoreToFullSsa.term f base entry localEntry block.term link =
        CoreToFullSsa.term f base entry localEntry (tailTerm args target) link := by
  obtain ⟨updated, finished, shape⟩ := finish_tail_call_block blocks current target args inside
  rw [run] at finished
  have same : out = updated := by simpa using finished
  subst updated
  refine ⟨_, by rw [shape, List.getElem?_set_self inside], rfl⟩

theorem import_call_translation (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) (dst : ssa.ValId) (m n : U32) (args : Arguments)
    (emitted : ssa.SsaInstr)
    (run : ssa.lift.call_instr dst (.Import m n) args none = ok emitted) :
    CoreToFullSsa.instr f base entry emitted link =
      some (.control (.callImport m.val n.val (args.val.map (CoreToFullSsa.operand entry))
        (.keep (CoreToFullSsa.slot entry dst)))) := by
  have shape : emitted = .CallBif dst m n args none := by
    simpa only [ssa.lift.call_instr, Result.ok.injEq] using run.symm
  subst emitted
  rfl

theorem apply_call_translation (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) (dst m n : ssa.ValId) (args : Arguments)
    (emitted : ssa.SsaInstr)
    (run : ssa.lift.call_instr dst (.Apply m n) args none = ok emitted) :
    CoreToFullSsa.instr f base entry emitted link =
      some (.control (.callApply (CoreToFullSsa.operand entry m) (CoreToFullSsa.operand entry n)
        (args.val.map (CoreToFullSsa.operand entry)) (.keep (CoreToFullSsa.slot entry dst)))) := by
  have shape : emitted = .CallApply dst m n args none := by
    simpa only [ssa.lift.call_instr, Result.ok.injEq] using run.symm
  subst emitted
  rfl

theorem local_call_steps (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (sourcePc targetPc : Nat) (sources : List FullBeam.Src) (operands : List FullSsa.Operand)
    (values : List FullVal) (sourceMode targetMode : CallMode)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.callLocal sourcePc sources sourceMode))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.callDirect targetPc operands targetMode)))
    (beamRead : sources.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (ssaRead : operands.mapM (FullSsa.Operand.read target.frame.regs) = some values)
    (budget : source.process.reds = target.process.reds) :
    ∃ trace source' target',
      FullBeam.step runtime beam source = .next trace source' ∧
      FullSsa.step runtime ssap target = .next trace target' ∧
      source'.frame.point.pc = sourcePc ∧ target'.frame.point.pc = targetPc ∧
      (∀ i, source'.frame.regs i = values[i]? ∧ target'.frame.regs i = values[i]?) ∧
      source'.process.reds = target'.process.reds := by
  simp only [FullBeam.step, beamCode, FullBeam.exec, beamRead,
    FullSsa.step, ssaCode, FullSsa.exec, FullSsa.execTerm, ssaRead]
  unfold FullMachine.callLocal State.charge enterCall
  simp only [budget, TracedStep.prepend, List.append_nil]
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩

theorem import_call_steps (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (m n : Nat) (sources : List FullBeam.Src) (operands : List FullSsa.Operand)
    (values : List FullVal) (sourceMode targetMode : CallMode)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.callExt m n sources sourceMode))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.callImport m n operands targetMode)))
    (beamRead : sources.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (ssaRead : operands.mapM (FullSsa.Operand.read target.frame.regs) = some values) :
    FullBeam.step runtime beam source = callExt runtime beam.exports beam.funs source m n values sourceMode ∧
    FullSsa.step runtime ssap target = callExt runtime ssap.exports ssap.funs target m n values targetMode := by
  simp [FullBeam.step, FullBeam.exec, beamCode, beamRead,
    FullSsa.step, FullSsa.exec, FullSsa.execTerm, ssaCode, ssaRead]

/-- For an import resolved to an Erlang function, the two machines run
the same reductions charge and enter with the same ordered arguments.
The module-local entry addresses and saved return destinations may differ. -/
theorem import_function_steps (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (m n sourcePc targetPc : Nat) (sources : List FullBeam.Src) (operands : List FullSsa.Operand)
    (values : List FullVal) (sourceMode targetMode : CallMode)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.callExt m n sources sourceMode))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.callImport m n operands targetMode)))
    (beamRead : sources.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (ssaRead : operands.mapM (FullSsa.Operand.read target.frame.regs) = some values)
    (notApply : runtime.isApply m n values.length = false)
    (beamExport : beam.exports m n values.length = .function sourcePc)
    (ssaExport : ssap.exports m n values.length = .function targetPc)
    (budget : source.process.reds = target.process.reds) :
    ∃ trace source' target',
      FullBeam.step runtime beam source = .next trace source' ∧
      FullSsa.step runtime ssap target = .next trace target' ∧
      source'.frame.point = ⟨m, sourcePc⟩ ∧ target'.frame.point = ⟨m, targetPc⟩ ∧
      (∀ i, source'.frame.regs i = values[i]? ∧ target'.frame.regs i = values[i]?) ∧
      source'.process.reds = target'.process.reds := by
  obtain ⟨stepsSource, stepsTarget⟩ :=
    import_call_steps runtime beam ssap source target m n sources operands values
      sourceMode targetMode beamCode ssaCode beamRead ssaRead
  rw [stepsSource, stepsTarget]
  simp only [callExt, State.charge, budget, invokeExport_of_not_apply _ _ _ _ _ notApply,
    invokeResolved, beamExport, ssaExport,
    enterCall, TracedStep.prepend, List.append_nil]
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩

/-- The unresolved external fallback uses the reference machine's apply
operation. Its observable apply event follows the reductions charge. -/
theorem apply_step (runtime : Runtime World) (p : FullSsa.Program) (state : State World)
    (m n : Nat) (modOperand funOperand : FullSsa.Operand) (operands : List FullSsa.Operand)
    (values : List FullVal) (callMode : CallMode)
    (code : (p.blocks state.currentModule)[state.frame.point.pc]? =
      some (.control (.callApply modOperand funOperand operands callMode)))
    (modRead : modOperand.read state.frame.regs = some (.atom m))
    (funRead : funOperand.read state.frame.regs = some (.atom n))
    (argsRead : operands.mapM (FullSsa.Operand.read state.frame.regs) = some values) :
    FullSsa.step runtime p state =
      let (trace, charged) := state.charge runtime 1
      ((invokeExport runtime p.exports p.funs charged m n values callMode).prepend
        [.evApply m n values]).prepend trace := by
  simp [FullSsa.step, FullSsa.exec, FullSsa.execTerm, code, modRead, funRead, argsRead,
    FullMachine.apply]

end BeamcProofs.Opt.Extracted.LiftCalls
