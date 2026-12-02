import BeamcProofs.Frontend.DecodeToFullBeam
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.Extracted.LiftEmission

namespace BeamcProofs.Opt.Extracted.LiftBridge

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine

/-- Each currently assigned BEAM register reads the same value in the
FullSSA slot selected by its production CoreSSA binding. Unassigned
registers impose no obligation on the target register file. -/
def RegistersAgree (bindings : Slice (Option ssa.ValId)) (entry : List ssa.ValId)
    (beamRegs ssaRegs : RegFile) : Prop :=
  ∀ reg id, bindings.val[reg]? = some (some id) →
    beamRegs reg = ssaRegs (CoreToFullSsa.slot entry id)

theorem lower_move_x (ctx : Frontend.Context) (pc : Nat) (ins : beamc_core.beam.BeamInstr)
    (src dst : U32) (op : ins.opcode.val = 64) (args : ins.args.val = [.XReg src, .XReg dst])
    (srcBound : src.val < 1024) (dstBound : dst.val < 1024) :
    Frontend.lowerInstruction ctx pc ins =
      some [.exec .move [.reg src.val] [dst.val]] := by
  rw [Frontend.lower_move ctx pc ins _ _ op args]
  simp [Frontend.Context.src, Frontend.source, Frontend.register, srcBound, dstBound]

theorem lower_jump (ctx : Frontend.Context) (pc : Nat) (ins : beamc_core.beam.BeamInstr)
    (target : beamc_core.beam.BeamArg) (dest : Nat) (op : ins.opcode.val = 61)
    (args : ins.args.val = [target]) (resolved : ctx.jumpTarget target = some dest) :
    Frontend.lowerInstruction ctx pc ins = some [.jump dest] := by
  simp only [Frontend.lowerInstruction, op, args]
  change ((do return .jump (← ctx.jumpTarget target)) :
    Option FullBeam.Instr).map (fun i => [i]) = _
  rw [resolved]
  rfl

theorem lower_return (ctx : Frontend.Context) (pc : Nat) (ins : beamc_core.beam.BeamInstr)
    (op : ins.opcode.val = 19) (args : ins.args.val = []) :
    Frontend.lowerInstruction ctx pc ins = some [.ret (.reg 0)] := by
  simp only [Frontend.lowerInstruction, op, args]
  rfl

/-- Register moves advance the source with no observable event. At the
target they are accounted for by the updated production bindings. -/
theorem move_step (runtime : Runtime World) (p : FullBeam.Program) (s : State World)
    (src dst : Nat) (value : FullVal)
    (code : (p.code s.currentModule)[s.frame.point.pc]? =
      some (.exec .move [.reg src] [dst]))
    (read : s.frame.regs src = some value) :
    FullBeam.step runtime p s = .next [] (s.advance.withRegs (s.frame.regs.write dst value)) := by
  simp [FullBeam.step, code, FullBeam.exec, FullBeam.Src.read, read, Prim.eval, RegFile.writeMany]
  rfl

theorem move_bindings {bindings updated : Slice (Option ssa.ValId)}
    {entry : List ssa.ValId} {beamRegs ssaRegs : RegFile}
    {src dst : Nat} {id : ssa.ValId} {value : FullVal}
    (related : RegistersAgree bindings entry beamRegs ssaRegs)
    (bound : dst < bindings.val.length) (readId : bindings.val[src]? = some (some id))
    (valueAt : beamRegs src = some value) (binding : updated.val = bindings.val.set dst (some id)) :
    RegistersAgree updated entry (beamRegs.write dst value) ssaRegs := by
  intro reg found lookup
  by_cases same : dst = reg
  · subst reg
    rw [binding, List.getElem?_set_self bound] at lookup
    have eq := Option.some.inj (Option.some.inj lookup)
    subst found
    simpa [RegFile.write, valueAt] using related src id readId
  · rw [binding, List.getElem?_set_ne same] at lookup
    simpa [RegFile.write, same] using related reg found lookup

/-- The one-value return of a top-level frame has the same observable event
on both machines once the actual CoreSSA operand is read. -/
theorem return_steps (runtime : Runtime World) (beam : FullBeam.Program) (ssap : FullSsa.Program)
    (source target : State World) (entry : List ssa.ValId) (id : ssa.ValId) (value : FullVal)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? = some (.ret (.reg 0)))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.retMany [CoreToFullSsa.operand entry id])))
    (beamRead : source.frame.regs 0 = some value)
    (ssaRead : target.frame.regs (CoreToFullSsa.slot entry id) = some value)
    (beamTop : source.stack = []) (ssaTop : target.stack = []) :
    FullBeam.step runtime beam source = .done [.evReturn value] (.returned value) ∧
    FullSsa.step runtime ssap target = .done [.evReturn value] (.returned value) := by
  constructor
  · simp [FullBeam.step, beamCode, FullBeam.exec, FullBeam.Src.read, beamRead,
      returnValue, returnValues, beamTop]
  · simp [FullSsa.step, ssaCode, FullSsa.exec, FullSsa.execTerm,
      CoreToFullSsa.operand, FullSsa.Operand.read, ssaRead, returnValues, ssaTop]

/-- For a forward jump the machine changes only the instruction point. A
matching forward FullSSA edge may also install its block parameters. Back
edges require accounting for the reductions budget separately. -/
theorem forward_jump_steps (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (pc : Nat) (edge : FullSsa.Edge) (args : List (Nat × FullVal))
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? = some (.jump pc))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.control (.condBr (.constant (.bool true)) edge edge)))
    (read : edge.arguments.mapM (fun (dst, operand) =>
      (operand.read target.frame.regs).map (dst, ·)) = some args)
    (beamForward : source.frame.point.pc < pc)
    (ssaForward : target.frame.point.pc < edge.target) :
    FullBeam.step runtime beam source = .next [] (source.atPc pc) ∧
    FullSsa.step runtime ssap target = .next []
      ((target.withRegs (args.foldl (fun regs (dst, value) => regs.write dst value)
        target.frame.regs)).atPc edge.target) := by
  constructor
  · simp [FullBeam.step, beamCode, FullBeam.exec, jump, Nat.not_le.mpr beamForward]
  · simp [FullSsa.step, ssaCode, FullSsa.exec, FullSsa.execTerm]
    change FullSsa.execEdge runtime target edge = _
    unfold FullSsa.execEdge
    rw [read]
    simp [jump, State.withRegs, Nat.not_le.mpr ssaForward]

/-- A successful decoder projection stores the flattened instruction
pieces at the module's real code points. -/
theorem decoded_program_fetch {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context} {p : FullBeam.Program}
    {pieces : List (List FullBeam.Instr)} {pc : Nat} {ins : FullBeam.Instr}
    (projected : Frontend.projectModule link m literals = some p)
    (context : Frontend.moduleContext link m literals = some ctx)
    (lowered : Frontend.instructionPieces ctx = some pieces)
    (lookup : pieces.flatten[pc]? = some ins) :
    (p.code ctx.modAtom)[pc]? = some ins := by
  unfold Frontend.projectModule at projected
  split at projected
  · contradiction
  · obtain ⟨decodedContext, actualContext, projected⟩ := Option.bind_eq_some_iff.mp projected
    rw [context] at actualContext
    have sameContext := Option.some.inj actualContext
    subst decodedContext
    obtain ⟨decodedPieces, actualPieces, projected⟩ := Option.bind_eq_some_iff.mp projected
    rw [lowered] at actualPieces
    have samePieces := Option.some.inj actualPieces
    subst decodedPieces
    obtain ⟨entries, _, projected⟩ := Option.bind_eq_some_iff.mp projected
    obtain ⟨funs, _, projected⟩ := Option.bind_eq_some_iff.mp projected
    split at projected
    · contradiction
    · cases Option.some.inj projected
      simpa using lookup

/-- A decoded X-register move is a silent BEAM step. The very helpers used
by the Rust lifter leave the target register file available unchanged and
transfer the source SSA name to the destination register. -/
theorem lift_move_x (runtime : Runtime World) (p : FullBeam.Program) (source : State World)
    (ctx : Frontend.Context) (ins : beamc_core.beam.BeamInstr) (src dst : U32)
    (op : ins.opcode.val = 64) (args : ins.args.val = [.XReg src, .XReg dst])
    (srcBound : src.val < 1024) (dstBound : dst.val < 1024)
    (projected : ∀ i, Frontend.lowerInstruction ctx source.frame.point.pc ins = some [i] →
      (p.code source.currentModule)[source.frame.point.pc]? = some i)
    (bindings : Slice (Option ssa.ValId)) (entry : List ssa.ValId) (ssaRegs : RegFile)
    (related : RegistersAgree bindings entry source.frame.regs ssaRegs)
    (id : ssa.ValId) (value : FullVal)
    (readId : bindings.val[src.val]? = some (some id))
    (readValue : source.frame.regs src.val = some value) (bound : dst.val < bindings.val.length) :
    ssa.lift.read_register bindings src = Result.ok (.Ok id) ∧
    ∃ updated, ssa.lift.write_register bindings dst id = Result.ok updated ∧
      FullBeam.step runtime p source =
        .next [] (source.advance.withRegs (source.frame.regs.write dst.val value)) ∧
      RegistersAgree updated entry (source.frame.regs.write dst.val value) ssaRegs := by
  have code := projected _ (lower_move_x ctx _ ins src dst op args srcBound dstBound)
  obtain ⟨updated, write, shape⟩ := LiftEmission.write_register_binding bindings dst id bound
  exact ⟨LiftEmission.read_register_value readId, updated, write,
    move_step runtime p source src.val dst.val value code readValue,
    move_bindings related bound readId readValue shape⟩

/-- When both program layouts expose the return point and the frames are
top-level, the value read through the extracted Rust x0 binding is the value
returned by both machines. -/
theorem lift_return_top (runtime : Runtime World) (beam : FullBeam.Program) (ssap : FullSsa.Program)
    (source target : State World) (ctx : Frontend.Context) (ins : beamc_core.beam.BeamInstr)
    (op : ins.opcode.val = 19) (args : ins.args.val = [])
    (projected : ∀ i, Frontend.lowerInstruction ctx source.frame.point.pc ins = some [i] →
      (beam.code source.currentModule)[source.frame.point.pc]? = some i)
    (blocks : Slice ssa.SsaBlock) (current : U32) (inside : current.val < blocks.val.length)
    (bindings : Slice (Option ssa.ValId)) (entry : List ssa.ValId) (id : ssa.ValId)
    (f : ssa.SsaFunction) (base : Nat) (localEntry : ssa.FuncId → Option Nat)
    (link : CoreToFullSsa.Link) (value : FullVal)
    (related : RegistersAgree bindings entry source.frame.regs target.frame.regs)
    (readId : bindings.val[0]? = some (some id)) (beamRead : source.frame.regs 0 = some value)
    (layout : ∀ (updated : Slice ssa.SsaBlock) (b : ssa.SsaBlock) term,
      ssa.lift.finish_return blocks (some current) id = Result.ok (updated, none) →
      updated.val[current.val]? = some b →
      CoreToFullSsa.term f base entry localEntry b.term link = some term →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some (.control term))
    (beamTop : source.stack = []) (ssaTop : target.stack = []) :
    ssa.lift.read_register bindings 0#u32 = Result.ok (.Ok id) ∧
    ∃ updated, ssa.lift.finish_return blocks (some current) id = Result.ok (updated, none) ∧
      FullBeam.step runtime beam source = .done [.evReturn value] (.returned value) ∧
      FullSsa.step runtime ssap target = .done [.evReturn value] (.returned value) := by
  have code := projected _ (lower_return ctx _ ins op args)
  obtain ⟨updated, values, emitted, valShape, shape⟩ :=
    LiftEmission.finish_return_block blocks current id inside
  have ssaCode := layout updated { blocks.val[current.val] with term := .Return values }
    (.retMany [CoreToFullSsa.operand entry id]) emitted (by rw [shape, List.getElem?_set_self inside])
    (by simp [CoreToFullSsa.term, valShape])
  have ssaRead := (related 0 id readId).symm.trans beamRead
  exact ⟨LiftEmission.read_register_value (by simpa using readId), updated, emitted,
    return_steps runtime beam ssap source target entry id value code ssaCode
      beamRead ssaRead beamTop ssaTop⟩

/-- A decoded forward jump and its lifted edge both take a silent step.
The edge operands come from the same ordered register bindings that the
production lifter supplies to the target block. -/
theorem lift_forward_jump (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (ctx : Frontend.Context) (ins : beamc_core.beam.BeamInstr) (label : beamc_core.beam.BeamArg)
    (pc : Nat) (op : ins.opcode.val = 61) (args : ins.args.val = [label])
    (resolved : ctx.jumpTarget label = some pc)
    (projected : ∀ i, Frontend.lowerInstruction ctx source.frame.point.pc ins = some [i] →
      (beam.code source.currentModule)[source.frame.point.pc]? = some i)
    (blocks : Slice ssa.SsaBlock) (current : U32) (inside : current.val < blocks.val.length)
    (bindings : Slice (Option ssa.ValId)) (paramRegs : Slice U32)
    (ids : List ssa.ValId) (emittedArgs : alloc.vec.Vec ssa.ValId) (dest : ssa.BlockId)
    (collected : ssa.lift.collect_edge_args bindings paramRegs none = Result.ok (some emittedArgs))
    (sameLength : ids.length = paramRegs.val.length)
    (assigned : ∀ (i : Nat) (reg : U32) (id : ssa.ValId),
      paramRegs.val[i]? = some reg → ids[i]? = some id → bindings.val[reg.val]? = some (some id))
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (link : CoreToFullSsa.Link)
    (edge : FullSsa.Edge) (mapped : CoreToFullSsa.edge f base entry dest ids = some edge)
    (layout : ∀ (updated : Slice ssa.SsaBlock) (b : ssa.SsaBlock) term,
      ssa.lift.finish_jump blocks (some current) dest emittedArgs = Result.ok (updated, none) →
      updated.val[current.val]? = some b →
      CoreToFullSsa.term f base entry localEntry b.term link = some term →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some (.control term))
    (values : List (Nat × FullVal))
    (read : edge.arguments.mapM (fun (slot, operand) =>
      (operand.read target.frame.regs).map (slot, ·)) = some values)
    (beamForward : source.frame.point.pc < pc)
    (ssaForward : target.frame.point.pc < edge.target) :
    ∃ updated, ssa.lift.finish_jump blocks (some current) dest emittedArgs =
        Result.ok (updated, none) ∧ emittedArgs.val = ids ∧
      FullBeam.step runtime beam source = .next [] (source.atPc pc) ∧
      FullSsa.step runtime ssap target = .next []
        ((target.withRegs (values.foldl (fun regs (slot, value) => regs.write slot value)
          target.frame.regs)).atPc edge.target) := by
  have code := projected _ (lower_jump ctx _ ins label pc op args resolved)
  have arguments := LiftEmission.collect_jump_arguments ids sameLength assigned collected
  obtain ⟨updated, emitted, shape⟩ := LiftEmission.finish_jump_block blocks current dest emittedArgs inside
  have ssaCode := layout updated { blocks.val[current.val] with term := .Jump dest emittedArgs }
    (.condBr (.constant (.bool true)) edge edge) emitted (by rw [shape, List.getElem?_set_self inside])
    (by simp [CoreToFullSsa.term, arguments, mapped])
  exact ⟨updated, emitted, arguments,
    forward_jump_steps runtime beam ssap source target pc edge values code ssaCode
      read beamForward ssaForward⟩

/-- Projection of the check appended by the extracted entry helper charges
one reduction. The emitted block prefix is kept with the new check at its end. -/
theorem lift_entry_check_projection
    {blocks : Slice ssa.SsaBlock} {regs outRegs : Slice (Option ssa.ValId)}
    {current outCurrent : Option U32} {entry : U32} {params : Slice ssa.ValId}
    {out : Slice ssa.SsaBlock} (inside : entry.val < blocks.val.length)
    (run : ssa.lift.start_entry blocks regs current entry params = Result.ok (out, outRegs, outCurrent))
    (f : ssa.SsaFunction) (base : Nat) (entryIds : List ssa.ValId) (link : CoreToFullSsa.Link) :
    outCurrent = some entry ∧
      ∃ check : ssa.SsaInstr, out.val[entry.val]?.bind (fun b => b.instrs.val.getLast?) = some check ∧
        CoreToFullSsa.instr f base entryIds check link = some (.control (.checkReductions 1)) := by
  obtain ⟨cursor, instrs, instrShape, shape⟩ := LiftEmission.start_entry_check inside run
  refine ⟨cursor, .RedsCheck 1#u32, ?_, rfl⟩
  rw [shape, List.getElem?_set_self inside]
  simp [instrShape]

/-- The decoded BEAM entry starts at its first instruction. Its synthetic
CoreSSA check therefore takes a target-only step when the budget covers one
reduction. A check that yields is outside this silent step. -/
theorem lift_entry_silent_step (runtime : Runtime World) (ssap : FullSsa.Program)
    (target : State World)
    {blocks : Slice ssa.SsaBlock} {regs outRegs : Slice (Option ssa.ValId)}
    {current outCurrent : Option U32} {entry : U32} {params : Slice ssa.ValId}
    {out : Slice ssa.SsaBlock} (inside : entry.val < blocks.val.length)
    (run : ssa.lift.start_entry blocks regs current entry params = Result.ok (out, outRegs, outCurrent))
    (f : ssa.SsaFunction) (base : Nat) (entryIds : List ssa.ValId) (link : CoreToFullSsa.Link)
    (layout : ∀ (check : ssa.SsaInstr) (block : FullSsa.Block),
      out.val[entry.val]?.bind (fun b => b.instrs.val.getLast?) = some check →
      CoreToFullSsa.instr f base entryIds check link = some block →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some block)
    (budget : 1 ≤ target.process.reds) :
    ∃ next, FullSsa.step runtime ssap target = .next [] next ∧
      next.process.reds = target.process.reds - 1 ∧ next.frame.regs = target.frame.regs := by
  obtain ⟨_, check, last, translated⟩ :=
    lift_entry_check_projection inside run f base entryIds link
  have atCheck := layout check _ last translated
  refine ⟨{ target.advance with process := { target.process with reds := target.process.reds - 1 } },
    ?_, rfl, rfl⟩
  simp [FullSsa.step, atCheck, FullSsa.exec, FullSsa.execTerm, State.charge, Spec.charge,
    Nat.not_lt.mpr budget, State.advance, State.atPc]

end BeamcProofs.Opt.Extracted.LiftBridge
