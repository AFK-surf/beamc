import BeamcProofs.Opt.Extracted.LiftBridge

namespace BeamcProofs.Opt.Extracted.LiftPure

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open Result

/-- A primitive with one result can write different slots on the two
machines. Its operand values, return value and observable trace agree. -/
theorem pure_steps (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program)
    (source target : State World) (op : Prim)
    (sources : List FullBeam.Src) (operands : List FullSsa.Operand)
    (beamDst ssaDst : Nat) (values : List FullVal) (value : FullVal)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec op sources [beamDst]))
    (ssaCode : (ssap.blocks target.currentModule)[target.frame.point.pc]? =
      some (.prim ⟨op, operands, [ssaDst], none⟩))
    (beamRead : sources.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (ssaRead : operands.mapM (FullSsa.Operand.read target.frame.regs) = some values)
    (beamEval : op.eval runtime source.currentModule source.process values =
      .values [value] source.process [])
    (ssaEval : op.eval runtime target.currentModule target.process values =
      .values [value] target.process []) :
    FullBeam.step runtime beam source =
        .next [] (source.advance.withRegs (source.frame.regs.write beamDst value)) ∧
    FullSsa.step runtime ssap target =
        .next [] (target.advance.withRegs (target.frame.regs.write ssaDst value)) := by
  constructor
  · simp [FullBeam.step, beamCode, FullBeam.exec, beamRead, beamEval, RegFile.writeMany]
    rfl
  · simp [FullSsa.step, ssaCode, FullSsa.exec, FullSsa.execPrim,
      ssaRead, ssaEval, FullSsa.bindResults]

def constantValue (link : CoreToFullSsa.Link) : ssa.lift.TermConstant → Option FullVal
  | .Small value => some (.int value.val)
  | .Atom atom => some (.atom atom.val)
  | .Nil => some .nil
  | .Literal literal => link.literal literal.val

theorem lower_constant_move (ctx : Frontend.Context) (pc : Nat)
    (ins : beamc_core.beam.BeamInstr) (src dst : beamc_core.beam.BeamArg)
    (value : FullVal) (slot : Nat) (op : ins.opcode.val = 64)
    (shape : ins.args.val = [src, dst]) (read : ctx.src src = some (.lit value))
    (write : Frontend.register dst = some slot) :
    Frontend.lowerInstruction ctx pc ins = some [.exec .move [.lit value] [slot]] := by
  rw [Frontend.lower_move ctx pc ins src dst op shape]
  simp [read, write]

theorem constant_translation (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) (dst : ssa.ValId) (constant : ssa.lift.TermConstant)
    (emitted : ssa.SsaInstr) (value : FullVal)
    (emission : ssa.lift.constant_instr dst constant = ok emitted)
    (typed : f.val_types.val[dst.val]? = some .Term)
    (read : constantValue link constant = some value) :
    CoreToFullSsa.instr f base entry emitted link =
      some (.prim ⟨.move, [.constant value], [CoreToFullSsa.slot entry dst], none⟩) := by
  cases constant
  case Small integer =>
    have shape : emitted = .ConstSmall dst integer := by
      simpa [ssa.lift.constant_instr] using emission.symm
    subst emitted
    have valueEq : FullVal.int integer.val = value := Option.some.inj read
    subst value
    exact CoreToFullSsa.instr_term_small typed
  case Atom atom =>
    have shape : emitted = .ConstAtom dst atom := by
      simpa [ssa.lift.constant_instr] using emission.symm
    subst emitted
    have valueEq : FullVal.atom atom.val = value := Option.some.inj read
    subst value
    rfl
  case Nil =>
    have shape : emitted = .ConstNil dst := by
      simpa [ssa.lift.constant_instr] using emission.symm
    subst emitted
    have valueEq : FullVal.nil = value := Option.some.inj read
    subst value
    rfl
  case Literal literal =>
    have shape : emitted = .ConstLiteral dst literal := by
      simpa [ssa.lift.constant_instr] using emission.symm
    subst emitted
    change ((do
      let .Term ← f.val_types.val[dst.val]? | none
      let value ← link.literal literal.val
      return .prim ⟨.move, [.constant value], [CoreToFullSsa.slot entry dst], none⟩) :
      Option FullSsa.Block) = _
    simp [typed, show link.literal literal.val = some value from read]

theorem lift_constant (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (dst : ssa.ValId) (constant : ssa.lift.TermConstant) (emitted : ssa.SsaInstr)
    (beamDst : Nat) (value : FullVal)
    (emission : ssa.lift.constant_instr dst constant = ok emitted)
    (typed : f.val_types.val[dst.val]? = some .Term)
    (resolved : constantValue link constant = some value)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec .move [.lit value] [beamDst]))
    (layout : ∀ code, CoreToFullSsa.instr f base entry emitted link = some code →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some code) :
    FullBeam.step runtime beam source =
      .next [] (source.advance.withRegs (source.frame.regs.write beamDst value)) ∧
    FullSsa.step runtime ssap target = .next []
      (target.advance.withRegs (target.frame.regs.write (CoreToFullSsa.slot entry dst) value)) := by
  exact pure_steps runtime beam ssap source target .move _ _ _ _ [value] value beamCode
    (layout _ (constant_translation f base entry link dst constant emitted value
      emission typed resolved)) rfl rfl rfl rfl

theorem lower_make_tuple (ctx : Frontend.Context) (pc : Nat)
    (ins : beamc_core.beam.BeamInstr) (dst : beamc_core.beam.BeamArg)
    (args : alloc.vec.Vec beamc_core.beam.BeamArg) (sources : List FullBeam.Src) (slot : Nat)
    (op : ins.opcode.val = 164) (shape : ins.args.val = [dst, .List args])
    (read : args.val.mapM ctx.src = some sources) (write : Frontend.register dst = some slot) :
    Frontend.lowerInstruction ctx pc ins = some [.exec .makeTuple sources [slot]] := by
  simp only [Frontend.lowerInstruction, op, shape]
  change ((do
    let sources ← args.val.mapM ctx.src
    let slot ← Frontend.register dst
    return .exec .makeTuple sources [slot]) : Option FullBeam.Instr).map (· :: []) = _
  rw [read]
  simp [write]

theorem lower_tuple_element (ctx : Frontend.Context) (pc : Nat)
    (ins : beamc_core.beam.BeamInstr) (src dst : beamc_core.beam.BeamArg)
    (index : U64) (source : FullBeam.Src) (slot : Nat)
    (op : ins.opcode.val = 66) (shape : ins.args.val = [src, .Unsigned index, dst])
    (read : ctx.src src = some source) (write : Frontend.register dst = some slot) :
    Frontend.lowerInstruction ctx pc ins = some [.exec (.tupleGet index.val) [source] [slot]] := by
  simp only [Frontend.lowerInstruction, op, shape]
  change ((do
    let source ← ctx.src src
    let slot ← Frontend.register dst
    return .exec (.tupleGet index.val) [source] [slot]) : Option FullBeam.Instr).map (· :: []) = _
  rw [read]
  simp [write]

theorem lower_cons_element (ctx : Frontend.Context) (pc : Nat)
    (ins : beamc_core.beam.BeamInstr) (src dst : beamc_core.beam.BeamArg)
    (head : Bool) (source : FullBeam.Src) (slot : Nat)
    (op : ins.opcode.val = if head then 162 else 163) (shape : ins.args.val = [src, dst])
    (read : ctx.src src = some source) (write : Frontend.register dst = some slot) :
    Frontend.lowerInstruction ctx pc ins =
      some [.exec (if head then .consHead else .consTail) [source] [slot]] := by
  cases head <;> simp only [Bool.false_eq_true, ite_false, ite_true] at op ⊢
  all_goals
    simp only [Frontend.lowerInstruction, op, shape]
    change ((do
      let source ← ctx.src src
      let slot ← Frontend.register dst
      return .exec _ [source] [slot]) : Option FullBeam.Instr).map (· :: []) = _
    rw [read]
    simp [write]

theorem lift_make_tuple (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (dst : ssa.ValId) (elems : alloc.vec.Vec ssa.ValId) (emitted : ssa.SsaInstr)
    (sources : List FullBeam.Src) (beamDst : Nat) (values : List FullVal)
    (emission : ssa.lift.make_tuple_instr dst elems = ok emitted)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec .makeTuple sources [beamDst]))
    (layout : ∀ code, CoreToFullSsa.instr f base entry emitted link = some code →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some code)
    (beamRead : sources.mapM (FullBeam.Src.read source.frame.regs) = some values)
    (ssaRead : (elems.val.map (CoreToFullSsa.operand entry)).mapM
      (FullSsa.Operand.read target.frame.regs) = some values) :
    FullBeam.step runtime beam source =
      .next [] (source.advance.withRegs (source.frame.regs.write beamDst (.tuple values))) ∧
    FullSsa.step runtime ssap target = .next []
      (target.advance.withRegs (target.frame.regs.write (CoreToFullSsa.slot entry dst) (.tuple values))) := by
  have shape : emitted = .MakeTuple dst elems false := by
    simpa [ssa.lift.make_tuple_instr] using emission.symm
  subst emitted
  exact pure_steps runtime beam ssap source target .makeTuple _ _ _ _ _ _ beamCode
    (layout _ rfl) beamRead ssaRead rfl rfl

theorem lift_tuple_element (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (dst tuple : ssa.ValId) (index : U32) (emitted : ssa.SsaInstr)
    (src : FullBeam.Src) (beamDst : Nat) (values : List FullVal) (value : FullVal)
    (emission : ssa.lift.tuple_element_instr dst tuple index = ok emitted)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec (.tupleGet index.val) [src] [beamDst]))
    (layout : ∀ code, CoreToFullSsa.instr f base entry emitted link = some code →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some code)
    (beamRead : src.read source.frame.regs = some (.tuple values))
    (ssaRead : (CoreToFullSsa.operand entry tuple).read target.frame.regs = some (.tuple values))
    (selected : values[index.val]? = some value) :
    FullBeam.step runtime beam source =
      .next [] (source.advance.withRegs (source.frame.regs.write beamDst value)) ∧
    FullSsa.step runtime ssap target = .next []
      (target.advance.withRegs (target.frame.regs.write (CoreToFullSsa.slot entry dst) value)) := by
  have shape : emitted = .TupleGet dst tuple index := by
    simpa [ssa.lift.tuple_element_instr] using emission.symm
  subst emitted
  exact pure_steps runtime beam ssap source target (.tupleGet index.val) _ _ _ _ [.tuple values] _
    beamCode (layout _ rfl) (by simp [beamRead]) (by simp [ssaRead])
    (by simp [Prim.eval, selected]) (by simp [Prim.eval, selected])

theorem lift_cons_element (runtime : Runtime World)
    (beam : FullBeam.Program) (ssap : FullSsa.Program) (source target : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (dst list : ssa.ValId) (head : Bool) (emitted : ssa.SsaInstr)
    (src : FullBeam.Src) (beamDst : Nat) (first rest : FullVal)
    (emission : ssa.lift.cons_element_instr dst list head = ok emitted)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec (if head then .consHead else .consTail) [src] [beamDst]))
    (layout : ∀ code, CoreToFullSsa.instr f base entry emitted link = some code →
      (ssap.blocks target.currentModule)[target.frame.point.pc]? = some code)
    (beamRead : src.read source.frame.regs = some (.cons first rest))
    (ssaRead : (CoreToFullSsa.operand entry list).read target.frame.regs = some (.cons first rest)) :
    FullBeam.step runtime beam source = .next []
      (source.advance.withRegs (source.frame.regs.write beamDst (if head then first else rest))) ∧
    FullSsa.step runtime ssap target = .next []
      (target.advance.withRegs (target.frame.regs.write (CoreToFullSsa.slot entry dst)
        (if head then first else rest))) := by
  cases head
  · have shape : emitted = .ConsTail dst list := by
      simpa [ssa.lift.cons_element_instr] using emission.symm
    subst emitted
    exact pure_steps runtime beam ssap source target .consTail _ _ _ _ [.cons first rest] _
      beamCode (layout _ rfl) (by simp [beamRead]) (by simp [ssaRead]) rfl rfl
  · have shape : emitted = .ConsHead dst list := by
      simpa [ssa.lift.cons_element_instr] using emission.symm
    subst emitted
    exact pure_steps runtime beam ssap source target .consHead _ _ _ _ [.cons first rest] _
      beamCode (layout _ rfl) (by simp [beamRead]) (by simp [ssaRead]) rfl rfl

end BeamcProofs.Opt.Extracted.LiftPure
