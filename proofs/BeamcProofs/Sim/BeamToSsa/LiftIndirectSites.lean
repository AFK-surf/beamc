import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Sim.BeamToSsa.LiftRelocCallFrame

namespace BeamcProofs.Sim.BeamToSsa.LiftIndirectSites

open Aeneas.Std Result BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open LiftMixed LiftIndirect

variable {World : Type}

/-- The actual retained MAKE_FUN3 instruction produces a linked closure
with the captured environment read before writing either destination. -/
theorem linked_make_fun_write {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {external : Exports}
    {s t ready : State World} {site : FramePlacement core s.frame t.frame}
    {i sourceDst calleeBase calleePc : Nat} {setup : Trace} {dst : ssa.ValId} {callee : ssa.SsaFunction}
    {id : ssa.FuncId} {free : alloc.vec.Vec ssa.ValId} {signature : FunSignature}
    {args : List FullBeam.Src} {captures : List FullVal}
    (projected : LiftSsaExt.program (funIndex := none) core external = some program)
    (uniqueIds : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (instruction : site.original.instrs.val[site.prefixRow.instrs.val.length + i]? =
      some (.MakeFun dst id free))
    (linked : (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (callee, calleeBase))
    (funAt : (CoreToFullSsa.programLink (funIndex := none) core).funs callee.mod_atom.val id.val = some ⟨calleePc, signature⟩)
    (captureWidth : signature.captures = free.val.length)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec
      (.makeFun (.local callee.mod_atom.val id.val signature.arity)) args [sourceDst])))
    (prelude : LiftBranchTrace.Prefix runtime program t ready setup)
    (readyAt : ready.frame.point = { t.frame.point with pc := t.frame.point.pc + i })
    (readSource : args.mapM (FullBeam.Src.read s.frame.regs) = some captures)
    (readTarget : (free.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
      (FullSsa.Operand.read ready.frame.regs) = some captures) :
    let value := FullVal.fn (.local callee.mod_atom.val id.val signature.arity) captures
    let finish := (ready.advance.withRegs (ready.frame.regs.write
      (CoreToFullSsa.slot site.entry.params.val dst) value)).frame
    WriteSite runtime source program s t sourceDst value finish := by
  obtain ⟨actual, lowered, fetched⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee uniqueIds site.linked) fits instruction rfl
  rw [make_fun_instruction linked funAt captureWidth] at lowered
  obtain rfl := (Option.some.inj lowered).symm
  rw [← readyAt] at fetched
  exact ⟨_, setup, _, _, _, _, _, _, prelude, sourceAt, fetched, .inl (.reference ..),
    readSource, readTarget, .closure .., rfl⟩

/-- Invalid RAW_RAISE class is a normal X0 write. The target may retain a
protected exception edge, which is inactive on this path. -/
theorem raw_raise_write {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {slot : Nat} {operands : List FullSsa.Operand}
    {classValue reason stacktrace : FullVal} {actual : LiftSsaExt.Block}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .rawRaise [.reg 0, .reg 1, .reg 2] [0])))
    (targetAt : program.fetch t.frame.point = some actual)
    (shape : LiftSsaExt.PrimitiveBlock (.reference .rawRaise) operands [slot] none actual ∨
      ∃ edge, actual = .caughtPrimitive (.reference .rawRaise) operands [slot] edge)
    (readClass : s.frame.regs 0 = some classValue) (readReason : s.frame.regs 1 = some reason)
    (readTrace : s.frame.regs 2 = some stacktrace)
    (targetRead : operands.mapM (FullSsa.Operand.read t.frame.regs) = some [classValue, reason, stacktrace])
    (invalid : ∀ cls, classValue ≠ .atom (Beam.classAtom cls)) :
    WriteSite runtime source program s t 0 (.atom atomBadarg)
      (t.advance.withRegs (t.frame.regs.write slot (.atom atomBadarg))).frame :=
  ⟨_, [], slot, _, _, operands, _, actual, LiftBranchTrace.Prefix.refl .., sourceAt, targetAt,
    shape, by simp [FullBeam.Src.read, readClass, readReason, readTrace], targetRead, .badClass _ _ _ invalid, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftIndirectSites
