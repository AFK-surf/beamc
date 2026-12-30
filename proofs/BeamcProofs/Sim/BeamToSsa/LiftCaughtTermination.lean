import BeamcProofs.Sim.BeamToSsa.LiftSsaExtTerminal

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted

private def landingOp : HandlerKind → ssa.PrimOp
  | .tryHandler => .GetException
  | .catchHandler => .CatchValue

/-- The linker places the protected raise, the direct exception reader
and the reader's return at the real addresses of the same function. -/
theorem linked_caught_raise_return_rows {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction} {base : Nat}
    {source landing : ssa.SsaBlock} {row index : Nat} {edge : ssa.BlockId}
    (run : program (funIndex := none) core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (atSource : f.blocks.val[row]? = some source) (atLanding : f.blocks.val[edge.val]? = some landing)
    (kind : HandlerKind) (args writes results : alloc.vec.Vec ssa.ValId)
    (atRaise : source.instrs.val[index]? =
      some (.Prim (alloc.vec.Vec.new _) (.Raise 2#u64) args (some edge)))
    (empty : landing.params.val = [])
    (body : landing.instrs.val = [.Prim writes (landingOp kind) (alloc.vec.Vec.new _) none])
    (tail : landing.term = .Return results) :
    ∃ entry : ssa.SsaBlock, f.blocks.val.head? = some entry ∧
      let operand := CoreToFullSsa.operand entry.params.val
      let target := CoreToFullSsa.blockPc f base edge.val
      let p := Program.extended tables rows
      p.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + index⟩ =
        some (.caughtPrimitive (.raise .error) (args.val.map operand) [] ⟨target, kind⟩) ∧
      p.fetch ⟨f.mod_atom.val, target⟩ =
        some (.landing kind (writes.val.map (CoreToFullSsa.slot entry.params.val))) ∧
      p.fetch ⟨f.mod_atom.val, target + 1⟩ =
        some (.reference (.control (.retMany (results.val.map operand)))) := by
  obtain ⟨entry, _, head, _, _, sourceAt⟩ := linked_rows_at run member placed _ _ atSource
  obtain ⟨padEntry, padTail, padHead, translatedTail, tailAt, padAt⟩ :=
    linked_rows_at run member placed _ _ atLanding
  have same := Option.some.inj (head.symm.trans padHead)
  subst padEntry
  have handler : exceptionTarget f base edge =
      some ⟨CoreToFullSsa.blockPc f base edge.val, kind⟩ := by
    cases kind <;> simp [exceptionTarget, handlerAt, atLanding, body, afterReductionHeader, landingOp]
  obtain ⟨raised, loweredRaise, fetchRaise⟩ := sourceAt _ _ atRaise
  rw [Program.lowerInstr, raise_instruction atLanding empty handler] at loweredRaise
  obtain rfl := Option.some.inj loweredRaise
  have beginPad : landing.instrs.val[0]? =
      some (.Prim writes (landingOp kind) (alloc.vec.Vec.new _) none) := by simp [body]
  obtain ⟨reader, loweredReader, fetchReader⟩ := padAt _ _ beginPad
  have readerEq : reader = .landing kind (writes.val.map (CoreToFullSsa.slot entry.params.val)) := by
    cases kind <;> exact Program.lower_landing loweredReader
  subst reader
  rw [tail] at translatedTail
  have returnRow : termBlock f base entry.params.val (.Return results) (CoreToFullSsa.programLink (funIndex := none) core) =
      some (.reference (.control (.retMany (results.val.map (CoreToFullSsa.operand entry.params.val))))) := rfl
  rw [returnRow] at translatedTail
  obtain rfl := Option.some.inj translatedTail
  exact ⟨entry, head, fetchRaise, by simpa only [Nat.add_zero] using fetchReader,
    by simpa only [body, List.length_singleton] using tailAt⟩

/-- A direct catch or try landing consumes the pending exception. A return
after that landing marks the returned value exactly once. -/
theorem caught_primitive_landing_return {World : Type} (runtime : Runtime World)
    (p : Program) (s : State World) {op : Primitive} {args : List FullSsa.Operand}
    {values : List FullVal} {writes destinations : List Nat}
    {edge : ExceptionTarget} {exception : Exception} {process : Process World} {events : Trace}
    {regs : RegFile} {result : FullSsa.Operand} {value : FullVal}
    (origin : p.fetch s.frame.point = some (.caughtPrimitive op args writes edge))
    (read : args.mapM (FullSsa.Operand.read s.frame.regs) = some values)
    (raised : op.eval runtime s.currentModule s.process values = .failed exception process events)
    (landing : p.fetch ⟨s.currentModule, edge.pc⟩ = some (.landing edge.kind destinations))
    (bound : FullSsa.bindResults s.frame.regs destinations (landingValues runtime edge.kind exception) =
      some regs)
    (ret : p.fetch ⟨s.currentModule, edge.pc + 1⟩ = some (.reference (.control (.retMany [result]))))
    (readResult : result.read regs = some value) (top : s.stack = []) :
    TracedStep.run (step runtime p) 3 s =
      (events ++ [.evReturn value], some (.inl (.returned value))) := by
  let state := { s with process }
  let pending := { (state.atPc edge.pc) with
    frame := { (state.atPc edge.pc).frame with caught := some (edge.handler, exception) } }
  let resumed : State World :=
    { pending.advance with frame := { pending.advance.frame with regs, caught := none } }
  have delivered : step runtime p s = .next events pending := by
    simpa only [exceptionEdge, TracedStep.prepend, List.append_nil, state, pending] using
      caught_primitive_step runtime p s origin read raised
  have consumed : step runtime p pending = .next [] resumed :=
    landing_step runtime p pending landing rfl rfl bound
  have returned : step runtime p resumed = .done [.evReturn value] (.returned value) := by
    rw [step_of_fetch runtime p resumed ret]
    simp [exec, FullSsa.execTerm, Program.returnInput, returnValues, resumed, pending, state,
      State.advance, State.atPc, readResult, top]
  simp only [TracedStep.run, delivered, consumed, returned, List.nil_append]

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt
