/-
# The `test_heap` (16) site of the lift hop (batch 0, L1)

`lift_stack` lifts `test_heap Heap Live` to one `HeapCheck words` row (`testHeap_dispatch`), which
the linker lowers to the `gcSafepoint` primitive (`CoreToFullSsa.instr`). The source instruction is
`exec (gcSafepoint (heapNeed Heap))`. Both steps emit only a runtime event (`evGcSafepoint`, erased
by `eraseInternalEvents`), so the pair is the `LocalStepSite` constructor `heapSafepoint`, to the
next placement. No `F0Only` premise: the dispatch is read for this one opcode.
-/
import BeamcProofs.Sim.BeamToSsa.LiftF0Emit
import BeamcProofs.Sim.BeamToSsa.LiftFrameAdvance
import BeamcProofs.Top.LiftHopF0
import BeamcProofs.Top.LiftHopShared

namespace BeamcProofs.Top.LiftB0Heap

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Opt.Extracted

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- **A placed `test_heap`** is a local step (`heapSafepoint`): the lifter appended one
`HeapCheck` row, linked as `gcSafepoint`, and the placement moves to the next bytecode. -/
theorem testHeap_local_step {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {s t : State World} (site : LiftMixed.FramePlacement core s.frame t.frame)
    {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < BeamcCore.Opt.ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {stop : Usize} {need : Nat}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 16#u16)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec (.gcSafepoint need) [] [])))
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, LiftMixed.LocalStepSite runtime source program s t site width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rfl, words, emitRun⟩ := LiftLiteral.testHeap_dispatch bytecode opcode dispatch
  obtain ⟨afterEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  rw [site.active] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  obtain rfl := Option.some.inj (found.symm.trans site.prefixAt)
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [updated]
    simp [inside]
  have active : after.cur = some site.current := by rw [afterEq]; exact site.active
  have fetched := site.appended_fetch projected unique fits stopAt within dispatch nextAt appended rfl rfl
  obtain ⟨next, width, _⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have sourcePc : site.context.offsets[next.val]? = some s.advance.frame.point.pc := by
    rw [width]
    simpa [State.advance, State.atPc] using offset
  refine ⟨some 1, .heapSafepoint sourceAt fetched ⟨site.advance stopAt within dispatch width active nextAt
    sourcePc rfl (by simp [State.advance, State.atPc, appended]) ?_ ?_ ?_⟩⟩
  · rw [afterEq]
    exact ⟨site.registers.1, site.registers.2, site.registers.3, site.registers.4, site.registers.5,
      site.registers.6⟩
  · rw [afterEq]
    exact site.registerWidth
  · rw [afterEq]
    exact site.handlers

/-- **The `test_heap` site**: a placed `test_heap` whose source is the GC safepoint of its heap
need is a continuing site. -/
theorem testHeap_site {World : Type} {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {lifted : LiftSsaExt.Program}
    {s t : State World} (site : LiftMixed.FramePlacement core s.frame t.frame)
    {external : Exports} (projected : LiftSsaExt.program core external funIndex = some lifted)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < BeamcCore.Opt.ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {stop : Usize} {heap : beam.BeamArg} {live : U64} {w : Nat}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 16#u16)
    (_operands : ins.args.val = [heap, .Unsigned live]) (_need : Frontend.heapNeed heap = some w)
    (sourceAt : folded.fetch s.frame.point = some (.reference (.exec (.gcSafepoint w) [] [])))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨width, localStep⟩ := testHeap_local_step site projected unique fits bytecode opcode stopAt within
    sourceAt offset
  exact ⟨width, .placed site localStep⟩

end BeamcProofs.Top.LiftB0Heap
