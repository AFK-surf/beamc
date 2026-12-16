import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0Heap
import BeamcProofs.Sim.BeamToSsa.LiftRelocCallFrame

/-!
# The `allocate_heap` (13) site of the lift hop (frames U1, E1)

`lift_stack` lifts `allocate_heap StackNeed HeapNeed Live` to `kill_y` (every y binding dropped)
followed by one `HeapCheck words` row (`allocateHeap_dispatch`), which the linker lowers to the
`gcSafepoint` primitive, as for `test_heap` (`LiftB0Heap`). The source instruction is
`exec (gcSafepoint need)` (`Frontend` lowers `allocate_heap` to the heap test; the y slots are kept
implicitly). The pair is the `heapSafepoint` local step to the next placement, with the register
agreement weakened by the reset (`LiftFrame.registers_agree_after_reset`).
-/

namespace BeamcProofs.Top.LiftB0Heap

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Opt.Extracted

open private frame_dispatch_parts frameBody allocateFrame heapCheck from
  BeamcProofs.Sim.BeamToSsa.LiftRelocCallFrame

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- **The `allocate_heap` (13) dispatch**: `kill_y`, then one `HeapCheck` row. -/
theorem allocateHeap_dispatch {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 13#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ ready words, FnLift.kill_y state = ok ready ∧
      FnLift.emit ready (.HeapCheck words) = ok after := by
  obtain ⟨body, rfl⟩ := frame_dispatch_parts (kind := .allocateHeap false) found (by rw [opcode]; rfl) run
  simp only [frameBody, allocateFrame, ite_true, Bool.false_eq_true, ite_false] at body
  obtain ⟨ready, killed, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨checked, check, body⟩ := (bind_eq_ok _ _ _).mp body
  rw [bind_ok] at body
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective body)
  unfold heapCheck at check
  obtain ⟨_, _, check⟩ := (bind_eq_ok _ _ _).mp check
  obtain ⟨words, _, check⟩ := (bind_eq_ok _ _ _).mp check
  exact ⟨rfl, ready, words, killed, check⟩

/-- **A placed `allocate_heap`** is a local step (`heapSafepoint`): after the reset the lifter
appended one `HeapCheck` row, linked as `gcSafepoint`, and the placement moves to the next
bytecode with every y binding dropped. -/
theorem allocateHeap_local_step {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {s t : State World} (site : LiftMixed.FramePlacement core s.frame t.frame)
    {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < BeamcCore.Opt.ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {stop : Usize} {need : Nat}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 13#u16)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec (.gcSafepoint need) [] [])))
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, LiftMixed.LocalStepSite runtime source program s t site width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rfl, ready, words, reset, emitRun⟩ := allocateHeap_dispatch bytecode opcode dispatch
  obtain ⟨sameReady, lenEq, -, -⟩ := LiftFrame.kill_y_fields reset
  obtain ⟨afterEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  have readyCur : ready.cur = site.state.cur := by rw [sameReady]
  have readyBlocks : ready.blocks = site.state.blocks := by rw [sameReady]
  rw [readyCur, site.active] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  rw [readyBlocks] at found updated
  obtain rfl := Option.some.inj (found.symm.trans site.prefixAt)
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [updated]
    simp [inside]
  have active : after.cur = some site.current := by rw [afterEq, readyCur]; exact site.active
  have fetched := site.appended_fetch projected unique fits stopAt within dispatch nextAt appended rfl rfl
  obtain ⟨next, width, _⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have sourcePc : site.context.offsets[next.val]? = some s.advance.frame.point.pc := by
    rw [width]
    simpa [State.advance, State.atPc] using offset
  have registers := LiftFrame.registers_agree_after_reset reset site.registers
  refine ⟨some 1, .heapSafepoint sourceAt fetched ⟨site.advance stopAt within dispatch width active nextAt
    sourcePc rfl (by simp [State.advance, State.atPc, appended]) ?_ ?_ ?_⟩⟩
  · rw [afterEq]
    exact ⟨registers.1, registers.2, registers.3, registers.4, registers.5, registers.6⟩
  · rw [afterEq]
    have sized := site.registerWidth
    have layEq : ready.lay = site.state.lay := by rw [sameReady]
    refine ⟨?_, ?_⟩
    · show ready.regs.val.length = ready.lay.nx.val + ready.lay.ny.val + ready.lay.nf.val
      rw [lenEq, layEq]; exact sized.1
    · show ready.regs.val.length ≤ U32.max
      rw [lenEq]; exact sized.2
  · rw [afterEq, sameReady]
    exact site.handlers

/-- **The `allocate_heap` site**: a placed `allocate_heap` whose source is the GC safepoint of its
heap need is a continuing site. -/
theorem allocateHeap_site {World : Type} {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {lifted : LiftSsaExt.Program}
    {s t : State World} (site : LiftMixed.FramePlacement core s.frame t.frame)
    {external : Exports} (projected : LiftSsaExt.program core external funIndex = some lifted)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < BeamcCore.Opt.ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {stop : Usize} {need : Nat}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 13#u16)
    (sourceAt : folded.fetch s.frame.point = some (.reference (.exec (.gcSafepoint need) [] [])))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨width, localStep⟩ := allocateHeap_local_step site projected unique fits bytecode opcode stopAt within
    sourceAt offset
  exact ⟨width, .placed site localStep⟩

end BeamcProofs.Top.LiftB0Heap
