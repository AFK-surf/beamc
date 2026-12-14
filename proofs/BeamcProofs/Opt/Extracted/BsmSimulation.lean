import BeamcProofs.Opt.Extracted.UnrollSimulation
import BeamcProofs.Opt.Extracted.SpecretLayout
import BeamcProofs.Opt.FullPassSound.Bsm

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas.Std BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation LiftCfgSimulation UnrollSimulation

variable {World : Type}

theorem start_projection {f : ssa.SsaFunction} (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) {fail : ssa.BlockId} {block : ssa.SsaBlock} {dsts args : Specret.Values}
    {dst arg : ssa.ValId} (found : f.blocks.val[fail.val]? = some block) (noArgs : block.params.val = [])
    (oneDst : dsts.val = [dst]) (oneArg : args.val = [arg]) :
    CoreToFullSsa.instr f base entry (.Prim dsts .BsStartMatch args (some fail)) link =
      some (Block.prim ⟨.bsStartMatch, [CoreToFullSsa.operand entry arg], [CoreToFullSsa.slot entry dst],
        some (CoreToFullSsa.blockPc f base fail.val)⟩) := by
  simp only [CoreToFullSsa.instr, CoreToFullSsa.prim, oneDst, oneArg]
  change (do
    let failure ← (do
      let row ← f.blocks.val[fail.val]?
      if row.params.val.isEmpty then some (some (CoreToFullSsa.blockPc f base fail.val)) else none)
    some (Block.prim ⟨.bsStartMatch, [CoreToFullSsa.operand entry arg], [CoreToFullSsa.slot entry dst], failure⟩)) = _
  simp [found, noArgs]

def Started (process : Process World) (input : FullVal) (address : Nat) (after : Process World) : Prop :=
  (∃ slice, input = .bitstring slice ∧ address = process.heap.size ∧
    after = { process with heap := process.heap.push ⟨slice, 0⟩ }) ∨
  (input = .matchCtx address ∧ process.heap[address]?.isSome = true ∧ after = process)

theorem Started.evaluates {runtime : Runtime World} {caller : Nat} {process after : Process World}
    {input : FullVal} {address : Nat} (started : Started process input address after) :
    Prim.eval runtime caller process .bsStartMatch [input] = .values [.matchCtx address] after := by
  rcases started with ⟨slice, rfl, rfl, rfl⟩ | ⟨rfl, live, rfl⟩
  · exact FullPassSound.Bsm.start_on_bitstring runtime caller process slice
  · exact FullPassSound.Bsm.start_reuses_context runtime caller after address live

theorem Started.live {process after : Process World} {input : FullVal} {address : Nat}
    (started : Started process input address after) : after.heap[address]?.isSome = true := by
  rcases started with ⟨slice, rfl, rfl, rfl⟩ | ⟨rfl, live, rfl⟩
  · simp
  · exact live

def startState (s : State World) (dst address : Nat) (after : Process World) : State World :=
  ({ s with process := after } : State World).advance.withRegs (s.frame.regs.write dst (.matchCtx address))

/-- Starting from either a bitstring or a live cursor is silent. For the
bitstring case the exact allocated address and initial position are retained. -/
theorem start_success {runtime : Runtime World} {program : Program} {state : State World}
    {operand : Operand} {dst fault address : Nat} {input : FullVal} {after : Process World}
    (code : CoreToFullSsa.codeAt program state = some (Block.prim ⟨.bsStartMatch, [operand], [dst], some fault⟩))
    (read : operand.read state.frame.regs = some input)
    (started : Started state.process input address after) :
    step runtime program state = .next [] (startState state dst address after) := by
  change (match CoreToFullSsa.codeAt program state with
    | none => TracedStep.stuck | some block => exec runtime program state block) = _
  rw [code]
  simp [exec, execPrim, read, started.evaluates (runtime := runtime) (caller := state.currentModule),
    bindResults, startState, State.withRegs, State.advance]

/-- The original header start can be consumed just before matching the
remaining target instruction. The continuation receives the exact written
cursor, even when the source allocates it at the original site. -/
theorem match_removed_start {runtime : Runtime World} {source target : Program}
    {related : State World → State World → Prop} {s t : State World}
    {operand : Operand} {dst fault address : Nat} {input : FullVal} {after : Process World}
    (code : CoreToFullSsa.codeAt source s = some (Block.prim ⟨.bsStartMatch, [operand], [dst], some fault⟩))
    (read : operand.read s.frame.regs = some input) (started : Started s.process input address after)
    (matched : MatchStep (step runtime source) related (startState s dst address after) (step runtime target t)) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  apply MatchStep.prepend_silent (middle := startState s dst address after) _ matched
  have first := Steps.next (start_success (runtime := runtime) code read started) (.refl _)
  simpa only [List.nil_append] using first

/-- Any non-bitstring value without a live cursor is rejected. This test
depends only on the input value and the cursor heap. -/
def RejectsStart (process : Process World) : FullVal → Prop
  | .bitstring _ => False
  | .matchCtx address => process.heap[address]? = none
  | _ => True

theorem rejects_start {runtime : Runtime World} {caller : Nat} {process : Process World} {input : FullVal}
    (rejects : RejectsStart process input) :
    Prim.eval runtime caller process .bsStartMatch [input] = .failed badarg process := by
  cases input
  case bitstring => exact False.elim rejects
  case matchCtx address =>
    change process.heap[address]? = none at rejects
    simp [Prim.eval]
    change (if (process.heap[address]?.map (address, ·)).isSome = true then _ else _) = _
    simp [rejects]
    rfl
  all_goals rfl

theorem RejectsStart.same_heap {process after : Process World} {input : FullVal}
    (rejected : RejectsStart process input) (heap : process.heap = after.heap) :
    RejectsStart after input := by
  cases input <;> try exact rejected
  case matchCtx address =>
    change after.heap[address]? = none
    rw [← heap]
    exact rejected

def startFailureState (runtime : Runtime World) (s : State World) (fault : Nat) : State World :=
  if fault ≤ s.frame.point.pc then (s.charge runtime 1).2.atPc fault else s.atPc fault

theorem start_failure {runtime : Runtime World} {program : Program} {s : State World}
    {operand : Operand} {dst fault : Nat} {input : FullVal}
    (code : CoreToFullSsa.codeAt program s = some (Block.prim ⟨.bsStartMatch, [operand], [dst], some fault⟩))
    (read : operand.read s.frame.regs = some input)
    (reject : Prim.eval runtime s.currentModule s.process .bsStartMatch [input] = .failed badarg s.process) :
    ControlStep runtime program s (if fault ≤ s.frame.point.pc then 1 else 0) (startFailureState runtime s fault) := by
  have side := deopt_jump runtime program s code (by simp [read]) reject
  refine ⟨?_, ?_⟩
  · rw [side]
    by_cases backward : fault ≤ s.frame.point.pc
    · simp [jump, startFailureState, backward, State.charge]
    · simp [jump, startFailureState, backward, charge]
  · by_cases backward : fault ≤ s.frame.point.pc
    · simp [startFailureState, backward, State.charge, State.atPc]
    · simp [startFailureState, backward, State.atPc, charge]

/-- A bitstring's cursor allocation commutes with the real reduction
check, including the exact post-check budget and the yielded event. -/
theorem allocation_commutes_with_charge (runtime : Runtime World) (s : State World)
    (slice : BitSlice) (cost : Nat) :
    let early : State World := { s with process := { s.process with heap := s.process.heap.push ⟨slice, 0⟩ } }
    (early.charge runtime cost).1 = (s.charge runtime cost).1 ∧
      (early.charge runtime cost).2.process =
        { (s.charge runtime cost).2.process with heap := s.process.heap.push ⟨slice, 0⟩ } :=
  ⟨rfl, rfl⟩

/-- Run the original edge and its header prefix before the late failure,
and match the target's earlier failure at the same logical destination.
Only the separate reduction charges of these paths are erased. -/
theorem match_moved_failure {runtime : Runtime World} {source target : Program}
    {related : State World → State World → Prop} {s t header : State World}
    {src dst : Operand} {sSlot tSlot sFault tFault : Nat} {input : FullVal} {costs : List Nat}
    (prefixRun : Segment runtime source s costs header)
    (sourceCode : CoreToFullSsa.codeAt source header = some (Block.prim ⟨.bsStartMatch, [src], [sSlot], some sFault⟩))
    (targetCode : CoreToFullSsa.codeAt target t = some (Block.prim ⟨.bsStartMatch, [dst], [tSlot], some tFault⟩))
    (sourceRead : src.read header.frame.regs = some input)
    (targetRead : dst.read t.frame.regs = some input)
    (sourceReject : Prim.eval runtime header.currentModule header.process .bsStartMatch [input] = .failed badarg header.process)
    (targetReject : Prim.eval runtime t.currentModule t.process .bsStartMatch [input] = .failed badarg t.process)
    (joined : related (startFailureState runtime header sFault) (startFailureState runtime t tFault)) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  have late := start_failure sourceCode sourceRead sourceReject
  have early := start_failure targetCode targetRead targetReject
  have sourceRun := prefixRun.execution.1.append (Steps.next late.step_eq (.refl _))
  rw [early.step_eq]
  refine ⟨_, _, sourceRun, ?_, joined⟩
  rw [eraseInternalEvents_append, erase_charges]
  have lateHidden := erase_charges runtime.sliceReds header.process.reds
    [if sFault ≤ header.frame.point.pc then 1 else 0]
  have earlyHidden := erase_charges runtime.sliceReds t.process.reds
    [if tFault ≤ t.frame.point.pc then 1 else 0]
  simpa only [LiftCfgSimulation.chargePath, List.append_nil, List.nil_append, eraseInternalEvents,
    List.filter_nil] using lateHidden.trans earlyHidden.symm

end BeamcProofs.Opt.Extracted.Bsm
