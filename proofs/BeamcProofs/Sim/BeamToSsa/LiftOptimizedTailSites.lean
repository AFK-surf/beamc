import BeamcProofs.Sim.BeamToSsa.LiftTailCursorFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimized

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailSites

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program (LiftPlan)
open BeamcProofs.Opt.Extracted
open LiftMixed
open LiftOptimizedEcho.Fixture (vec echoRawBefore echoRawEntry echoEntrySuccessors echoAtoms)
open LiftOptimizedEcho.Fixture.TailCursor

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedTailSites (f : CallFixture) (n) : LiftMixed.ProgOf (f.core n) := ⟨none⟩

def atomNames : CallFixture → List String
  | .transfer => LiftOptimizedEcho.Fixture.TailCall.atoms
  | .loop => echoAtoms

def link (f : CallFixture) : Frontend.Linkage := ⟨atomNames f, fun _ _ _ => false, fun _ => none, fun _ => 0⟩

def sourceFrame (pc : Nat) (value : FullVal) : Frame :=
  ⟨⟨31, pc⟩, fun i => [value][i]?, [], none⟩

def targetFrame (value : FullVal) : Frame :=
  ⟨⟨31, 2⟩, (sourceFrame 0 value).regs.write 2 value, [], none⟩

private theorem reached (f : CallFixture) : LiftReachability.Reachable (rawRows f) 2 :=
  .edge .entry ⟨echoRawEntry, vec [2#u32], 2#u32, rfl, echoEntrySuccessors, by simp [vec], rfl⟩

private def visited : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, 1#u32]

private theorem visited_tail (f : CallFixture)
    (noSuccessor : ssa.verify.block_succs (bodyRow f) (alloc.vec.Vec.new U32) = ok (vec []))
    (i : Nat) : BeamcProofs.Ssa.marked visited.val i ↔ LiftReachability.Reachable (rawRows f) i := by
  have bounds : ∀ i, LiftReachability.Reachable (rawRows f) i ↔ i = 0 ∨ i = 2 := by
    intro i
    constructor
    · intro reach
      induction reach with
      | entry => exact .inl rfl
      | @edge origin target _ edge ih =>
        obtain ⟨row, successors, id, found, computed, member, valueAt⟩ := edge
        rcases ih with rfl | rfl
        · change some echoRawEntry = some row at found
          obtain rfl := Option.some.inj found.symm
          rw [echoEntrySuccessors] at computed
          obtain rfl := Result.ok_injective computed.symm
          change id ∈ [2#u32] at member
          obtain rfl := List.mem_singleton.mp member
          exact .inr valueAt.symm
        · change some (bodyRow f) = some row at found
          obtain rfl := Option.some.inj found.symm
          rw [noSuccessor] at computed
          obtain rfl := Result.ok_injective computed.symm
          change id ∈ [] at member
          cases member
    · rintro (rfl | rfl)
      · exact .entry
      · exact reached f
  rw [bounds]
  rcases i with _ | _ | _ | i
  · change 0#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · change ssa.verify.NONE ≠ ssa.verify.NONE ↔ _
    simp
  · change 1#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · simp [BeamcProofs.Ssa.marked, BeamcProofs.Ssa.slot, visited, vec]

private theorem call_registers (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (value : FullVal) :
    LiftFrame.RegistersAgree (cursor f plan mc) (f.fn.blocks.val[0]'(by cases f <;> decide)).params.val
      (sourceFrame 3 value).regs (targetFrame value).regs := by
  constructor
  · intro i range id binding
    change i < 3 at range
    change ([some 1#u32, none, none] : List (Option U32))[i]? = some (some id) at binding
    interval_cases i
    · obtain rfl := Option.some.inj (Option.some.inj binding.symm)
      cases f <;> with_unfolding_all rfl
    · cases binding
    · cases binding
  · intro i range
    change i < 0 at range
    omega
  · intro i range id binding
    change i < 3 at range
    change ([some 1#u32, none, none] : List (Option U32))[i]? = some (some id) at binding
    interval_cases i
    · cases f <;> with_unfolding_all rfl
    · cases binding
    · cases binding
  · intro i range
    change i < 0 at range
    omega
  · intro i range
    change i < 0 at range
    omega
  · intro i range
    change i < 0 at range
    omega

/-- Both compiled callers share an entry skeleton. The bodies are paired
at the emitted CALL_ONLY instruction and its own TailCallDirect row. -/
theorem call_site (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) (value : FullVal)
    (labels : mc.label_func = f.labelMap) :
    PendingBlockLabel (f.core plan.ctx.atoms.names) (sourceFrame 2 value) (targetFrame value) := by
  obtain ⟨lifted, module, _, emitted, emission⟩ := emitted_call f plan mc labels
  have existsContext : (Frontend.moduleContext (link f) f.beam []).isSome = true := by
    cases f <;> with_unfolding_all rfl
  let context := (Frontend.moduleContext (link f) f.beam []).get existsContext
  have noSuccessor : ssa.verify.block_succs (bodyRow f) (alloc.vec.Vec.new U32) = ok (vec []) :=
    body_successors f
  let placement : FramePlacement (f.core plan.ctx.atoms.names) (sourceFrame 3 value) (targetFrame value) :=
    { fn := f.fn
      lifted := lifted
      context := context
      block := 1#usize
      bytecode := 3#usize
      state := cursor f plan mc
      base := 0
      offset := 0
      current := 2#u32
      dense := 1#u32
      original := bodyRow f
      prefixRow := echoRawBefore
      row := f.fn.blocks.val[1]'(by cases f <;> decide)
      entry := f.fn.blocks.val[0]'(by cases f <;> decide)
      visited := visited
      sameModule := by rw [module]; cases f <;> with_unfolding_all rfl
      sourcePc := by cases f <;> with_unfolding_all rfl
      emission := emission
      active := rfl
      prefixAt := rfl
      originalAt := by rw [emitted]; rfl
      reachable := by rw [emitted]; exact reached f
      visitedWidth := by rw [emitted]; rfl
      visitedRows := by rw [emitted]; exact visited_tail f noSuccessor
      rank := by with_unfolding_all rfl
      sourceMod := by cases f <;> with_unfolding_all rfl
      functionMod := by cases f <;> with_unfolding_all rfl
      linked := by cases f <;> with_unfolding_all rfl
      rowAt := by cases f <;> rfl
      entryAt := by cases f <;> rfl
      instructionPrefix := List.nil_prefix
      widthLower := by cases f <;> exact Nat.zero_le _
      widthUpper := by cases f <;> exact Nat.zero_le _
      offsetEq := by cases f <;> rfl
      targetPc := by cases f <;> with_unfolding_all rfl
      registers := call_registers f plan mc value
      registerWidth := ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩
      handlers := ⟨.nil, rfl, rfl, rfl⟩
      contextOrigin := fun _ h => nomatch h }
  exact ⟨placement, 2#usize, LiftOptimizedEcho.Fixture.fixture.code.val[2], rfl, rfl,
    by cases f <;> with_unfolding_all rfl, by rw [module]; cases f <;> rfl, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailSites
