import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopSites
import BeamcProofs.Sim.BeamToSsa.LiftEdgeLandings

/-! Real call sites for the jump and fall-through landings, on the loop
example: block 1 jumps forward to the loop header, the header falls through
to block 3, and block 3 jumps back to the header. The header carries the
reduction check the compactor inserts, so the jump landings are one
instruction past its block start. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Loop

open Aeneas Aeneas.Std BeamcCore.Opt BeamcCore.Lift beamc_core

def Site.offset : Site → Nat
  | .fall => 1
  | _ => 0

def Site.sourcePc : Site → Nat
  | .jump => 3
  | .fall => 5
  | .back => 6

def Site.targetPc : Site → Nat
  | .jump => 2
  | .fall => 4
  | .back => 5

def Site.original : Site → ssa.SsaBlock
  | .jump => jumpRow 2#u32 3#u32
  | .fall => jumpRow 3#u32 4#u32
  | .back => jumpRow 4#u32 3#u32

def Site.prefixRow : Site → ssa.SsaBlock
  | .jump => blank 2#u32
  | .fall => blank 3#u32
  | .back => blank 4#u32

def Site.finalRow : Site → ssa.SsaBlock
  | .jump => ⟨1#u32, vec [], vec [], .Jump 2#u32 (vec [])⟩
  | .fall => ⟨2#u32, vec [], vec [.RedsCheck 1#u32], .Jump 3#u32 (vec [])⟩
  | .back => ⟨3#u32, vec [], vec [], .Jump 2#u32 (vec [])⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Loop

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoop

open Spec FullMachine
open BeamcProofs.Opt.Extracted
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Loop

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedLoopLanding (n) : LiftMixed.ProgOf (core n) := ⟨none⟩

def link : Frontend.Linkage := ⟨echoAtoms, fun _ _ _ => false, fun _ => none, fun _ => 0⟩

/-- Both machines keep the call's arguments in their registers and no
handlers, so their frames differ only in their program point. -/
def frameAt (args : List FullVal) (pc : Nat) : Frame := ⟨⟨31, pc⟩, fun n => args[n]?, [], none⟩

def context : Frontend.Context :=
  (Frontend.moduleContext link beamModule []).get (by with_unfolding_all rfl)

theorem placement (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (literals : plan.literals.val = []) (args : List FullVal) (tag : Site) :
    ∃ site : LiftMixed.FramePlacement (core plan.ctx.atoms.names) (frameAt args tag.sourcePc)
      (frameAt args tag.targetPc),
      site.state = tag.frameState plan mc ∧ site.block = tag.block ∧ site.bytecode = tag.index ∧
        site.context = context ∧ site.lifted.input.m = beamModule ∧
        site.fn = function ∧ site.visited = visited ∧ site.base = 0 ∧
        site.lifted.emitted.blocks = blocks ∧
        site.lifted.input = ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc,
          alloc.vec.Vec.deref plan.literals⟩ ∧
        ∀ other : Site, site.lifted.emitsIn other.block other.index (other.frameState plan mc) := by
  obtain ⟨lifted, inputEq, emittedEq, emission⟩ := emitted_sites plan mc literals
  refine ⟨{
    fn := function
    lifted := lifted
    context := context
    block := tag.block
    bytecode := tag.index
    state := tag.frameState plan mc
    base := 0
    offset := tag.offset
    current := tag.current
    dense := tag.dense
    original := tag.original
    prefixRow := tag.prefixRow
    row := tag.finalRow
    entry := function.blocks.val[0]
    visited := visited
    sameModule := by rw [inputEq]; with_unfolding_all rfl
    sourcePc := by cases tag <;> with_unfolding_all rfl
    emission := emission tag
    active := by cases tag <;> rfl
    prefixAt := by cases tag <;> rfl
    originalAt := by rw [emittedEq]; cases tag <;> rfl
    reachable := by
      rw [emittedEq, ← visitedRows]
      cases tag
      · change 1#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
      · change 2#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
      · change 3#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
    visitedWidth := by rw [emittedEq]; rfl
    visitedRows := by rw [emittedEq]; exact visitedRows
    rank := by cases tag <;> with_unfolding_all rfl
    sourceMod := by with_unfolding_all rfl
    functionMod := by with_unfolding_all rfl
    linked := by with_unfolding_all rfl
    rowAt := by cases tag <;> rfl
    entryAt := rfl
    instructionPrefix := by cases tag <;> exact List.nil_prefix
    widthLower := by cases tag <;> decide
    widthUpper := by cases tag <;> decide
    offsetEq := by cases tag <;> rfl
    targetPc := by cases tag <;> with_unfolding_all rfl
    registers := ?_
    registerWidth := by cases tag <;> exact ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩
    handlers := by cases tag <;> exact ⟨.nil, rfl, rfl, rfl⟩
    contextOrigin := fun _ h => nomatch h }, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl,
      emittedEq, inputEq, emission⟩
  swap
  · rw [inputEq]
  constructor
  · intro i range id binding
    cases tag <;> rcases i with _ | _ | _ | i <;> cases binding
  · intro i range
    have : i < 0 := by cases tag <;> exact range
    omega
  · intro i range id binding
    cases tag <;> rcases i with _ | _ | _ | i <;> cases binding
  · intro i range
    have : i < 0 := by cases tag <;> exact range
    omega
  · intro i range id binding
    have : i < 0 := by cases tag <;> exact range
    omega
  · intro i range id binding
    have : i < 0 := by cases tag <;> exact range
    omega

open scoped LiftOptimizedEcho.Fixture.Evaluation in
private theorem edge (plan : LiftPlan) (mc : ssa.program.ModCtx) (tag : Site) (dest : Usize)
    (inside : dest = 2#usize ∨ dest = 3#usize) :
    FnLift.edge_args (tag.frameState plan mc) (liftInput plan mc) dest none tag.index =
      ok (Aeneas.Std.core.result.Result.Ok (vec [])) := by
  rcases System.Platform.numBits_eq with bits | bits <;> rcases inside with rfl | rfl <;> cases tag
  all_goals finish_lift_reduction

/-- The landing on the loop header from a source `jump`: the forward jump of
block 1 (`tag = .jump`) or the back jump of block 3 (`tag = .back`). The
header's emitted row is empty, while its compacted row starts with the
inserted reduction check, so the landing is one instruction past the block
start. -/
theorem jumpLanding (plan : LiftPlan) (mc : ssa.program.ModCtx) (literals : plan.literals.val = [])
    (args : List FullVal) (tag : Site) (jumping : tag = .jump ∨ tag = .back) :
    LiftMixed.PendingBlockLabel (core plan.ctx.atoms.names) (frameAt args 4) (frameAt args 4) := by
  obtain ⟨site, st, blockEq, indexEq, ctx, m, fn, vis, base, emittedEq, inputEq, emission⟩ :=
    placement plan mc literals args tag
  have fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val := by
    rw [emittedEq]; with_unfolding_all decide
  have reached : LiftReachability.Reachable site.lifted.emitted.blocks 3 := by
    rw [emittedEq, ← visitedRows]
    change 2#u32 ≠ ssa.verify.NONE
    with_unfolding_all decide
  have landing : ∀ (dense : U32) (final : ssa.SsaBlock),
      dense.val = LiftNumbering.reachableRank site.visited.val 3 → site.fn.blocks.val[dense.val]? = some final →
      (frameAt args 4).point = ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
        (final.instrs.val.length - (jumpRow 3#u32 4#u32).instrs.val.length)⟩ := by
    intro dense final rank row
    rw [vis] at rank
    obtain rfl : dense = 2#u32 := UScalar.eq_of_val_eq (by rw [rank]; with_unfolding_all rfl)
    rw [fn] at row
    obtain rfl := Option.some.inj (row.symm.trans rfl)
    rw [fn, base]
    with_unfolding_all rfl
  have labelPc : site.context.offsets[4]? = some 4 := by rw [ctx]; with_unfolding_all rfl
  have nextPc : site.context.offsets[4 + 1]? = some (4 + 1) := by rw [ctx]; with_unfolding_all rfl
  rcases jumping with rfl | rfl
  · exact LiftEdgeLandings.jump_label_production site (dest := 2#usize) (index := 3#usize) (bytecode := 5#usize)
      (label := 4#usize) (id := 3#u32) (destState := beforeFall (liftInput plan mc)) (before := blank 3#u32)
      (instruction := label 3#u64) (writes := []) (st0 := vec []) (stop := 4#usize) (siteIns := jump 3#u32)
      (destLabel := 3#u32) fits (by rw [st, inputEq]; exact edge plan mc .jump 2#usize (.inl rfl))
      (emission .fall) rfl rfl rfl rfl rfl (by rw [emittedEq]; rfl) reached
      (by rw [st]; change 4 ≤ U32.max; scalar_tac) (by rw [blockEq, st]; rfl) (by rw [blockEq, st]; rfl)
      (by rw [indexEq]; decide) (by rw [indexEq, m]; rfl) rfl rfl (by with_unfolding_all rfl)
      ⟨2#u32, by rw [st]; rfl, by with_unfolding_all decide, rfl⟩ ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩
      (by decide) rfl rfl labelPc nextPc (by rw [m]; rfl) rfl rfl rfl landing rfl rfl
  · exact LiftEdgeLandings.jump_label_production site (dest := 2#usize) (index := 6#usize) (bytecode := 5#usize)
      (label := 4#usize) (id := 3#u32) (destState := beforeFall (liftInput plan mc)) (before := blank 3#u32)
      (instruction := label 3#u64) (writes := []) (st0 := vec []) (stop := 7#usize) (siteIns := jump 3#u32)
      (destLabel := 3#u32) fits (by rw [st, inputEq]; exact edge plan mc .back 2#usize (.inl rfl))
      (emission .fall) rfl rfl rfl rfl rfl (by rw [emittedEq]; rfl) reached
      (by rw [st]; change 4 ≤ U32.max; scalar_tac) (by rw [blockEq, st]; rfl) (by rw [blockEq, st]; rfl)
      (by rw [indexEq]; decide) (by rw [indexEq, m]; rfl) rfl rfl (by with_unfolding_all rfl)
      ⟨2#u32, by rw [st]; rfl, by with_unfolding_all decide, rfl⟩ ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩
      (by decide) rfl rfl labelPc nextPc (by rw [m]; rfl) rfl rfl rfl landing rfl rfl

/-- The loop header has no terminator of its own: at its end the
fall-through jump lands on block 3's label, whose compacted row adds no
instruction. -/
theorem fallLanding (plan : LiftPlan) (mc : ssa.program.ModCtx) (literals : plan.literals.val = [])
    (args : List FullVal) :
    LiftMixed.PendingBlockLabel (core plan.ctx.atoms.names) (frameAt args 5) (frameAt args 5) := by
  obtain ⟨site, st, blockEq, indexEq, ctx, m, fn, vis, base, emittedEq, inputEq, emission⟩ :=
    placement plan mc literals args .fall
  refine LiftEdgeLandings.fallthrough_label_production site (dest := 3#usize) (index := 5#usize)
    (bytecode := 6#usize) (label := 5#usize) (id := 4#u32) (destState := beforeBack (liftInput plan mc))
    (before := blank 4#u32) (original := jumpRow 4#u32 3#u32) (instruction := label 4#u64) (writes := [])
    (st0 := vec []) (stop := 5#usize) (by rw [emittedEq]; with_unfolding_all decide)
    (by rw [st, inputEq]; exact edge plan mc .fall 3#usize (.inr rfl))
    (emission .back) rfl rfl rfl rfl rfl (by rw [emittedEq]; rfl) ?_
    (by rw [st]; change 4 ≤ U32.max; scalar_tac) (by rw [blockEq, st]; rfl) (by rw [blockEq, st]; rfl)
    (by rw [indexEq]; rfl) (by rw [blockEq]; rfl) (by rw [blockEq, st]; show 2 + 1 < 4; decide)
    ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩ (by decide) rfl rfl
    (by rw [ctx]; with_unfolding_all rfl) (by rw [ctx]; with_unfolding_all rfl) (by rw [m]; rfl) rfl rfl rfl
    ?_ rfl rfl
  · rw [emittedEq, ← visitedRows]
    change 3#u32 ≠ ssa.verify.NONE
    with_unfolding_all decide
  · intro dense final rank row
    rw [vis] at rank
    obtain rfl : dense = 3#u32 := UScalar.eq_of_val_eq (by rw [rank]; with_unfolding_all rfl)
    rw [fn] at row
    obtain rfl := Option.some.inj (row.symm.trans rfl)
    rw [fn, base]
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoop
