import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopAll
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopSchedule

/-! The loop example's linked lift and its three emission cursors: the
forward jump, the fall-through at the end of the loop header, and the back
jump. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Loop

/-- The live emission cursors whose edges land on a block label. -/
inductive Site where
  | jump | fall | back

def Site.index : Site → Usize
  | .jump => 3#usize
  | .fall => 5#usize
  | .back => 6#usize

def Site.block : Site → Usize
  | .jump => 1#usize
  | .fall => 2#usize
  | .back => 3#usize

def Site.current : Site → U32
  | .jump => 2#u32
  | .fall => 3#u32
  | .back => 4#u32

def Site.dense : Site → U32
  | .jump => 1#u32
  | .fall => 2#u32
  | .back => 3#u32

def Site.frameState (plan : LiftPlan) (mc : ssa.program.ModCtx) (site : Site) : FnLift :=
  let l := liftInput plan mc
  match site with
  | .jump => beforeJump l
  | .fall => beforeFall l
  | .back => beforeBack l

theorem scheduledNamed (l : LiftInput) : LiftLiteral.ParamsBelow (scheduled l) := by
  unfold LiftLiteral.ParamsBelow
  change ∀ row ∈ (vec [⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Jump 2#u32 (vec [])⟩, blank 1#u32,
      blank 2#u32, blank 3#u32, blank 4#u32] : alloc.vec.Vec ssa.SsaBlock).val, ∀ id ∈ row.params.val,
    id.val < (vec [ssa.ValType.Term] : alloc.vec.Vec ssa.ValType).val.length
  with_unfolding_all decide

theorem scheduledSlots (l : LiftInput) : ∀ row ∈ (scheduled l).param_regs.val, row.val.Nodup := by
  change ∀ row ∈ (vec [vec [], vec [], vec [], vec []] : alloc.vec.Vec (alloc.vec.Vec U32)).val, row.val.Nodup
  with_unfolding_all decide

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedLoopSites (n) : LiftMixed.ProgOf (core n) := ⟨none⟩

theorem emitted_sites (plan : LiftPlan) (mc : ssa.program.ModCtx) (emptyLiterals : plan.literals.val = []) :
    ∃ linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) function,
      linked.input =
        ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc,
          alloc.vec.Vec.deref plan.literals⟩ ∧
      linked.emitted.blocks = blocks ∧
      ∀ tag : Site, linked.emitsIn tag.block tag.index (tag.frameState plan mc) := by
  let l := liftInput plan mc
  have info0 := emitInfo plan mc
  have jumped := emitJump plan mc
  have fell := emitFall plan mc
  have back := emitBack plan mc
  obtain ⟨startJump, startFall, startBack⟩ := blockStart plan mc
  obtain ⟨jumpStep, backStep⟩ := cursorSteps plan mc
  obtain ⟨doneJump, doneFall, doneBack⟩ := blockDone plan mc
  have infoSchedule : LiftCfgSim.FunctionEmissionSteps l (scheduled l, 0#usize) (afterInfo l, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ info0 rfl
  have jumpSchedule : LiftCfgSim.FunctionEmissionSteps l (scheduled l, 0#usize) (afterJump l, 2#usize) :=
    .emit infoSchedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ jumped rfl
  have fallSchedule : LiftCfgSim.FunctionEmissionSteps l (scheduled l, 0#usize) (afterFall l, 3#usize) :=
    .emit jumpSchedule ⟨3#u32, rfl, by with_unfolding_all decide⟩ fell rfl
  let linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) function :=
    ⟨l, analyzed l, emitted l, by simp [core, vec], ⟨_, analysis plan mc, fun _ h => nomatch h⟩, emitAll plan mc, compact,
      scheduled l, rfl, 4#usize, .emit fallSchedule ⟨4#u32, rfl, by with_unfolding_all decide⟩ back rfl,
      scheduledNamed l, scheduledSlots l, rfl,
      by dsimp only [LiftMixed.NumbersFit, scheduled]; with_unfolding_all decide,
      by first | rfl | with_unfolding_all decide,
      by refine ⟨?_, ?_⟩ <;> first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | (simp; done),
      by first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | (rw [LiftMixed.verify_none_val]; simp; done),
      by first | rfl | with_unfolding_all decide,
      by exact ⟨rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩,
      by first | rfl | with_unfolding_all decide | with_unfolding_all rfl,
      by intro k node pushedAt; exfalso; have inside := (List.getElem?_eq_some_iff.mp pushedAt).1
         exact absurd (Nat.lt_of_lt_of_le inside (Nat.le_of_eq (by first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | rfl | (simp; done)))) (Nat.not_lt_zero k),
      fun _ named => nomatch named⟩
  have literals : plan.literals = vec [] := (alloc.vec.Vec.eq_iff _ _).mpr emptyLiterals
  refine ⟨linked, ?_, rfl, ?_⟩
  · rw [literals]
    rfl
  · intro tag
    have backSchedule : LiftCfgSim.FunctionEmissionSteps l (afterFall l, 3#usize) (emitted l, 4#usize) :=
      .emit .refl ⟨4#u32, rfl, by with_unfolding_all decide⟩ back rfl
    have fallSuffix : LiftCfgSim.FunctionEmissionSteps l (afterJump l, 2#usize) (emitted l, 4#usize) :=
      .emit (.emit .refl ⟨3#u32, rfl, by with_unfolding_all decide⟩ fell rfl)
        ⟨4#u32, rfl, by with_unfolding_all decide⟩ back rfl
    cases tag
    · exact ⟨2#usize, afterInfo l, afterJump l, (beforeJump l, 3#usize), (afterJump l, 4#usize),
        infoSchedule, jumped, rfl, fallSuffix, startJump, .refl, jumpStep, doneJump⟩
    · exact ⟨3#usize, afterJump l, afterFall l, (beforeFall l, 5#usize), (beforeFall l, 5#usize),
        jumpSchedule, fell, rfl, backSchedule, startFall, .refl, .refl, doneFall⟩
    · exact ⟨4#usize, afterFall l, emitted l, (beforeBack l, 6#usize), (emitted l, 7#usize),
        fallSchedule, back, rfl, .refl, startBack, .refl, backStep, doneBack⟩

private def discoverySeed : alloc.vec.Vec U32 :=
  vec [0#u32, ssa.verify.NONE, ssa.verify.NONE, ssa.verify.NONE, ssa.verify.NONE]

def visited : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, 1#u32, 2#u32, 3#u32]

private theorem discover :
    ssa.verify.compact_and_mark_loops_core_loop0 blocks blocks.len discoverySeed (vec [0#u32]) 0#usize false =
      ok (visited, false) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem visitedRows (i : Nat) :
    BeamcProofs.Ssa.marked visited.val i ↔ BeamcProofs.Opt.Extracted.LiftReachability.Reachable blocks i := by
  have onlyFirst : ∀ j, BeamcProofs.Ssa.marked discoverySeed.val j → j = 0 := by
    intro j seen
    cases j with
    | zero => rfl
    | succ j =>
      rcases j with _ | _ | _ | _ | j
      all_goals
        exact (seen (by with_unfolding_all rfl)).elim
  have fits : blocks.val.length < ssa.verify.NONE.val := by
    rw [BeamcProofs.Ssa.none_val]
    change 5 < U32.max
    scalar_tac
  exact (BeamcProofs.Opt.Extracted.LiftReachability.visit_reachable fits rfl rfl onlyFirst rfl discover).2.2 i

end Loop

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
