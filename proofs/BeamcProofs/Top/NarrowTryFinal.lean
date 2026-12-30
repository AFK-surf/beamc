import BeamcProofs.Top.NarrowTryClosure
import BeamcProofs.Top.NarrowTryEdgesOk
import BeamcProofs.Top.NarrowTryLabelRow
import BeamcProofs.Top.NarrowRowsAll

/-!
# `GoodE` across `FunctionEmissionSteps` and `lift_all` (`NarrowTryFinal`)

Closes `function_emission_goodE` and `lift_all_goodE` on top of `NarrowTryClosure.lean`,
yielding `PendingTryEdgeOk input.m emitted` for every function emitted in a certified run.
-/

namespace BeamcProofs.Top.NarrowTryFinal

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin (PushedRow RecOk)
open BeamcProofs.Top.NarrowRawTryEdges (GoodE PendingTryEdgeOk)
open BeamcProofs.Top.NarrowTryAll (EffsPushed)
open BeamcProofs.Top.NarrowTryClosure (effsPushed_of_table lift_block_goodE)
open BeamcProofs.Top.NarrowTryEdgesOk (terminate_block_goodE rawTryEdgeOk_of_pending handlerEdgesOk_of_raw)

/-- Every scheduled block `b ≥ nextBlock` with `ssa_of[b] = some id` (`id ≠ NONE`) still has
`term = .Unreachable`. -/
def ScheduledUnreach (s : FnLift) (nextBlock : Nat) : Prop :=
  ∀ (b : Nat) (id : U32), nextBlock ≤ b → s.ssa_of.val[b]? = some id →
    id ≠ BeamcCore.Lift.ssa.program.NONE →
    ∃ row, s.blocks.val[id.val]? = some row ∧ row.term = .Unreachable

/-- Every pair of distinct scheduled block indices maps to distinct SSA block IDs (when `≠ NONE`). -/
def DistinctSsaOf (s : FnLift) : Prop :=
  ∀ (b1 b2 : Nat) (id1 id2 : U32), b1 ≠ b2 →
    s.ssa_of.val[b1]? = some id1 → s.ssa_of.val[b2]? = some id2 →
    id1 ≠ BeamcCore.Lift.ssa.program.NONE → id2 ≠ BeamcCore.Lift.ssa.program.NONE →
    id1 ≠ id2

private theorem lift_block_preserves_unreach {input : LiftInput} {self after : FnLift} {b : Usize}
    (distinct : DistinctSsaOf self)
    (unreach : ScheduledUnreach self b.val)
    (numbered : ∃ id, self.ssa_of.val[b.val]? = some id ∧ id ≠ BeamcCore.Lift.ssa.program.NONE)
    (finFits : after.blocks.val.length < 2 ^ 32)
    (run : FnLift.lift_block self input b = ok (core.result.Result.Ok (), after)) :
    ScheduledUnreach after (b.val + 1) := by
  obtain ⟨first, last, setup, walked, stop⟩ := LiftLiteral.block_start_emission run
  obtain ⟨bid, hbid, hcur, hblocks⟩ := LiftClosedRows.block_start_cursor setup
  have hssa1 : first.1.ssa_of = self.ssa_of :=
    (LiftEmissionEffects.block_start_frame setup).numbers
  have grown := (LiftEmissionGrowth.emission_steps_grow walked).trans
    (LiftEmissionGrowth.block_finish_grows stop)
  have hssa2 : after.ssa_of = first.1.ssa_of := grown.numbers
  obtain ⟨bid', hbid', hne'⟩ := numbered
  have hbidEq : bid' = bid := Option.some.inj (hbid'.symm.trans hbid)
  subst bid'
  intro b' id' hb' hid' hne
  rw [hssa2, hssa1] at hid'
  have hbne : b' ≠ b.val := by omega
  have hidNe : id' ≠ bid := distinct b' b.val id' bid hbne hid' hbid hne hne'
  obtain ⟨row, hrow, hterm⟩ := unreach b' id' (by omega) hid' hne
  have hlt : id'.val < first.1.blocks.val.length := by
    rw [hblocks]; exact (List.getElem?_eq_some_iff.mp hrow).1
  rcases grown.frozen with full | frozen
  · exact absurd full (Nat.not_le.mpr finFits)
  · obtain ⟨_, hkept⟩ := frozen id' hlt (by rw [hcur]; intro eq; exact hidNe (Option.some.inj eq.symm))
    rw [hblocks] at hkept
    exact ⟨row, hkept.trans hrow, hterm⟩

/-- Walk `LiftCfgSim.FunctionEmissionSteps`, carrying `GoodE`, `EffsPushed`, `RecOk`,
`DistinctSsaOf`, and `ScheduledUnreach` forward from `start` to `finish`. -/
theorem function_emission_goodE {input : LiftInput}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    {start finish : FnLift × Usize}
    (walk : LiftCfgSim.FunctionEmissionSteps input start finish) :
    EffsPushed input.m start.1 →
    RecOk (PushedRow input.m) start.1 →
    DistinctSsaOf start.1 →
    ScheduledUnreach start.1 start.2.val →
    finish.1.blocks.val.length < 2 ^ 32 →
    GoodE input.m start.1 →
    GoodE input.m finish.1 := by
  suffices h :
      ∀ {s f : FnLift × Usize},
        LiftCfgSim.FunctionEmissionSteps input s f →
        EffsPushed input.m s.1 →
        RecOk (PushedRow input.m) s.1 →
        DistinctSsaOf s.1 →
        ScheduledUnreach s.1 s.2.val →
        f.1.blocks.val.length < 2 ^ 32 →
        GoodE input.m s.1 →
        EffsPushed input.m f.1 ∧ RecOk (PushedRow input.m) f.1 ∧
          DistinctSsaOf f.1 ∧ ScheduledUnreach f.1 f.2.val ∧ GoodE input.m f.1 by
    intro he hr hd hu hf hg
    exact (h walk he hr hd hu hf hg).2.2.2.2
  intro s f w
  induction w with
  | refl => exact fun he hr hd hu _ hg => ⟨he, hr, hd, hu, hg⟩
  | @skip cur b next prev unnumbered advance ih =>
    intro he hr hd hu hf hg
    obtain ⟨he1, hr1, hd1, hu1, hg1⟩ := ih he hr hd hu hf hg
    refine ⟨he1, hr1, hd1, ?_, hg1⟩
    intro k id hk hid hne
    have hle : b.val ≤ k := by
      have ha : next.val = b.val + 1 := by rw [advance]
      calc b.val ≤ b.val + 1 := Nat.le_succ _
        _ = next.val := ha.symm
        _ ≤ k := hk
    exact hu1 k id hle hid hne
  | @emit cur emitted b next prev numbered blockRun advance ih =>
    intro he hr hd hu hf hg
    have hcurFits : cur.blocks.val.length < 2 ^ 32 := by
      obtain ⟨first, last, setup, walked, stop⟩ := LiftLiteral.block_start_emission blockRun
      have g := (LiftEmissionGrowth.emission_steps_grow walked).trans
        (LiftEmissionGrowth.block_finish_grows stop)
      have hlen := g.rows.length_le
      obtain ⟨_, _, _, hbl⟩ := LiftClosedRows.block_start_cursor setup
      rw [hbl] at hlen
      exact Nat.lt_of_le_of_lt hlen hf
    obtain ⟨he1, hr1, hd1, hu1, hg1⟩ := ih he hr hd hu hcurFits hg
    have hthis : ∀ bid, cur.ssa_of.val[b.val]? = some bid →
        ∃ row, cur.blocks.val[bid.val]? = some row ∧ row.term = .Unreachable := by
      intro bid hbid
      obtain ⟨bid', hbid', hne'⟩ := numbered
      have heq := Option.some.inj (hbid'.symm.trans hbid)
      subst heq
      exact hu1 b.val bid' (Nat.le_refl _) hbid' hne'
    have hg2 := lift_block_goodE code he1 hf hg1 hthis hr1 blockRun
    have hstep := LiftCfgSim.FunctionEmissionSteps.emit .refl numbered blockRun advance
    have hstEq := LiftEmissionEffects.function_emission_effect_table hstep
    have hu2 := lift_block_preserves_unreach hd1 hu1 numbered hf blockRun
    have hframe := LiftEmissionEffects.function_emission_frame hstep
    refine ⟨effsPushed_of_table hstEq.1 hstEq.2 he1,
      fun k st hk => hr1 k st (by unfold LiftHandlerAnalysis.Recorded at hk ⊢; rwa [← hframe.entries]),
      by
        intro b1 b2 id1 id2 hb h1 h2 hn1 hn2
        rw [hframe.numbers] at h1 h2
        exact hd1 b1 b2 id1 id2 hb h1 h2 hn1 hn2,
      by rwa [advance],
      hg2⟩

end BeamcProofs.Top.NarrowTryFinal
