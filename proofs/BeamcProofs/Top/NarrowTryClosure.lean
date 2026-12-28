import BeamcProofs.Top.NarrowTryRun
import BeamcProofs.Sim.BeamToSsa.LiftEmissionEffects
import BeamcProofs.Sim.BeamToSsa.LiftEmissionSchedule
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows

/-!
# `GoodE` across `lift_block`, `lift_all`, and `lift_function` (`NarrowTryClosure`)

Composes `NarrowTryRun.lift_instr_goodE` with:
- `LiftEmissionEffects` (exact `HandlerEffects` / `effs` preservation across emission),
- `LiftEmissionGrowth` / `LiftEmissionSchedule` (`RowsGrow` block-count monotonicity),
- `LiftClosedRows` (`block_start_cursor` / `function_steps_freeze`), and
- `LiftLiteral.block_start_emission`
to prove `GoodE input.m emitted` for every function emitted in a certified run.
-/

namespace BeamcProofs.Top.NarrowTryClosure

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin (PushedRow)
open BeamcProofs.Top.NarrowRawTryEdges (GoodE PendingTryEdgeOk CurUnreachable)
open BeamcProofs.Top.NarrowTryAll (EffsPushed)
open BeamcProofs.Top.NarrowTryEdgesWalk (terminate_goodE)
open BeamcProofs.Top.NarrowTryRun (lift_instr_goodE)

/-- Convert `LiftHandlerOrigin.PushOk (PushedRow m) s` into `NarrowTryAll.EffsPushed m s`. -/
theorem effsPushed_of_pushOk {m : beam.BeamModule} {s : FnLift}
    (hp : LiftHandlerOrigin.PushOk (PushedRow m) s) : EffsPushed m s :=
  fun idx e p heff hpush => hp idx e heff p hpush

/-- `EffsPushed` depends only on `s.fi.start` and `s.effs`. -/
theorem effsPushed_of_table {m : beam.BeamModule} {s t : FnLift}
    (hstart : t.fi.start = s.fi.start) (heffs : t.effs = s.effs)
    (h : EffsPushed m s) : EffsPushed m t := by
  intro idx e p read hpush
  have read' : FnLift.eff s idx = ok e := by
    unfold FnLift.eff at read ⊢
    rwa [hstart, heffs] at read
  exact h idx e p read' hpush

/-- Walk `LiftCfgSim.EmissionSteps`, preserving `GoodE` whenever the final state fits in `U32`. -/
theorem emission_steps_goodE {input : LiftInput} {block : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    {start finish : FnLift × Usize}
    (walk : LiftCfgSim.EmissionSteps input block start finish)
    (heffs : EffsPushed input.m start.1)
    (finFits : finish.1.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m start.1) :
    GoodE input.m finish.1 := by
  revert finFits
  induction walk with
  | refl => exact fun _ => hg
  | @next before after stepIdx prev _ instrRun _ ih =>
    intro finFits
    have hbeforeFits : before.1.blocks.val.length < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (LiftEmissionGrowth.lift_instr_grows instrRun).rows.length_le finFits
    have hgBefore := ih hbeforeFits
    have ⟨hst, he⟩ := LiftEmissionEffects.emission_steps_effect_table prev
    exact lift_instr_goodE code (effsPushed_of_table hst he heffs) hbeforeFits finFits hgBefore instrRun

/-- The tail of `FnLift.lift_block_loop2.body` preserves `GoodE` on `done (Ok (), after)`. -/
theorem block_loop2_tail_goodE {input : LiftInput} {b : Usize} {s after : FnLift} {i1 : Usize}
    (hg : GoodE input.m s)
    (h : (do
      let b2 := core.option.Option.is_some s.cur
      if b2 then do
        let i2 ← b + 1#usize
        let i3 := alloc.vec.Vec.len s.bstart
        if i2 >= i3 then do
          let ce ← FnLift.err s input (toStr "control falls off the end of the function") i1
          ok (done (core.result.Result.Err ce, s))
        else do
          let i4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.ssa_of i2
          if i4 = ssa.program.NONE then do
            let ce ← FnLift.err s input (toStr "control falls off the end of the function") i1
            ok (done (core.result.Result.Err ce, s))
          else do
            let r ← FnLift.edge_args s input i2 none i1
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val => do
              let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.ssa_of i2
              let self1 ← FnLift.terminate s (ssa.SsaTerm.Jump i5 val)
              ok (done (core.result.Result.Ok (), self1))
            | core.ops.control_flow.ControlFlow.Break residual => do
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame beamc_core.CompileError) residual
              ok (done (r1, s))
      else ok (done (core.result.Result.Ok (), s))) =
      ok (ControlFlow.done (α := FnLift × Usize) (core.result.Result.Ok (), after))) :
    GoodE input.m after := by
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))).1
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        cases (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))).1
      · obtain ⟨r, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf, cfRun, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r with
        | Ok val =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          obtain ⟨t, _, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨s1, termRun, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))
          exact terminate_goodE s (ssa.SsaTerm.Jump t val) hg s1 termRun
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          obtain ⟨r1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at h1
          cases h1
          cases (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))).1
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))
    exact hg

/-- `block_start` preserves `GoodE` when the target block `bid` is still `.Unreachable` and the
loaded entry handler stack satisfies `RowsOk (PushedRow input.m)`. -/
theorem block_start_goodE {input : LiftInput} {self : FnLift} {b : Usize}
    {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts self b start)
    (hg : GoodE input.m self)
    (unreach : ∀ bid, self.ssa_of.val[b.val]? = some bid →
      ∃ row, self.blocks.val[bid.val]? = some row ∧ row.term = .Unreachable)
    (hstOk : LiftHandlerOrigin.RowsOk (PushedRow input.m) start.1.hstack) :
    GoodE input.m start.1 := by
  obtain ⟨bid, hbid, hcur, hblocks⟩ := LiftClosedRows.block_start_cursor started
  obtain ⟨hpend, _, _⟩ := hg
  have hssa : start.1.ssa_of = self.ssa_of :=
    (LiftEmissionEffects.block_start_frame started).numbers
  have hlb : start.1.label_block = self.label_block := by
    obtain ⟨_, _, setup⟩ := started
    change Std.bind (alloc.vec.Vec.index _ self.ssa_of b) _ = _ at setup
    obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
    simp only [lift, bind_ok] at setup
    obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
    obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
    obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
    obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
    obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
    obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
    obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
    obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
    obtain rfl := Result.ok_injective setup
    rfl
  refine ⟨?_, ?_, hstOk⟩
  · intro k blk atK ins hins raw htry hraw
    rw [hblocks] at atK
    simpa only [NarrowRawTryEdges.TryTrampoline, LiftHandlerAnalysis.LabelBlock, hlb, hssa, hblocks] using
      hpend k blk atK ins hins raw htry hraw
  · intro c hc
    rw [hcur] at hc
    obtain rfl := Option.some.inj hc
    rw [hblocks]
    exact unreach bid hbid

private theorem block_start_effect_pair {state : FnLift} {b : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state b start) :
    start.1.fi.start = state.fi.start ∧ start.1.effs = state.effs := by
  obtain ⟨_, _, setup⟩ := started
  change Std.bind (alloc.vec.Vec.index _ state.ssa_of b) _ = _ at setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  simp only [lift, bind_ok] at setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain rfl := Result.ok_injective setup
  exact ⟨rfl, rfl⟩

/-- `FnLift.lift_block` preserves `GoodE` given `EffsPushed`, `finFits`, that its own
scheduled row is `.Unreachable` at entry, and that every recorded entry handler stack
satisfies `RowsOk (PushedRow input.m)`. -/
theorem lift_block_goodE {input : LiftInput} {self after : FnLift} {b : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (heffs : EffsPushed input.m self)
    (finFits : after.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m self)
    (unreach : ∀ bid, self.ssa_of.val[b.val]? = some bid →
      ∃ row, self.blocks.val[bid.val]? = some row ∧ row.term = .Unreachable)
    (hrec : LiftHandlerOrigin.RecOk (PushedRow input.m) self)
    (run : FnLift.lift_block self input b = ok (core.result.Result.Ok (), after)) :
    GoodE input.m after := by
  obtain ⟨first, last, setup, walked, stop⟩ := LiftLiteral.block_start_emission run
  have hstOk : LiftHandlerOrigin.RowsOk (PushedRow input.m) first.1.hstack := by
    obtain ⟨_, _, setup'⟩ := setup
    change Std.bind (alloc.vec.Vec.index _ self.ssa_of b) _ = _ at setup'
    obtain ⟨_, _, setup'⟩ := (bind_eq_ok _ _ _).mp setup'
    simp only [lift, bind_ok] at setup'
    obtain ⟨_, _, setup'⟩ := (bind_eq_ok _ _ _).mp setup'
    obtain ⟨_, _, setup'⟩ := (bind_eq_ok _ _ _).mp setup'
    obtain ⟨_, _, setup'⟩ := (bind_eq_ok _ _ _).mp setup'
    obtain ⟨handlers, hhandlers, setup'⟩ := (bind_eq_ok _ _ _).mp setup'
    obtain ⟨hst, hclone, setup'⟩ := (bind_eq_ok _ _ _).mp setup'
    obtain ⟨_, _, setup'⟩ := (bind_eq_ok _ _ _).mp setup'
    obtain ⟨_, _, setup'⟩ := (bind_eq_ok _ _ _).mp setup'
    obtain ⟨_, _, setup'⟩ := (bind_eq_ok _ _ _).mp setup'
    obtain rfl := Result.ok_injective setup'
    cases handlers with
    | none =>
      dsimp only at hclone
      obtain rfl := Result.ok_injective hclone
      intro row hmem
      change row ∈ ([] : List (U32 × U32 × Bool)) at hmem
      cases hmem
    | some st =>
      have hclone' : alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32 × Bool)) st = ok hst := hclone
      obtain ⟨copy, runC, eqC⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (Slice.clone_spec (s := st.slice) (clone := (BuiltinClone (U32 × U32 × Bool)).clone) (fun _ _ => rfl))
      have hcopy : copy = st.slice := eqC.symm
      have heqC : alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32 × Bool)) st = ok st := by
        change (do let s ← Slice.clone (BuiltinClone (U32 × U32 × Bool)).clone st.slice; ok { slice := s }) = ok st
        rw [runC, bind_ok, hcopy]
      have hval : hst.val = st.val := congrArg alloc.vec.Vec.val (Result.ok_injective (hclone'.symm.trans heqC))
      obtain ⟨ins, hstEq⟩ := vidx_ok _ _ _ hhandlers
      have hrecorded : self.entry_state.val[b.val]? = some (some st) := by
        simpa only [hstEq] using List.getElem?_eq_getElem ins
      intro row hmem
      exact hrec b.val st hrecorded row (by rwa [← hval])
  have hgFirst := block_start_goodE setup hg unreach hstOk
  have hstFirst := block_start_effect_pair setup
  have hlastFits : last.1.blocks.val.length < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (LiftEmissionGrowth.block_finish_grows stop).rows.length_le finFits
  have hgLast := emission_steps_goodE code walked (effsPushed_of_table hstFirst.1 hstFirst.2 heffs)
    hlastFits hgFirst
  unfold FnLift.lift_block_loop2.body at stop
  obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
  split at stop
  · dsimp only at stop
    split at stop
    · obtain ⟨⟨r, s'⟩, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨cf, cfRun, stop⟩ := (bind_eq_ok _ _ _).mp stop
      cases r with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        cases Result.ok_injective stop
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨r1, h1, stop⟩ := (bind_eq_ok _ _ _).mp stop
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at h1
        cases h1
        cases (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective stop))).1
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective stop))
      exact hgLast
  · exact block_loop2_tail_goodE hgLast stop

end BeamcProofs.Top.NarrowTryClosure
