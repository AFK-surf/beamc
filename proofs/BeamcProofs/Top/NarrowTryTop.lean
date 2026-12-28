import BeamcProofs.Top.NarrowTryFinal
import BeamcProofs.Top.NarrowTryEdgesOk
import BeamcProofs.Top.NarrowTryLabelRow
import BeamcProofs.Top.NarrowHandlerEdge

/-!
# Top-level `PendingTryEdgeOk` and `HandlerEdgesOk` closure (`NarrowTryTop`)

Closes the initial `lift_all` preamble (`allocateEntryBlock`, `lift_all_loop0`,
`installEntryParams`, `entrySchedule`, `EntryJump`), invokes
`NarrowTryFinal.function_emission_goodE` to obtain `PendingTryEdgeOk input.m emitted`, and
prepares `handlerEdgesOk_of_run` for `BeamcProofs.Top.General`.
-/

namespace BeamcProofs.Top.NarrowTryTop

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin (PushedRow RecOk)
open BeamcProofs.Top.NarrowHandlerEdge (IsTryEdgeInstr)
open BeamcProofs.Top.NarrowRawTryEdges (GoodE PendingTryEdgeOk)
open BeamcProofs.Top.NarrowTryAll (EffsPushed)
open BeamcProofs.Top.NarrowTryEdgesWalk (terminate_goodE)
open BeamcProofs.Top.NarrowTryFinal (ScheduledUnreach DistinctSsaOf function_emission_goodE)

/-- A state whose blocks contain no `try`-edge instructions and whose cursor is empty (with empty
handler stack) trivially satisfies `GoodE`. -/
theorem goodE_of_no_try_edges {m : beam.BeamModule} {s : FnLift}
    (noTry : ∀ (k : Nat) (blk : ssa.SsaBlock), s.blocks.val[k]? = some blk →
      ∀ ins ∈ blk.instrs.val, ¬ IsTryEdgeInstr ins)
    (curNone : s.cur = none)
    (stkEmpty : s.hstack.val = []) :
    GoodE m s := by
  refine ⟨?_, ?_, ?_⟩
  · intro k blk atK ins hins _ htry _
    exact absurd htry (noTry k blk atK ins hins)
  · intro c hc; rw [curNone] at hc; cases hc
  · intro r hr; rw [stkEmpty] at hr; cases hr

/-- Every block created in `allocateEntryBlock .. entrySchedule` has `instrs = []` and
`term = .Unreachable`. -/
private def AllBlank (rows : List ssa.SsaBlock) : Prop :=
  ∀ (k : Nat) (blk : ssa.SsaBlock), rows[k]? = some blk →
    blk.instrs.val = [] ∧ blk.term = ssa.SsaTerm.Unreachable

/-- `EffsPushed` depends only on `LiftLiteral.HandlerEffects`. -/
private theorem effsPushed_of_handlerEffects {m : beam.BeamModule} {s t : FnLift}
    (same : LiftLiteral.HandlerEffects s = LiftLiteral.HandlerEffects t)
    (ht : EffsPushed m t) : EffsPushed m s := by
  intro idx e p read hpush
  obtain ⟨prior, readPrior, pushEq, _, _⟩ := LiftLiteral.handler_effect_read_before same read
  exact ht idx prior p readPrior (pushEq.trans hpush)

/-- `entrySchedule` (`lift_all_loop1`) preserves `AllBlank`, `entry_state`, `hstack`, and
`blocks.length < 2^32 → ∀ b id, ssa_of[b]? = some id → id ≠ NONE → 1 ≤ id.val`. -/
private theorem entrySchedule_invs {before scheduled : FnLift} {nb : Usize} {total : U32}
    (hblank0 : AllBlank before.blocks.val)
    (hlen0 : 1 ≤ before.blocks.val.length)
    (hssa0 : ∀ (b : Nat) (id : U32), before.ssa_of.val[b]? = some id →
      id = BeamcCore.Lift.ssa.program.NONE)
    (hrun : LiftLiteral.entrySchedule before nb total 0#usize =
      ok (LiftLiteral.entryScheduleFields scheduled)) :
    AllBlank scheduled.blocks.val ∧
    scheduled.entry_state = before.entry_state ∧
    scheduled.hstack = before.hstack ∧
    (scheduled.blocks.val.length < 2 ^ 32 →
      ∀ (b : Nat) (id : U32), scheduled.ssa_of.val[b]? = some id →
        id ≠ BeamcCore.Lift.ssa.program.NONE → 1 ≤ id.val) := by
  unfold LiftLiteral.entrySchedule FnLift.lift_all_loop1 at hrun
  refine LiftEmissionGrowth.post_loop
    (body := fun c => FnLift.lift_all_loop1.body nb total c.1 c.2.1 c.2.2.1 c.2.2.2.1
      c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (invariant := fun c =>
      AllBlank c.2.2.2.2.2.2.2.2.2.2.1.val ∧
      1 ≤ c.2.2.2.2.2.2.2.2.2.2.1.val.length ∧
      c.2.2.2.2.2.2.2.2.1 = before.entry_state ∧
      c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = before.hstack ∧
      (c.2.2.2.2.2.2.2.2.2.2.1.val.length < 2 ^ 32 →
        ∀ (b : Nat) (id : U32), c.2.2.2.2.2.2.2.2.2.2.2.2.1.val[b]? = some id →
          id ≠ BeamcCore.Lift.ssa.program.NONE → 1 ≤ id.val))
    (property := fun out =>
      AllBlank out.2.2.2.2.2.2.2.2.2.2.1.val ∧
      out.2.2.2.2.2.2.2.2.1 = before.entry_state ∧
      out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = before.hstack ∧
      (out.2.2.2.2.2.2.2.2.2.2.1.val.length < 2 ^ 32 →
        ∀ (b : Nat) (id : U32), out.2.2.2.2.2.2.2.2.2.2.2.2.1.val[b]? = some id →
          id ≠ BeamcCore.Lift.ssa.program.NONE → 1 ≤ id.val))
    ⟨hblank0, hlen0, rfl, rfl, fun _ b id h hn => absurd (hssa0 b id h) hn⟩ ?_ _ hrun
  intro c ⟨hblank, hlen, hent, hhst, hge1⟩ out step
  unfold FnLift.lift_all_loop1.body at step
  split at step
  · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    dsimp only at step
    split at step
    · obtain ⟨⟨id, s1⟩, nbRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, backSsa⟩, idxSsa, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨insSsa, _, rfl⟩ := vidx_mut_ok _ _ _ _ idxSsa
      obtain ⟨⟨s2, _, _⟩, lpRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨sb, _⟩, opened, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := Result.ok_injective step
      have hnb : s1.blocks.val = c.2.2.2.2.2.2.2.2.2.2.1.val ++
          [{ id := id, params := alloc.vec.Vec.new ssa.ValId,
             instrs := alloc.vec.Vec.new ssa.SsaInstr,
             term := ssa.SsaTerm.Unreachable }] ∧
          id.val = c.2.2.2.2.2.2.2.2.2.2.1.val.length % 2 ^ 32 ∧
          s1.ssa_of = c.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
          s1.entry_state = c.2.2.2.2.2.2.2.2.1 ∧
          s1.hstack = c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
        unfold FnLift.new_block at nbRun
        simp only [lift, bind_ok] at nbRun
        obtain ⟨eb, pushed, nbRun⟩ := (bind_eq_ok _ _ _).mp nbRun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective nbRun)
        refine ⟨by simpa using BeamcProofs.Ssa.push_ok _ _ _ pushed, ?_, rfl, rfl, rfl⟩
        rw [UScalar.cast_val_eq]; rfl
      have hs2 : s2.blocks = s1.blocks ∧
          s2.ssa_of = c.2.2.2.2.2.2.2.2.2.2.2.2.1.set c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 id ∧
          s2.entry_state = s1.entry_state ∧
          s2.hstack = s1.hstack := by
        unfold FnLift.lift_all_loop1_loop0 at lpRun
        refine LiftEmissionGrowth.post_loop
          (body := fun x => FnLift.lift_all_loop1_loop0.body total _ x.1 x.2.1 x.2.2.1 x.2.2.2)
          (invariant := fun x => x.1.blocks = s1.blocks ∧
            x.1.ssa_of = c.2.2.2.2.2.2.2.2.2.2.2.2.1.set c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 id ∧
            x.1.entry_state = s1.entry_state ∧
            x.1.hstack = s1.hstack)
          (property := fun o => o.1.blocks = s1.blocks ∧
            o.1.ssa_of = c.2.2.2.2.2.2.2.2.2.2.2.2.1.set c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 id ∧
            o.1.entry_state = s1.entry_state ∧
            o.1.hstack = s1.hstack)
          ⟨rfl, by simp [hnb.2.2.1], rfl, rfl⟩ ?_ _ lpRun
        rintro ⟨x0, x1, x2, x3⟩ hx out st'
        dsimp only at hx st'
        unfold FnLift.lift_all_loop1_loop0.body at st'
        split at st'
        · obtain ⟨_, _, st'⟩ := (bind_eq_ok _ _ _).mp st'
          obtain ⟨_, _, st'⟩ := (bind_eq_ok _ _ _).mp st'
          obtain ⟨⟨self1, _, _⟩, hbranch, st'⟩ := (bind_eq_ok _ _ _).mp st'
          obtain ⟨_, _, st'⟩ := (bind_eq_ok _ _ _).mp st'
          obtain rfl := Result.ok_injective st'
          change self1.blocks = s1.blocks ∧
            self1.ssa_of = c.2.2.2.2.2.2.2.2.2.2.2.2.1.set c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 id ∧
            self1.entry_state = s1.entry_state ∧
            self1.hstack = s1.hstack
          split at hbranch
          · obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
            obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
            obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
            obtain ⟨⟨_, y⟩, nv, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
            obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
            obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Result.ok_injective hbranch)
            unfold FnLift.new_val at nv
            obtain ⟨_, _, nv⟩ := (bind_eq_ok _ _ _).mp nv
            obtain ⟨_, _, nv⟩ := (bind_eq_ok _ _ _).mp nv
            simp only [lift, bind_ok] at nv
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective nv)
            exact hx
          · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Result.ok_injective hbranch); exact hx
        · obtain rfl := Result.ok_injective st'; exact hx
      have hblank1 : AllBlank s1.blocks.val := by
        intro k blk atK
        rw [hnb.1] at atK
        by_cases hlt : k < c.2.2.2.2.2.2.2.2.2.2.1.val.length
        · rw [List.getElem?_append_left hlt] at atK
          exact hblank k blk atK
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at atK
          cases hdiff : k - c.2.2.2.2.2.2.2.2.2.2.1.val.length with
          | zero =>
            rw [hdiff, List.getElem?_cons_zero] at atK
            obtain rfl := Option.some.inj atK
            exact ⟨rfl, rfl⟩
          | succ n => simp [hdiff] at atK
      have hblank2 : AllBlank s2.blocks.val := by rw [hs2.1]; exact hblank1
      obtain ⟨ins, sbEq, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      have sbAt := (List.getElem?_eq_getElem ins).trans (congrArg some sbEq.symm)
      refine ⟨?_, ?_, hs2.2.2.1.trans (hnb.2.2.2.1.trans hent),
        hs2.2.2.2.trans (hnb.2.2.2.2.trans hhst), ?_⟩
      · intro k blk atK
        rw [alloc.vec.Vec.set_val_eq] at atK
        have hset : ∀ (rows : List ssa.SsaBlock) (j : Nat) (x : ssa.SsaBlock),
            AllBlank rows → x.instrs.val = [] ∧ x.term = ssa.SsaTerm.Unreachable →
            AllBlank (rows.set j x) := by
          intro rows j x hrows hx k' blk' h'
          by_cases hk' : k' = j
          · subst hk'
            by_cases hlt : k' < rows.length
            · rw [List.getElem?_set_self hlt] at h'
              obtain rfl := Option.some.inj h'; exact hx
            · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hlt)] at h'
              exact hrows k' blk' h'
          · rw [List.getElem?_set_ne (Ne.symm hk')] at h'
            exact hrows k' blk' h'
        refine hset _ _ _ hblank2 ?_ k blk atK
        exact hblank2 _ sb sbAt
      · rw [alloc.vec.Vec.set_val_eq, List.length_set, hs2.1, hnb.1, List.length_append]
        omega
      · intro hfit b0 id0 h0 hn0
        rw [alloc.vec.Vec.set_val_eq, List.length_set, hs2.1, hnb.1, List.length_append] at hfit
        have hfit0 : c.2.2.2.2.2.2.2.2.2.2.1.val.length < 2 ^ 32 := by simp at hfit; omega
        rw [hs2.2.1, alloc.vec.Vec.set_val_eq] at h0
        by_cases hb0 : b0 = c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val
        · rw [hb0, List.getElem?_set_self (by rw [← hnb.2.2.1]; exact insSsa)] at h0
          obtain rfl := Option.some.inj h0
          rw [hnb.2.1, Nat.mod_eq_of_lt hfit0]; exact hlen
        · rw [List.getElem?_set_ne (Ne.symm hb0)] at h0
          exact hge1 hfit0 b0 id0 h0 hn0
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := Result.ok_injective step
      exact ⟨hblank, hlen, hent, hhst, hge1⟩
  · obtain rfl := Result.ok_injective step
    exact ⟨hblank, hent, hhst, hge1⟩

/-- Every function emitted by `FnLift.lift_all` satisfies `PendingTryEdgeOk input.m emitted`. -/
theorem emitted_pending_of_lift_all {ready emitted : FnLift} {input : LiftInput}
    (blocksEmpty : ready.blocks.val = [])
    (ssaNone : ∀ (b : Nat) (id : U32), ready.ssa_of.val[b]? = some id →
      id = BeamcCore.Lift.ssa.program.NONE)
    (stkEmpty : ready.hstack.val = [])
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (heffs : EffsPushed input.m ready)
    (hrec : RecOk (PushedRow input.m) ready)
    (finFits : emitted.blocks.val.length < 2 ^ 32)
    (run : FnLift.lift_all ready input = ok (core.result.Result.Ok (), emitted)) :
    PendingTryEdgeOk input.m emitted := by
  obtain ⟨start, entry, initialized, params, args, before, scheduled, total,
    allocated, arguments, installed, planned, jump, hStartEff, walk⟩ :=
    LiftLiteral.lift_all_start_run run
  -- Entry block is blank at index 0.
  have entryShape : initialized.blocks.val =
      [{ id := entry, params := alloc.vec.Vec.new ssa.ValId,
         instrs := alloc.vec.Vec.new ssa.SsaInstr,
         term := ssa.SsaTerm.Unreachable }] ∧
      entry.val = 0 ∧
      initialized.ssa_of = ready.ssa_of ∧
      initialized.entry_state = ready.entry_state ∧
      initialized.hstack = ready.hstack := by
    unfold LiftLiteral.allocateEntryBlock at allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    unfold FnLift.new_block at allocated
    simp only [lift, bind_ok] at allocated
    obtain ⟨eb, pushed, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective allocated)
    refine ⟨by simpa [blocksEmpty] using BeamcProofs.Ssa.push_ok _ _ _ pushed, ?_, rfl, rfl, rfl⟩
    simp [blocksEmpty, UScalar.cast_val_eq]
  have paramsFrame : params.blocks = initialized.blocks ∧
      params.ssa_of = initialized.ssa_of ∧
      params.entry_state = initialized.entry_state ∧
      params.hstack = initialized.hstack := by
    unfold FnLift.lift_all_loop0 at arguments
    refine LiftEmissionGrowth.post_loop
      (body := fun (c : FnLift × alloc.vec.Vec ssa.ValId × U32) =>
        FnLift.lift_all_loop0.body c.1 c.2.1 c.2.2)
      (invariant := fun c =>
        c.1.blocks = initialized.blocks ∧ c.1.ssa_of = initialized.ssa_of ∧
        c.1.entry_state = initialized.entry_state ∧ c.1.hstack = initialized.hstack)
      (property := fun out => ∀ f n, out = LiftLiteral.entryParameters f n →
        f.blocks = initialized.blocks ∧ f.ssa_of = initialized.ssa_of ∧
        f.entry_state = initialized.entry_state ∧ f.hstack = initialized.hstack)
      ⟨rfl, rfl, rfl, rfl⟩ ?_ _ arguments params args rfl
    rintro ⟨c, n, i⟩ hc out step
    dsimp only at hc step
    unfold FnLift.lift_all_loop0.body at step
    split at step
    · obtain ⟨⟨_, a⟩, fresh, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := Result.ok_injective step
      unfold FnLift.new_val at fresh
      obtain ⟨_, _, fresh⟩ := (bind_eq_ok _ _ _).mp fresh
      obtain ⟨_, _, fresh⟩ := (bind_eq_ok _ _ _).mp fresh
      simp only [lift, bind_ok] at fresh
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fresh)
      exact hc
    · obtain rfl := Result.ok_injective step
      intro f n' eq
      simp only [LiftLiteral.entryParameters, Prod.mk.injEq] at eq
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, entEq, -, rowsEq, -, ssaEq, -, -, -, hstEq, -⟩ := eq
      exact ⟨rowsEq.symm.trans hc.1, ssaEq.symm.trans hc.2.1,
             entEq.symm.trans hc.2.2.1, hstEq.symm.trans hc.2.2.2⟩
  have beforeBlank : AllBlank before.blocks.val ∧
      before.blocks.val.length = 1 ∧
      (∀ (b : Nat) (id : U32), before.ssa_of.val[b]? = some id →
        id = BeamcCore.Lift.ssa.program.NONE) ∧
      before.entry_state = ready.entry_state ∧
      before.hstack = ready.hstack := by
    unfold LiftLiteral.installEntryParams at installed
    obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨⟨row, _⟩, opened, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨inside, rowEq, rfl⟩ := vidx_mut_ok _ _ _ _ opened
    obtain ⟨nums, hresize, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain rfl := Result.ok_injective installed
    have hrows : params.blocks.val = initialized.blocks.val := congrArg alloc.vec.Vec.val paramsFrame.1
    refine ⟨?_, ?_, ?_,
            paramsFrame.2.2.1.trans entryShape.2.2.2.1, paramsFrame.2.2.2.trans entryShape.2.2.2.2⟩
    · intro k blk atK
      rw [alloc.vec.Vec.set_val_eq] at atK
      by_cases heq : k = (UScalar.cast .Usize entry).val
      · rw [heq, List.getElem?_set_self inside] at atK
        obtain rfl := Option.some.inj atK
        have := (List.getElem?_eq_getElem inside).trans (congrArg some rowEq.symm)
        rw [hrows, entryShape.1] at this
        cases hk : (UScalar.cast .Usize entry).val with
        | zero => simp [hk] at this; subst this; exact ⟨rfl, rfl⟩
        | succ n => simp [hk] at this
      · rw [List.getElem?_set_ne (Ne.symm heq), hrows, entryShape.1] at atK
        cases k with
        | zero => simp at atK; subst atK; exact ⟨rfl, rfl⟩
        | succ n => simp at atK
    · rw [alloc.vec.Vec.set_val_eq, List.length_set, hrows, entryShape.1]; rfl
    · intro b id hbid
      obtain ⟨nums', hrun', hspec⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (alloc.vec.Vec.resize_spec core.clone.CloneU32 params.ssa_of
          (alloc.vec.Vec.len ready.bstart) BeamcCore.Lift.ssa.program.NONE rfl)
      have hres : nums = nums' := Result.ok_injective (hresize.symm.trans hrun')
      rw [hres, hspec] at hbid
      unfold List.resize at hbid
      split at hbid
      · by_cases hlt : b < (params.ssa_of.val.take (alloc.vec.Vec.len ready.bstart).val).length
        · rw [List.getElem?_append_left hlt, List.getElem?_take] at hbid
          split at hbid
          · rw [paramsFrame.2.1, entryShape.2.2.1] at hbid
            exact ssaNone b id hbid
          · cases hbid
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt), List.getElem?_replicate] at hbid
          split at hbid
          · exact (Option.some.inj hbid).symm
          · cases hbid
      · simp at hbid
  obtain ⟨schedBlank, schedEnt, schedHst, schedGe1⟩ :=
    entrySchedule_invs beforeBlank.1 (by omega) beforeBlank.2.2.1 planned
  have schedNums : LiftMixed.NumbersFitIn scheduled.blocks.val scheduled.ssa_of.val :=
    LiftStartParams.schedule_numbers
      (fun _ => ⟨fun id hid _ => by
          obtain ⟨b, hb⟩ := List.mem_iff_getElem?.mp hid
          exact absurd (beforeBlank.2.2.1 b id hb) (by assumption),
        fun i hi j hj _ hne => by
          have := beforeBlank.2.2.1 i _ (List.getElem?_eq_getElem hi)
          exact absurd ((List.getElem?_eq_getElem hi).trans (congrArg some this)) hne⟩) planned
  obtain ⟨blocks', regs', cur', _, target, args', started, _, _, finished⟩ := jump
  simp only [ssa.lift.start_entry, lift, bind_ok] at started
  obtain ⟨⟨_, _⟩, eopened, started⟩ := (bind_eq_ok _ _ _).mp started
  obtain ⟨einstrs, epushed, started⟩ := (bind_eq_ok _ _ _).mp started
  obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
  obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (Result.ok_injective started) |>.imp_right Prod.mk.inj
  unfold Slice.index_mut_usize at eopened
  obtain ⟨picked, read, eopened⟩ := (bind_eq_ok _ _ _).mp eopened
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eopened)
  obtain ⟨pickInside, pickEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
  have hEntry0 : (UScalar.cast .Usize entry).val = 0 := by
    rw [UScalar.cast_val_eq, entryShape.2.1]; rfl
  have pushedBlank :
      (∀ (k : Nat) (blk : ssa.SsaBlock), (scheduled.blocks.deref.set (UScalar.cast .Usize entry)
          { picked with instrs := einstrs }).val[k]? = some blk →
        ∀ ins ∈ blk.instrs.val, ¬ IsTryEdgeInstr ins) ∧
      (∀ (k : Nat) (blk : ssa.SsaBlock), (scheduled.blocks.deref.set (UScalar.cast .Usize entry)
          { picked with instrs := einstrs }).val[k]? = some blk →
        1 ≤ k → blk.instrs.val = [] ∧ blk.term = ssa.SsaTerm.Unreachable) := by
    refine ⟨?_, ?_⟩
    · intro k blk atK ins hins
      rw [Slice.set_val_eq, deref_val] at atK
      by_cases heq : k = (UScalar.cast .Usize entry).val
      · rw [heq, List.getElem?_set_self (by simpa [deref_val] using pickInside)] at atK
        obtain rfl := Option.some.inj atK
        rw [BeamcProofs.Ssa.push_ok _ _ _ epushed] at hins
        rcases List.mem_append.mp hins with old | single
        · have pickAt : scheduled.blocks.val[(UScalar.cast .Usize entry).val]? = some picked := by
            simpa only [deref_val, pickEq] using List.getElem?_eq_getElem pickInside
          rw [(schedBlank _ picked pickAt).1] at old; cases old
        · obtain rfl := List.mem_singleton.mp single
          intro htry; simp [IsTryEdgeInstr] at htry
      · rw [List.getElem?_set_ne (Ne.symm heq)] at atK
        rw [(schedBlank k blk atK).1] at hins; cases hins
    · intro k blk atK hge1
      rw [Slice.set_val_eq, deref_val] at atK
      have hne : k ≠ (UScalar.cast .Usize entry).val := by rw [hEntry0]; omega
      rw [List.getElem?_set_ne (Ne.symm hne)] at atK
      exact schedBlank k blk atK
  have hStartGood : GoodE input.m start := by
    have hPreGood : GoodE input.m
        (LiftLiteral.entryWithRegisters scheduled
          (scheduled.blocks.deref.set (UScalar.cast .Usize entry) { picked with instrs := einstrs })
          regs' (some entry)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro k blk atK ins hins _ htry _
        exact absurd htry (pushedBlank.1 k blk atK ins hins)
      · intro c hc
        have := Option.some.inj hc
        subst this
        have pickAt : scheduled.blocks.val[(UScalar.cast .Usize entry).val]? = some picked := by
          simpa only [deref_val, pickEq] using List.getElem?_eq_getElem pickInside
        refine ⟨{ picked with instrs := einstrs }, ?_, (schedBlank _ picked pickAt).2⟩
        change (scheduled.blocks.deref.set (UScalar.cast .Usize entry)
          { picked with instrs := einstrs }).val[entry.val]? = _
        have hlt : entry.val < scheduled.blocks.deref.val.length := by
          simpa [deref_val, UScalar.cast_val_eq, entryShape.2.1] using pickInside
        rw [Slice.set_val_eq, show (UScalar.cast .Usize entry).val = entry.val from
          by rw [UScalar.cast_val_eq, entryShape.2.1]; rfl, List.getElem?_set_self hlt]
      · intro r hr
        change r ∈ scheduled.hstack.val at hr
        rw [schedHst, beforeBlank.2.2.2.2, stkEmpty] at hr
        cases hr
    exact terminate_goodE _ (ssa.SsaTerm.Jump target args') hPreGood start finished
  have hStartFrame :
      start.entry_state = scheduled.entry_state ∧
      start.ssa_of = scheduled.ssa_of ∧
      (∀ k, 1 ≤ k → start.blocks.val[k]? = scheduled.blocks.val[k]?) := by
    unfold FnLift.terminate at finished
    simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at finished
    obtain ⟨⟨b', o'⟩, hterm, finished⟩ := (bind_eq_ok _ _ _).mp finished
    obtain rfl := Result.ok_injective finished
    refine ⟨rfl, rfl, ?_⟩
    intro k hk
    have hcurSome : (LiftLiteral.entryWithRegisters scheduled
        (scheduled.blocks.deref.set (UScalar.cast .Usize entry) { picked with instrs := einstrs })
        regs' (some entry)).cur = some entry := rfl
    have inside : entry.val < (scheduled.blocks.deref.set (UScalar.cast .Usize entry)
        { picked with instrs := einstrs }).val.length := by
      simpa [Slice.set_val_eq, deref_val, UScalar.cast_val_eq, entryShape.2.1] using pickInside
    obtain ⟨actual', done, rows⟩ :=
      BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec
        (scheduled.blocks.deref.set (UScalar.cast .Usize entry) { picked with instrs := einstrs })
        entry (ssa.SsaTerm.Jump target args') inside
    have htb : (b', o') = (actual', none) := Result.ok_injective (hterm.symm.trans done)
    have hne : k ≠ entry.val := by rw [entryShape.2.1]; omega
    have hne' : k ≠ (UScalar.cast .Usize entry).val := by rw [hEntry0]; omega
    change b'.val[k]? = scheduled.blocks.val[k]?
    rw [show b' = actual' from congrArg Prod.fst htb, rows, List.getElem?_set_ne (Ne.symm hne),
        Slice.set_val_eq, deref_val, List.getElem?_set_ne (Ne.symm hne')]
  have hStartEffs : EffsPushed input.m start :=
    effsPushed_of_handlerEffects hStartEff heffs
  have hStartRec : RecOk (PushedRow input.m) start := by
    intro k st hk
    unfold LiftHandlerAnalysis.Recorded at hk
    have hk' : ready.entry_state.val[k]? = some (some st) := by
      rw [hStartFrame.1, schedEnt, beforeBlank.2.2.2.1] at hk; exact hk
    exact hrec k st hk'
  have hSchedFits : scheduled.blocks.val.length < 2 ^ 32 := by
    have h1 : start.blocks.val.length ≤ emitted.blocks.val.length :=
      (LiftEmissionGrowth.function_steps_grow walk).2.2.length_le
    have h2 : start.blocks.val.length = scheduled.blocks.val.length := by
      unfold FnLift.terminate at finished
      simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at finished
      obtain ⟨⟨b', o'⟩, hterm, finished⟩ := (bind_eq_ok _ _ _).mp finished
      obtain rfl := Result.ok_injective finished
      have inside : entry.val < (scheduled.blocks.deref.set (UScalar.cast .Usize entry)
          { picked with instrs := einstrs }).val.length := by
        simpa [Slice.set_val_eq, deref_val, UScalar.cast_val_eq, entryShape.2.1] using pickInside
      obtain ⟨actual', done, rows⟩ :=
        BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec
          (scheduled.blocks.deref.set (UScalar.cast .Usize entry) { picked with instrs := einstrs })
          entry (ssa.SsaTerm.Jump target args') inside
      have htb := Result.ok_injective (hterm.symm.trans done)
      change b'.val.length = scheduled.blocks.val.length
      rw [show b' = actual' from congrArg Prod.fst htb, rows, List.length_set,
          Slice.set_val_eq, List.length_set, deref_val]
    exact Nat.lt_of_le_of_lt (h2.symm.trans_le h1) finFits
  have hNums := schedNums hSchedFits
  have hStartDist : DistinctSsaOf start := by
    intro b1 b2 id1 id2 hb h1 h2 hn1 _
    rw [hStartFrame.2.1] at h1 h2
    have hb1 : b1 < scheduled.ssa_of.val.length := (List.getElem?_eq_some_iff.mp h1).1
    have hb2 : b2 < scheduled.ssa_of.val.length := (List.getElem?_eq_some_iff.mp h2).1
    intro eq
    exact hb (hNums.2 b1 hb1 b2 hb2 (by rw [h1, h2, eq]) (by rw [h1]; exact fun h => hn1 (Option.some.inj h)))
  have hStartUnreach : ScheduledUnreach start 0 := by
    intro b id _ hid hne
    rw [hStartFrame.2.1] at hid
    have hhi : id.val < scheduled.blocks.val.length :=
      hNums.1 id (List.mem_of_getElem? hid) hne
    have hlo : 1 ≤ id.val := schedGe1 hSchedFits b id hid hne
    have hrow : start.blocks.val[id.val]? = some scheduled.blocks.val[id.val] := by
      rw [hStartFrame.2.2 id.val hlo, List.getElem?_eq_getElem hhi]
    exact ⟨scheduled.blocks.val[id.val], hrow, (schedBlank id.val _ (List.getElem?_eq_getElem hhi)).2⟩
  exact (function_emission_goodE code walk hStartEffs hStartRec hStartDist hStartUnreach finFits hStartGood).1

end BeamcProofs.Top.NarrowTryTop
