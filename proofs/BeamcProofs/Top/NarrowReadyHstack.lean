import BeamcProofs.Sim.BeamToSsa.LiftF0Split
import BeamcProofs.Top.NarrowLiterals
import BeamcProofs.Frontend.LabelsUnique
import BeamcProofs.Frontend.DecodeShapes
import BeamcProofs.Frontend.DecodeShapeKinds

/-!
# Empty initial `hstack` and nonzero `try` handler labels (`NarrowReadyHstack`)

Provides two tiny preconditions of `NarrowHandlerClose.handlerEdgesOk_of_linked` directly from
`LiftFunction.Prepared`, `check_narrow`, and `decode_module`:
1. `prepared_hstack_empty`: none of the analysis passes (`split_blocks` .. `liveness`) touch
   `FnLift.hstack`, so `ready.hstack.val = []`.
2. `try_label_nonzero_of_narrow`: every `try` (`104`) handler label pushed in a decoded module
   accepted by `check_narrow` is nonzero.
-/

namespace BeamcProofs.Top.NarrowReadyHstack

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa

private theorem propagate_hstack {self after : FnLift} {input : LiftInput}
    {work work' : alloc.vec.Vec U32} {b : Usize}
    {st : alloc.vec.Vec (U32 × U32 × Bool)} {atIdx : Usize}
    {r : core.result.Result Unit beamc_core.CompileError}
    (run : FnLift.propagate self input work b st atIdx = ok (r, after, work')) :
    after.hstack = self.hstack := by
  unfold FnLift.propagate at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  | some old =>
    obtain ⟨ne, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
      rfl
    · obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
      rfl

private theorem propagate_edges_hstack {self after : FnLift} {input : LiftInput}
    {work work' : alloc.vec.Vec U32} {edges : Slice U32}
    {st : alloc.vec.Vec (U32 × U32 × Bool)} {atIdx : Usize}
    {r : core.result.Result Unit beamc_core.CompileError}
    (run : FnLift.propagate_edges self input work edges st atIdx = ok (r, after, work')) :
    after.hstack = self.hstack := by
  unfold FnLift.propagate_edges FnLift.propagate_edges_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun c : FnLift × alloc.vec.Vec U32 × Usize => c.1.hstack = self.hstack)
    (fun out => out.2.1.hstack = self.hstack) ?_ ?_ _ _ rfl run
  · rintro ⟨cur, w, k⟩ ⟨cur1, w1, k1⟩ hcur step
    unfold FnLift.propagate_edges_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r0, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, hcf, step⟩ := (bind_eq_ok _ _ _).mp step
      cases cf with
      | Continue val =>
        obtain ⟨⟨r1, cur', w'⟩, hprop, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨cf1, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases cf1 with
        | Continue _ =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          have hcont := ControlFlow.cont.inj (Result.ok_injective step)
          obtain ⟨rfl, _, _⟩ := Prod.mk.inj hcont
          exact (propagate_hstack hprop).trans hcur
        | Break _ =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      | Break _ =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨cur, w, k⟩ out hcur step
    unfold FnLift.propagate_edges_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r0, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases cf with
      | Continue val =>
        obtain ⟨⟨r1, cur', w'⟩, hprop, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨cf1, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases cf1 with
        | Continue _ =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        | Break _ =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          exact (propagate_hstack hprop).trans hcur
      | Break _ =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact hcur
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact hcur

private theorem handler_instruction_hstack {self after : FnLift} {input : LiftInput}
    {work work' : alloc.vec.Vec U32}
    {st st' : alloc.vec.Vec (U32 × U32 × Bool)} {i : Usize}
    {r : core.result.Result Bool beamc_core.CompileError}
    (run : FnLift.handler_instruction self input work st i = ok (r, after, work', st')) :
    after.hstack = self.hstack := by
  unfold FnLift.handler_instruction at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨b, st1⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [uncurry_apply_pair] at run
  cases b with
  | true =>
    obtain ⟨⟨r0, self1, work1⟩, hpe, run⟩ := (bind_eq_ok _ _ _).mp run
    have hs1 := propagate_edges_hstack hpe
    obtain ⟨cf, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Continue _ =>
      dsimp only at run
      cases he1 : e1.push with
      | none =>
        simp only [he1] at run
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact hs1
      | some t =>
        simp only [he1] at run
        obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨cf1, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases cf1 with
        | Continue val =>
          obtain ⟨⟨r2, self2, work2⟩, hprop, run⟩ := (bind_eq_ok _ _ _).mp run
          have hs2 := (propagate_hstack hprop).trans hs1
          obtain ⟨cf2, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases cf2 with
          | Continue _ =>
            obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
            exact hs2
          | Break _ =>
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
            exact hs2
        | Break _ =>
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
          exact hs1
    | Break _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact hs1
  | false =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl

private theorem handler_block_hstack {self after : FnLift} {input : LiftInput}
    {work work' : alloc.vec.Vec U32} {b : Usize}
    {r : core.result.Result Unit beamc_core.CompileError}
    (run : FnLift.handler_block self input work b = ok (r, after, work')) :
    after.hstack = self.hstack := by
  unfold FnLift.handler_block at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  | some s =>
    obtain ⟨st, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r0, self1, work1, st1⟩, hloop, run⟩ := (bind_eq_ok _ _ _).mp run
    have hs1 : self1.hstack = self.hstack := by
      unfold FnLift.handler_reaches_block_end FnLift.handler_reaches_block_end_loop at hloop
      refine BeamcProofs.Opt.Escape.loop_success _
        (fun c : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32 × Bool) × Usize =>
          c.1.hstack = self.hstack)
        (fun out => out.2.1.hstack = self.hstack) ?_ ?_ _ _ rfl hloop
      · rintro ⟨cur, w, st0, j⟩ ⟨cur1, w1, st2, j1⟩ hcur step
        unfold FnLift.handler_reaches_block_end_loop.body at step
        dsimp only at step
        split at step
        · cases Result.ok_injective step
        · obtain ⟨⟨r', cur', w', st'⟩, hhi, step⟩ := (bind_eq_ok _ _ _).mp step
          cases r' with
          | Ok bb =>
            cases bb with
            | true =>
              simp only [uncurry_apply_pair, ↓reduceIte] at step
              obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
              exact (handler_instruction_hstack hhi).trans hcur
            | false =>
              simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at step
              cases Result.ok_injective step
          | Err _ => cases Result.ok_injective step
      · rintro ⟨cur, w, st0, j⟩ out hcur step
        unfold FnLift.handler_reaches_block_end_loop.body at step
        dsimp only at step
        split at step
        · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          exact hcur
        · obtain ⟨⟨r', cur', w', st'⟩, hhi, step⟩ := (bind_eq_ok _ _ _).mp step
          cases r' with
          | Ok bb =>
            cases bb with
            | true =>
              simp only [uncurry_apply_pair, ↓reduceIte] at step
              obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              cases Result.ok_injective step
            | false =>
              simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at step
              obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
              exact (handler_instruction_hstack hhi).trans hcur
          | Err _ =>
            obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
            exact (handler_instruction_hstack hhi).trans hcur
    obtain ⟨cf, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Continue val =>
      cases val with
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨atIdx, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨r1, self2, work2⟩, hprop, run⟩ := (bind_eq_ok _ _ _).mp run
          have hs2 := (propagate_hstack hprop).trans hs1
          obtain ⟨cf1, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases cf1 with
          | Continue _ =>
            obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
            exact hs2
          | Break _ =>
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
            exact hs2
        · obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
          exact hs1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact hs1
    | Break _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact hs1

private theorem handler_analysis_hstack {self after : FnLift} {input : LiftInput}
    (run : FnLift.handler_analysis self input = ok (.Ok (), after)) :
    after.hstack = self.hstack := by
  unfold FnLift.handler_analysis at run
  obtain ⟨v, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, self1, work⟩, hprop1, run⟩ := (bind_eq_ok _ _ _).mp run
  have hs1 : self1.hstack = self.hstack := by
    have := propagate_hstack hprop1
    simpa using this
  obtain ⟨cf, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases cf with
  | Break res =>
    exact False.elim (by
      cases res with
      | Ok x => cases x
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run)
  | Continue _ =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf1 with
    | Break res =>
      exact False.elim (by
        cases res with
        | Ok x => cases x
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at run)
    | Continue val =>
      obtain ⟨⟨r2, self2, work1⟩, hprop2, run⟩ := (bind_eq_ok _ _ _).mp run
      have hs2 : self2.hstack = self.hstack := (propagate_hstack hprop2).trans hs1
      obtain ⟨cf2, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases cf2 with
      | Break res =>
        exact False.elim (by
          cases res with
          | Ok x => cases x
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at run)
      | Continue _ =>
        unfold FnLift.handler_analysis_loop at run
        exact BeamcProofs.Opt.Escape.loop_success _
          (fun c : FnLift × alloc.vec.Vec U32 × Usize => c.1.hstack = self.hstack)
          (fun out => out.2.hstack = self.hstack)
          (by
            rintro ⟨cur, w, wi⟩ ⟨cur1, w1, wi1⟩ hcur step
            dsimp only at step
            unfold FnLift.handler_analysis_loop.body at step
            dsimp only at step
            split at step
            · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨⟨r', cur', w'⟩, hhb, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨cf', _, step⟩ := (bind_eq_ok _ _ _).mp step
              cases cf' with
              | Continue _ =>
                obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
                exact (handler_block_hstack hhb).trans hcur
              | Break _ =>
                obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
                cases Result.ok_injective step
            · cases Result.ok_injective step)
          (by
            rintro ⟨cur, w, wi⟩ out hcur step
            dsimp only at step
            unfold FnLift.handler_analysis_loop.body at step
            dsimp only at step
            split at step
            · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨⟨r', cur', w'⟩, hhb, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨cf', _, step⟩ := (bind_eq_ok _ _ _).mp step
              cases cf' with
              | Continue _ => cases Result.ok_injective step
              | Break _ =>
                obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
                exact (handler_block_hstack hhb).trans hcur
            · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
              exact hcur)
          (self2, work1, 0#usize) (core.result.Result.Ok (), after) hs2 run

private theorem propagate_instruction_types_hstack {self after : FnLift} {input : LiftInput}
    {i : Usize} {unknown types types' : Slice U16}
    {entries entries' : Slice (Option (alloc.vec.Vec U16))}
    {work work' : alloc.vec.Vec Usize}
    {r : core.result.Result Bool beamc_core.CompileError}
    (run : FnLift.propagate_instruction_types self input i unknown types entries work =
      ok (r, after, types', entries', work')) :
    after.hstack = self.hstack := by
  unfold FnLift.propagate_instruction_types at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
  rfl

private theorem propagate_types_hstack {self after : FnLift} {input : LiftInput}
    {b : Usize} {unknown : Slice U16}
    {entries entries' : Slice (Option (alloc.vec.Vec U16))}
    {work work' : alloc.vec.Vec Usize}
    {r : core.result.Result Unit beamc_core.CompileError}
    (run : FnLift.propagate_types self input b unknown entries work =
      ok (r, after, entries', work')) :
    after.hstack = self.hstack := by
  unfold FnLift.propagate_types at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨types, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.propagate_types_loop at run
  exact BeamcProofs.Opt.Escape.loop_success _
    (fun c : FnLift × Slice (Option (alloc.vec.Vec U16)) × alloc.vec.Vec Usize ×
        alloc.vec.Vec U16 × Usize × Bool => c.1.hstack = self.hstack)
    (fun out => out.2.1.hstack = self.hstack)
    (by
      rintro ⟨cur, es, w, ts, j, ft⟩ ⟨cur1, es1, w1, ts1, j1, ft1⟩ hcur step
      unfold FnLift.propagate_types_loop.body at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · cases ft with
        | true =>
          simp only [↓reduceIte] at step
          obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, cur', _, _, _⟩, hpit, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨cf, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases cf with
          | Continue _ =>
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
            exact (propagate_instruction_types_hstack hpit).trans hcur
          | Break _ =>
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at step
          cases Result.ok_injective step
      · cases ft with
        | true =>
          simp only [↓reduceIte] at step
          obtain ⟨i2, _, step⟩ := (bind_eq_ok _ _ _).mp step
          split at step
          · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
          · cases Result.ok_injective step
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at step
          cases Result.ok_injective step)
    (by
      rintro ⟨cur, es, w, ts, j, ft⟩ out hcur step
      unfold FnLift.propagate_types_loop.body at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · cases ft with
        | true =>
          simp only [↓reduceIte] at step
          obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, cur', _, _, _⟩, hpit, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨cf, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases cf with
          | Continue _ =>
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
          | Break _ =>
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
            exact (propagate_instruction_types_hstack hpit).trans hcur
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          exact hcur
      · cases ft with
        | true =>
          simp only [↓reduceIte] at step
          obtain ⟨i2, _, step⟩ := (bind_eq_ok _ _ _).mp step
          split at step
          · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
            exact hcur
          · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
            exact hcur
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          exact hcur)
    (self, entries, work, types, i, true) (r, after, entries', work') rfl run

private theorem prune_hstack {self after : FnLift} {input : LiftInput}
    (run : FnLift.prune_guard_failures self input = ok (.Ok (), after)) :
    after.hstack = self.hstack := by
  unfold FnLift.prune_guard_failures at run
  obtain ⟨found, searched, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨g, rfl⟩ := LiftEmissionGrowth.Worker.prune_search self 0#usize _ searched
  simp only [uncurry_apply_pair] at run
  by_cases hg : g = alloc.vec.Vec.len self.effs
  · simp only [hg, ↓reduceIte] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl
  · simp only [hg, ↓reduceIte, lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨label, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases label with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      rfl
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      unfold FnLift.prune_guard_failures_loop1 at run
      exact LiftEmissionGrowth.post_loop
        (invariant := fun c : FnLift × alloc.vec.Vec (Option (alloc.vec.Vec U16)) ×
            alloc.vec.Vec Usize × Usize => c.1.hstack = self.hstack)
        (property := fun out => out.2.hstack = self.hstack)
        rfl
        (by
          rintro ⟨cur, es, w, wi⟩ hcur step stepped
          dsimp only at stepped
          unfold FnLift.prune_guard_failures_loop1.body at stepped
          dsimp only at stepped
          split at stepped
          · simp only [lift, bind_ok] at stepped
            obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
            obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
            obtain ⟨⟨r', next, _, _⟩, hpt, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
            have hn := (propagate_types_hstack hpt).trans hcur
            cases r' with
            | Ok _ =>
              simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at stepped
              obtain rfl := Result.ok_injective stepped; exact hn
            | Err _ =>
              simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at stepped
              obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
              obtain rfl := Result.ok_injective stepped; exact hn
          · obtain ⟨fields, pruned, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
            obtain ⟨_, rfl⟩ := LiftEmissionGrowth.Worker.prune_edges cur 0#usize _ pruned
            simp only [uncurry_apply_pair] at stepped
            obtain rfl := Result.ok_injective stepped; exact hcur)
        _ run

/-- Every `Prepared` state has an empty `hstack`: none of the analysis passes modify `hstack`. -/
theorem prepared_hstack_empty {input : LiftInput} {info : ssa.program.FuncInfo} {ready : FnLift}
    (prepared : LiftFunction.Prepared input info ready) :
    ready.hstack.val = [] := by
  obtain ⟨labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, effectRun,
    pruneRun, handlerRun, liveRun⟩ := prepared
  have h1 : split.hstack = (LiftFunction.initialState input info labels).hstack := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, splitRun⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective splitRun)
    rfl
  have h2 : layout.hstack = split.hstack := by
    have shape := LiftEmissionGrowth.Worker.compute_layout_shape split input _ layoutRun
    rw [shape]
  have h3 : effects.hstack = layout.hstack := by
    unfold FnLift.compute_effects at effectRun
    obtain ⟨⟨_, _⟩, _, effectRun⟩ := (bind_eq_ok _ _ _).mp effectRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective effectRun)
    rfl
  have h4 : pruned.hstack = effects.hstack := prune_hstack pruneRun
  have h5 : handlers.hstack = pruned.hstack := handler_analysis_hstack handlerRun
  have h6 : ready.hstack = handlers.hstack := by
    unfold FnLift.liveness at liveRun
    obtain ⟨_, _, liveRun⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, liveRun⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, liveRun⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, liveRun⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain rfl := Result.ok_injective liveRun
    rfl
  rw [h6, h5, h4, h3, h2, h1]
  rfl

/-- Every `try` (`104`) handler label pushed in a decoded module accepted by `check_narrow` is
nonzero (it targets an `OP_LABEL` instruction, which `check_labels_nonzero` guarantees is `≠ 0`). -/
theorem try_label_nonzero_of_narrow
    {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ()))
    {m : beam.BeamModule} (hm : m ∈ prog.modules.val)
    (decoded : ∃ bytes d, beam.decode_module bytes = ok (.Ok d) ∧ m.code = d.code ∧ m.label_count = d.label_count)
    {lab : U32} (pushed : LiftHandlerOrigin.Pushed m lab false) :
    lab ≠ 0#u32 := by
  by_contra hz
  subst hz
  obtain ⟨j0, tryIns, a, tryAt, tryOp, tryKind, aAt, labOf⟩ := pushed
  have is104 : tryIns.opcode = beam.opcodes.OP_TRY := by
    rcases tryOp with h | h
    · exact UScalar.eq_of_val_eq (by rw [h]; with_unfolding_all rfl)
    · rw [h] at tryKind; simp at tryKind
  obtain ⟨bytes, d, hdec, hcode, -⟩ := decoded
  obtain ⟨dv, hlabelsOk, hops⟩ := Frontend.decode_module_operands hdec
  obtain ⟨oi, hoi, _, hkinds⟩ :=
    Frontend.check_instr_operands_facts (hops tryIns (by rw [← hcode]; exact List.mem_of_getElem? tryAt))
  have opEq : UScalar.cast .U32 tryIns.opcode = 104#u32 := by
    apply UScalar.eq_of_val_eq; rw [is104]; with_unfolding_all rfl
  rw [opEq] at hoi
  set_option maxRecDepth 4096 in
  have hoi' : beam.opcodes.op_info 104#u32 = ok (some
      { «name» := toStr "try", arity := 2#u8, spec := toStr "YL", obsolete := false }) := by
    rw [beam.opcodes.op_info, ite_eq_right (by scalar_tac),
      ite_eq_right (by rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac)]
    change Aeneas.Std.bind (ok (UScalar.cast .Usize 104#u32)) _ = _
    rw [bind_ok]
    rw [show UScalar.cast .Usize 104#u32 = 104#usize from UScalar.eq_of_val_eq (by simp)]
    have hread : Array.index_usize beam.opcodes.OPCODES 104#usize =
        ok { «name» := toStr "try", arity := 2#u8, spec := toStr "YL", obsolete := false } := by
      unfold beam.opcodes.OPCODES; rfl
    rw [hread, bind_ok]
  have hoiEq : oi = { «name» := toStr "try", arity := 2#u8, spec := toStr "YL", obsolete := false } := by
    have := Result.ok_injective (hoi.symm.trans hoi')
    exact Option.some.inj this
  have hlen : 1 < oi.spec.val.length := by rw [hoiEq]; with_unfolding_all decide
  obtain ⟨ha, hkind⟩ := hkinds 1 hlen
  have hbyte : oi.spec.val[1]'hlen = 76#u8 := by
    have hs : oi.spec.val = (toStr "YL" : Str).val := by rw [hoiEq]
    have h1 : (toStr "YL" : Str).val[1]? = some 76#u8 := by with_unfolding_all decide
    have hlen' : 1 < (toStr "YL" : Str).val.length := by rw [← hs]; exact hlen
    rw [List.getElem?_eq_getElem hlen'] at h1
    have h2 : (toStr "YL" : Str).val[1]'hlen' = 76#u8 := Option.some.inj h1
    simpa [hs] using h2
  have haEq : (alloc.vec.Vec.deref tryIns.args).val[1]'ha = a := by
    have ha' : 1 < tryIns.args.val.length := by simpa [Frontend.deref_val'] using ha
    have h1 : tryIns.args.val[1]'ha' = a :=
      Option.some.inj ((List.getElem?_eq_getElem ha').symm.trans aAt)
    simpa [Frontend.deref_val'] using h1
  rw [haEq] at hkind
  obtain ⟨l, rfl⟩ := Frontend.kind_label (m := d) (by
    rw [show tryIns.opcode = 104#u16 from by rw [is104]; with_unfolding_all rfl] at hkind
    simpa [hbyte] using hkind)
  simp [BeamcCore.Lift.ssa.lift.label_of] at labOf
  subst labOf
  have labMem : .Label 0#u32 ∈ tryIns.args.val := List.mem_of_getElem? aAt
  obtain ⟨k', _, labIns', _, w, atK', labOp', labArg', wVal, _, _, _, _⟩ :=
    NarrowLiterals.tryLabelCase_of_narrow narrow m hm tryIns (List.mem_of_getElem? tryAt)
      is104 0#u32 labMem
  exact Frontend.check_labels_nonzero hlabelsOk k' 0
    ⟨labIns', by rw [← hcode]; exact atK', labOp', w, by rw [labArg']; rfl, wVal⟩ rfl

end BeamcProofs.Top.NarrowReadyHstack
