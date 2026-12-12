/-
L6: `lower_program` as one stage of the chain (`lowHop`) and its output in the `CoreToFullSsa`
domain (`lowLinks`).

`lower_program` lowers every function independently (`lower_function_with_atom`) and keeps the
program's other tables. This file unfolds that loop (`lower_program_functions`), shows that a successful
`lower_split_function` is the `CheckedLowering` record L2 / L3 / L5 are stated over
(`lower_split_function_checked`, with `sink_placement` and the L6b equation
`rebuildHeapChecks_eq`). The program-level stage and `lowLinks` follow.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Lowering
import BeamcProofs.Sim.SsaToMach.LowerRtResumable

namespace BeamcProofs.Sim.SsaToMach.LowerRtProgram

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.SsaToMach.StackMapCheck (try_branch_ok residual_not_ok)

/-- **The functions of a lowered program.** `lower_program` succeeds only if every function lowers
on its own, in order, with the program's `all` atom; the lowered program has one function per
input function. -/
theorem lower_program_functions {prog : ssa.SsaProgram} {target : Target} {mode : U64}
    {low : lower_rt.LowProgram} (run : lower_rt.lower_program_mode prog target mode = ok (.Ok low)) :
    ∃ all, lower_rt.program_all_atom_id prog = ok all ∧
      low.functions.val.length = prog.functions.val.length ∧
      ∀ i (h : i < low.functions.val.length) (hp : i < prog.functions.val.length),
        lower_rt.lower_function_with_atom_mode prog.functions.val[i] all mode = ok (.Ok low.functions.val[i]) := by
  unfold lower_rt.lower_program_mode lower_rt.lower_program_mode_loop at run
  obtain ⟨all, hall, run⟩ := (bind_eq_ok _ _ _).mp run
  refine ⟨all, hall, ?_⟩
  let I : alloc.vec.Vec lower_rt.LowFunction × Usize → Prop := fun p =>
    p.2.val = p.1.val.length ∧ p.1.val.length ≤ prog.functions.val.length ∧
      ∀ i (h : i < p.1.val.length) (hp : i < prog.functions.val.length),
        lower_rt.lower_function_with_atom_mode prog.functions.val[i] all mode = ok (.Ok p.1.val[i])
  let Q : core.result.Result lower_rt.LowProgram CompileError → Prop := fun r =>
    ∀ low', r = .Ok low' → low'.functions.val.length = prog.functions.val.length ∧
      ∀ i (h : i < low'.functions.val.length) (hp : i < prog.functions.val.length),
        lower_rt.lower_function_with_atom_mode prog.functions.val[i] all mode = ok (.Ok low'.functions.val[i])
  refine BeamcProofs.Opt.Escape.loop_success _ I Q ?_ ?_ _ _ ?_ run low rfl
  · rintro ⟨fs, k⟩ ⟨fs', k'⟩ ⟨hk, hlen, inv⟩ step
    simp only at hk hlen inv ⊢
    simp only [lower_rt.lower_program_mode_loop.body, lift, bind_ok] at step
    split at step
    · rename_i lt
      obtain ⟨sf, hsf, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsf
      have hlt' : k.val < prog.functions.val.length := by simpa using hlt
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · obtain ⟨r, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨cf, hcf, step⟩ := (bind_eq_ok _ _ _).mp step
        rcases try_branch_ok hcf with ⟨one, rfl, rfl⟩ | ⟨_, _, rfl⟩
        · obtain ⟨fs1, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := ControlFlow.cont.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have val := BeamcProofs.Ssa.push_ok _ _ _ pushed
          have hk1v : k1.val = k.val + 1 := BeamcProofs.Ssa.add1_ok _ _ hk1
          refine ⟨by rw [hk1v, val]; simp [hk], by rw [val]; simp; omega, ?_⟩
          intro i h hp
          rw [List.getElem_of_eq val h]
          rw [val] at h
          simp only [List.length_append, List.length_singleton] at h
          by_cases old : i < fs.val.length
          · rw [List.getElem_append_left old]; exact inv i old hp
          · have : i = fs.val.length := by omega
            subst this
            rw [List.getElem_concat_length rfl]
            have hkk : k.val = fs.val.length := hk
            simp only [← hkk]
            exact lowered
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
  · rintro ⟨fs, k⟩ r ⟨hk, hlen, inv⟩ step
    simp only at hk hlen inv ⊢
    simp only [lower_rt.lower_program_mode_loop.body, lift, bind_ok] at step
    split at step
    · obtain ⟨sf, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        intro low' h; cases h
      · obtain ⟨r, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨cf, hcf, step⟩ := (bind_eq_ok _ _ _).mp step
        rcases try_branch_ok hcf with ⟨one, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
        · obtain ⟨res, hres, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          intro low' h
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hres
          rw [← hres] at h
          cases h
    · rename_i ge
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro low' h
      cases h
      have hk' : k.val = fs.val.length := hk
      have : ¬ k.val < prog.functions.val.length := by simpa using ge
      exact ⟨by simp only; omega, fun i h hp => inv i h hp⟩
  · exact ⟨by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new],
      by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new],
      fun i h => by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at h⟩

/-! ## L6b: the heap-check stage of the model is the production one -/

/-- **L6b.** The model `rebuildHeapChecks` that L3 (`rebuilt_stage`) is stated over is the
extracted production `lower_rt::rebuild_heap_checks` that `lower_split_function` runs. -/
theorem rebuildHeapChecks_eq (f : ssa.SsaFunction) :
    LowerRtPlacement.rebuildHeapChecks f = lower_rt.rebuild_heap_checks f := by
  unfold LowerRtPlacement.rebuildHeapChecks lower_rt.rebuild_heap_checks
  rfl

/-! ## One function: the chain of SSA → SSA steps -/

/-- Production literal placement (`literal_placement::sink`) is the `LiteralPlacement` relation
the L5 stage is stated over: the identity on a small pool, the planner's moves otherwise. -/
theorem sink_placement {f g : ssa.SsaFunction}
    (run : lower_rt.literal_placement.sink f = ok g) : LowerRtPlacement.LiteralPlacement f g := by
  have run0 := run
  unfold lower_rt.literal_placement.sink at run
  obtain ⟨⟨moves, moved⟩, planned, run⟩ := (bind_eq_ok _ _ _).mp run
  have planned' := planned
  unfold lower_rt.literal_placement.plan at planned
  obtain ⟨large, hLarge, planned⟩ := (bind_eq_ok _ _ _).mp planned
  cases large
  · simp only [Bool.false_eq_true, ite_false] at planned
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective planned)
    have same : lower_rt.literal_placement.sink f = ok f := by
      unfold lower_rt.literal_placement.sink
      rw [planned']
      simp [lower_rt.literal_placement.apply_moves,
        show core.slice.Slice.is_empty (alloc.vec.Vec.new (Usize × Usize × U32 × U32)).deref =
          ok true by rfl]
    rw [same] at run0
    cases Result.ok_injective run0
    exact .small hLarge
  · exact .large hLarge ⟨moves, moved, planned', run⟩

/-- **The checks of `lower_split_function`.** A successful lowering of a (split) function is
an instance of the `CheckedLowering` record L2 / L3 / L5 are stated over, ending at the lowered
function's SSA: the four code-changing steps (L2 `insert_cycle_reductions`, L3
`rebuild_heap_checks`, L4 `elide_float_checks`, L5 `literal_placement::sink`) and the checks
between them. -/
theorem lower_split_function_checked {split : ssa.SsaFunction} {mode : U64} {low : lower_rt.LowFunction}
    (run : lower_rt.lower_split_function_mode split mode = ok (.Ok low)) :
    ∃ withReds rebuilt floated,
      LowerRtPlacement.CheckedLowering split withReds rebuilt floated low.ssa := by
  unfold lower_rt.lower_split_function_mode at run
  obtain ⟨r0, hShape, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases try_branch_ok hcf with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
  swap
  · exact absurd run residual_not_ok
  obtain ⟨withReds, hReds, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r1, hCycles, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases try_branch_ok hcf with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
  swap
  · exact absurd run residual_not_ok
  obtain ⟨r2, hRebuilt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases try_branch_ok hcf with ⟨rebuilt, rfl, rfl⟩ | ⟨_, _, rfl⟩
  swap
  · exact absurd run residual_not_ok
  obtain ⟨elide, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨floated, hFloated, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨place, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨withHeap, hSunk, run⟩ := (bind_eq_ok _ _ _).mp run
  have elided : floated = rebuilt ∨ lower_rt.elide_float_checks rebuilt = ok floated := by
    cases elide
    · simp only [Bool.false_eq_true, ↓reduceIte] at hFloated
      exact .inl (Result.ok_injective hFloated).symm
    · simp only [↓reduceIte] at hFloated
      exact .inr hFloated
  have sunk : LowerRtPlacement.LiteralPlacement floated withHeap := by
    cases place
    · simp only [Bool.false_eq_true, ↓reduceIte] at hSunk
      cases Result.ok_injective hSunk; exact .skipped
    · simp only [↓reduceIte] at hSunk
      exact sink_placement hSunk
  obtain ⟨r3, hCycles2, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases try_branch_ok hcf with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
  swap
  · exact absurd run residual_not_ok
  obtain ⟨lv, hLv, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨webs, hWebs, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r4, hHeap, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases try_branch_ok hcf with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
  swap
  · exact absurd run residual_not_ok
  have budget : LowerRtPlacement.verifyHeapChecks withHeap = ok (.Ok ()) := by
    rw [← LowerRtPlacement.verify_heap_checks_cached hLv]
    unfold lower_rt.bs_webs_lv at hWebs
    rw [hWebs, bind_ok, hHeap]
  have checks : LowerRtPlacement.CheckedLowering split withReds rebuilt floated withHeap :=
    { shaped := hShape, inserted := hReds, checkedReds := hCycles,
      rebuiltChecks := (rebuildHeapChecks_eq withReds).trans hRebuilt, elided := elided,
      sunk := sunk, checkedHeap := hCycles2, heapBudget := budget }
  refine ⟨withReds, rebuilt, floated, ?_⟩
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  have tail : ∀ {sps : alloc.vec.Vec lower_rt.Safepoint},
      (do
        let r5 ← lower_rt.stackmap_check.verify_lower_rt withHeap lv webs sps.deref
        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf5 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok ({ ssa := withHeap, safepoints := sps } : lower_rt.LowFunction))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            lower_rt.LowFunction (core.convert.FromSame CompileError) residual) = ok (.Ok low) →
      LowerRtPlacement.CheckedLowering split withReds rebuilt floated low.ssa := by
    intro sps run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    rcases try_branch_ok hcf with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
    swap
    · exact absurd run residual_not_ok
    have e := Result.ok_injective run
    simp only [core.result.Result.Ok.injEq] at e
    subst e
    exact checks
  split at run
  · obtain ⟨sps, _, run⟩ := (bind_eq_ok _ _ _).mp run
    exact tail run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨sps, _, run⟩ := (bind_eq_ok _ _ _).mp run
      exact tail run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run

end BeamcProofs.Sim.SsaToMach.LowerRtProgram
