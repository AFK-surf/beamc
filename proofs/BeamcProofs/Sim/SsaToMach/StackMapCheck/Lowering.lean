/-
Every function lowered by the extracted `lower_rt::lower_split_function_mode` (hence every function
of `lower_program_mode`, in every build mode) carries a sound safepoint table: it runs
`verify_lower_rt` on its own output with the production liveness and match-context webs.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Sound

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok)

theorem try_branch_ok {T E : Type} {r : core.result.Result T E}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ v, r = .Ok v ∧ cf = .Continue v) ∨ (∃ e, r = .Err e ∧ cf = .Break (.Err e)) := by
  cases r with
  | Ok v =>
    left
    refine ⟨v, rfl, ?_⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact (Result.ok_injective h).symm
  | Err e =>
    right
    refine ⟨e, rfl, ?_⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact (Result.ok_injective h).symm

theorem residual_not_ok {T E : Type} {res : core.result.Result Never E} {x : T} :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) res ≠ ok (.Ok x) := by
  cases res with
  | Ok n => cases n
  | Err e =>
    intro h
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨v, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h

/-- The safepoints of a function lowered by `lower_split_function_mode` are sound for the
liveness and webs that `mach` recomputes on the lowered SSA. -/
theorem lower_split_function_stackmaps {split : ssa.SsaFunction} {mode : U64} {low : lower_rt.LowFunction}
    (run : lower_rt.lower_split_function_mode split mode = ok (.Ok low)) :
    ∃ lv webs, lower_rt.compute_liveness low.ssa = ok lv ∧ lower_rt.bs_webs_lv low.ssa lv = ok webs ∧
      StackMapSound low.ssa webs low.safepoints.deref := by
  unfold lower_rt.lower_split_function_mode at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases try_branch_ok hcf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  swap
  · exact absurd run residual_not_ok
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases try_branch_ok hcf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  swap
  · exact absurd run residual_not_ok
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases try_branch_ok hcf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  swap
  · exact absurd run residual_not_ok
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨withHeap, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases try_branch_ok hcf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  swap
  · exact absurd run residual_not_ok
  obtain ⟨bEntry, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases bEntry
  · simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  simp only [↓reduceIte] at run
  obtain ⟨lv, lvRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨webs, websRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases try_branch_ok hcf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  swap
  · exact absurd run residual_not_ok
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  -- Both the empty-function branch and the entry-check branch end in the same tail.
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
      ∃ lv webs, lower_rt.compute_liveness low.ssa = ok lv ∧
        lower_rt.bs_webs_lv low.ssa lv = ok webs ∧ StackMapSound low.ssa webs low.safepoints.deref := by
    intro sps run
    obtain ⟨r5, verified, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    rcases try_branch_ok hcf with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
    swap
    · exact absurd run residual_not_ok
    have e := Result.ok_injective run
    simp only [core.result.Result.Ok.injEq] at e
    subst e
    exact ⟨lv, webs, lvRun, websRun, verify_lower_rt_sound verified⟩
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

/-- The safepoint table of a lowered function is sound for the liveness and webs of its SSA. -/
def LoweredSound (low : lower_rt.LowFunction) : Prop :=
  ∃ lv webs, lower_rt.compute_liveness low.ssa = ok lv ∧ lower_rt.bs_webs_lv low.ssa lv = ok webs ∧
    StackMapSound low.ssa webs low.safepoints.deref

theorem lower_function_with_atom_stackmaps {f : ssa.SsaFunction} {all : U32} {mode : U64}
    {low : lower_rt.LowFunction}
    (run : lower_rt.lower_function_with_atom_mode f all mode = ok (.Ok low)) : LoweredSound low := by
  unfold lower_rt.lower_function_with_atom_mode at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          split at run
          · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            split at run
            · obtain ⟨⟨_, ok1⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
              cases ok1
              · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                cases Result.ok_injective run
              · exact lower_split_function_stackmaps run
            · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
              cases Result.ok_injective run
          · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            exact lower_split_function_stackmaps run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases Result.ok_injective run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
  · exact lower_split_function_stackmaps run

/-- Every function of a program lowered by the extracted `lower_program` carries a sound
safepoint table. -/
theorem lower_program_stackmaps {prog : ssa.SsaProgram} {target : Target} {mode : U64}
    {low : lower_rt.LowProgram}
    (run : lower_rt.lower_program_mode prog target mode = ok (.Ok low)) :
    ∀ i (h : i < low.functions.val.length), LoweredSound low.functions.val[i] := by
  unfold lower_rt.lower_program_mode lower_rt.lower_program_mode_loop at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  on_goal 2 =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  obtain ⟨all, _, run⟩ := (bind_eq_ok _ _ _).mp run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (p : alloc.vec.Vec lower_rt.LowFunction × Usize) =>
      ∀ i (h : i < p.1.val.length), LoweredSound p.1.val[i])
    (fun r => ∀ low', r = .Ok low' → ∀ i (h : i < low'.functions.val.length),
      LoweredSound low'.functions.val[i])
    ?_ ?_ _ _ ?_ run low rfl
  · rintro ⟨fs, k⟩ ⟨fs', k'⟩ inv step
    dsimp only at inv ⊢
    simp only [lower_rt.lower_program_mode_loop.body, lift, bind_ok] at step
    split at step
    · obtain ⟨sf, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · obtain ⟨r, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨cf, hcf, step⟩ := (bind_eq_ok _ _ _).mp step
        rcases try_branch_ok hcf with ⟨one, rfl, rfl⟩ | ⟨_, _, rfl⟩
        · obtain ⟨fs1, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := ControlFlow.cont.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have val := BeamcProofs.Ssa.push_ok _ _ _ pushed
          intro i h
          rw [List.getElem_of_eq val h]
          rw [val] at h
          simp only [List.length_append, List.length_singleton] at h
          by_cases old : i < fs.val.length
          · rw [List.getElem_append_left old]; exact inv i old
          · have : i = fs.val.length := by omega
            subst this
            rw [List.getElem_concat_length rfl]
            exact lower_function_with_atom_stackmaps lowered
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
  · rintro ⟨fs, k⟩ r inv step
    dsimp only at inv ⊢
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
        · obtain ⟨r1, resid, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          intro low' h
          subst h
          exact absurd resid residual_not_ok
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro low' h
      cases h
      exact inv
  · intro i h
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at h

/-- The runtime calls that may collect (`instr_may_collect`, the mirror of the runtime's list) force
their live-across values into call-preserved locations: half (a) of README `R-RT-OSBODY`'s
invariant, which the register allocator's validation then checks for every forces-spill
instruction. -/
theorem instr_may_collect_forces_spill (f : ssa.SsaFunction) (webs : lower_rt.BsWebs)
    {i : ssa.SsaInstr} (collects : lower_rt.instr_may_collect i = ok true) :
    lower_rt.instr_forces_spill_w f webs i = ok true := by
  cases i
  case Prim dsts op args fail =>
    have hprim : op = .GetException ∨ ∃ n segs, op = .BsCreateBin n segs := by
      cases op
      case FloatArith fo =>
        cases fo <;> (
          simp [lower_rt.instr_may_collect, ssa.prim_may_collect,
            ssa.prim_opcode, ssa.prim_opcode_may_collect,
            ssa.PRIM_FLOAT_ARITH, ssa.PRIM_OP_CORE_ONLY,
            ssa.PRIM_BS_CREATE_BIN, ssa.PRIM_GET_EXCEPTION] at collects)
      all_goals
        first
        | exact Or.inl rfl
        | exact Or.inr ⟨_, _, rfl⟩
        | (exfalso
           simp [lower_rt.instr_may_collect, ssa.prim_may_collect,
             ssa.prim_opcode, ssa.prim_opcode_may_collect,
             ssa.PRIM_BS_CREATE_BIN, ssa.PRIM_GET_EXCEPTION,
             global_simps] at collects)
    rcases hprim with rfl | ⟨n, segs, rfl⟩ <;> (
      unfold lower_rt.instr_forces_spill_w lower_rt.bs_inline_class
      split <;> simp [lower_rt.is_bs_op, lower_rt.prim_is_call])
  all_goals simp [lower_rt.instr_may_collect] at collects
  all_goals
    unfold lower_rt.instr_forces_spill_w lower_rt.bs_inline_class
    split <;> simp

end BeamcProofs.Sim.SsaToMach.StackMapCheck
