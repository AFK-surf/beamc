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
import BeamcProofs.Opt.Extracted.ProgramReplace
import BeamcProofs.Opt.Extracted.CoreToFullSsaCaptureKeys
import BeamcProofs.Opt.Extracted.PipelineFunction
import BeamcProofs.Sim.SsaToMach.LowerRtLiteralPlan
import BeamcProofs.Sim.SsaToMach.LowerRtLiteralWriteback
import BeamcProofs.Opt.Extracted.CoreToFullSsaLink
import BeamcProofs.Top.Pipeline
import BeamcProofs.Sim.SsaToMach.LowerRtReductionHandlers
import BeamcProofs.Sim.SsaToMach.LowerRtHeap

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
between them. A stage the build mode does not run (`stage_proven` false: L4 or L5 in the
certified build) is the identity. -/
theorem lower_split_function_checked {split : ssa.SsaFunction} {mode : U64} {low : lower_rt.LowFunction}
    (run : lower_rt.lower_split_function_mode split mode = ok (.Ok low)) :
    ∃ withReds rebuilt floated,
      LowerRtPlacement.CheckedLowering split withReds rebuilt floated low.ssa ∧
      (build_mode.stage_proven mode build_mode.LOWER_ELIDE_FLOAT_CHECKS = ok false →
        floated = rebuilt) ∧
      (build_mode.stage_proven mode build_mode.LOWER_LARGE_POOL = ok false → low.ssa = floated) := by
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
  obtain ⟨elide, hE, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨floated, hFloated, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨place, hP, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨withHeap, hSunk, run⟩ := (bind_eq_ok _ _ _).mp run
  have elided : floated = rebuilt ∨ lower_rt.elide_float_checks rebuilt = ok floated := by
    cases elide
    · simp only [Bool.false_eq_true, ↓reduceIte] at hFloated
      exact .inl (Result.ok_injective hFloated).symm
    · simp only [↓reduceIte] at hFloated
      exact .inr hFloated
  have skipE : build_mode.stage_proven mode build_mode.LOWER_ELIDE_FLOAT_CHECKS = ok false →
      floated = rebuilt := by
    intro h
    have e : elide = false := Result.ok_injective (hE.symm.trans h)
    subst e
    simp only [Bool.false_eq_true, ↓reduceIte] at hFloated
    exact (Result.ok_injective hFloated).symm
  have skipP : build_mode.stage_proven mode build_mode.LOWER_LARGE_POOL = ok false →
      withHeap = floated := by
    intro h
    have e : place = false := Result.ok_injective (hP.symm.trans h)
    subst e
    simp only [Bool.false_eq_true, ↓reduceIte] at hSunk
    exact (Result.ok_injective hSunk).symm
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
      LowerRtPlacement.CheckedLowering split withReds rebuilt floated low.ssa ∧
      (build_mode.stage_proven mode build_mode.LOWER_ELIDE_FLOAT_CHECKS = ok false →
        floated = rebuilt) ∧
      (build_mode.stage_proven mode build_mode.LOWER_LARGE_POOL = ok false → low.ssa = floated) := by
    intro sps run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    rcases try_branch_ok hcf with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
    swap
    · exact absurd run residual_not_ok
    have e := Result.ok_injective run
    simp only [core.result.Result.Ok.injEq] at e
    subst e
    exact ⟨checks, skipE, skipP⟩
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

/-! ## One function in the certified build -/

/-- In the certified build every lowering stage of L1 / L4 / L5 is unproven, so it is not run. -/
theorem stage_proven_certified {mode : U64} {stage : U32}
    (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (sched : stage ≠ build_mode.OPT_SCHEDULE) (remat : stage ≠ build_mode.OPT_REMAT) :
    build_mode.stage_proven mode stage = ok false := by
  unfold build_mode.stage_proven
  simp [lift, cert, sched, remat]

/-- **One function, certified build**: a successful `lower_function_with_atom_mode` had no wide
operations (L1 rejects them), and the lowered SSA is `rebuild_heap_checks` after
`insert_cycle_reductions` (L4 and L5 are not run), with the checks of `CheckedLowering`. -/
theorem lower_function_certified {f : ssa.SsaFunction} {all : U32} {mode : U64}
    {lf : lower_rt.LowFunction} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_function_with_atom_mode f all mode = ok (.Ok lf)) :
    lower_rt.has_wide_ops f = ok false ∧
    ∃ withReds, lower_rt.insert_cycle_reductions f = ok withReds ∧
      LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok lf.ssa) ∧
      LowerRtPlacement.CheckedLowering f withReds lf.ssa lf.ssa lf.ssa := by
  have p101 : build_mode.stage_proven mode build_mode.LOWER_SPLIT_WIDE_OPS = ok false :=
    stage_proven_certified cert (by simp [build_mode.LOWER_SPLIT_WIDE_OPS, build_mode.OPT_SCHEDULE])
      (by simp [build_mode.LOWER_SPLIT_WIDE_OPS, build_mode.OPT_REMAT])
  have p102 : build_mode.stage_proven mode build_mode.LOWER_ELIDE_FLOAT_CHECKS = ok false :=
    stage_proven_certified cert
      (by simp [build_mode.LOWER_ELIDE_FLOAT_CHECKS, build_mode.OPT_SCHEDULE])
      (by simp [build_mode.LOWER_ELIDE_FLOAT_CHECKS, build_mode.OPT_REMAT])
  have p103 : build_mode.stage_proven mode build_mode.LOWER_LARGE_POOL = ok false :=
    stage_proven_certified cert (by simp [build_mode.LOWER_LARGE_POOL, build_mode.OPT_SCHEDULE])
      (by simp [build_mode.LOWER_LARGE_POOL, build_mode.OPT_REMAT])
  unfold lower_rt.lower_function_with_atom_mode at run
  obtain ⟨wide, hWide, run⟩ := (bind_eq_ok _ _ _).mp run
  cases wide
  · simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨withReds, rebuilt, floated, checks, skipE, skipP⟩ := lower_split_function_checked run
    have hf : floated = rebuilt := skipE p102
    have hl : lf.ssa = floated := skipP p103
    subst hf
    rw [← hl] at checks
    exact ⟨hWide, withReds, checks.inserted, checks.rebuiltChecks, checks⟩
  · simp only [↓reduceIte] at run
    rw [p101, bind_ok] at run
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run

/-! ## The domain: functions with checks inserted and literals moved still lower -/

namespace DomainShape

open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Spec FullMachine

/-- A row `lower_rt` inserts: it lowers in any function, at any base, under any link. -/
def IsCheck : ssa.SsaInstr → Prop
  | .RedsCheck _ | .HeapCheck _ => True
  | _ => False

/-- Rows with the same parameters and terminator, whose instructions are inserted checks or
instructions of some row of the other function (a literal moved to another block). -/
structure RowsMovedChecks (f g : ssa.SsaFunction) : Prop where
  rows : ∀ (j : Nat) (rg : ssa.SsaBlock), g.blocks.val[j]? = some rg →
    ∃ rf, f.blocks.val[j]? = some rf ∧ rg.params = rf.params ∧ rg.term = rf.term ∧
      ∀ i ∈ rg.instrs.val, IsCheck i ∨ ∃ rf' ∈ f.blocks.val, i ∈ rf'.instrs.val
  entry : ∀ rf, f.blocks.val.head? = some rf → ∃ rg, g.blocks.val.head? = some rg ∧ rg.params = rf.params
  closures : ∀ (j : Nat) (rf : ssa.SsaBlock), f.blocks.val[j]? = some rf → ∀ d id free,
    .MakeFun d id free ∈ rf.instrs.val → ∃ rg ∈ g.blocks.val, .MakeFun d id free ∈ rg.instrs.val

theorem check_some {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {i : ssa.SsaInstr}
    {link : Link} (check : IsCheck i) : ∃ b, instr f base entry i link = some b := by
  cases i <;> simp only [IsCheck] at check <;> exact ⟨_, rfl⟩

/-- **Functions with inserted checks and moved rows lower.** -/
theorem function_some {f g : ssa.SsaFunction} (same : SameShape f g) (rows : RowsMovedChecks f g)
    {base base' : Nat} {link : Link} {code : Array FullSsa.Block}
    (lowered : function f base (fun _ => none) link = some code) :
    ∃ code', function g base' (fun _ => none) link = some code' := by
  unfold function at lowered ⊢
  cases hf : f.blocks.val.head? with
  | none => simp [hf] at lowered
  | some ef =>
    obtain ⟨eg, hg, params⟩ := rows.entry ef hf
    simp only [hf, Option.bind_eq_bind, Option.bind_some] at lowered
    simp only [hg, Option.bind_eq_bind, Option.bind_some, params]
    cases hblocks : f.blocks.val.mapM (fun b => block f base ef.params.val (fun _ => none) b link) with
    | none => simp [hblocks] at lowered
    | some blocks =>
      obtain ⟨blocks', run⟩ := mapM_some_of_forall
        (f := fun b => block g base' ef.params.val (fun _ => none) b link)
        (xs := g.blocks.val) (by
          intro rg member
          obtain ⟨j, atJ⟩ := List.getElem?_of_mem member
          obtain ⟨rf, atF, sameParams, sameTerm, instrs⟩ := rows.rows j rg atJ
          obtain ⟨code, built⟩ := mapM_mem_some hblocks (List.mem_of_getElem? atF)
          unfold block at built ⊢
          cases hbody : rf.instrs.val.mapM (fun i => instr f base ef.params.val i link) with
          | none => simp [hbody] at built
          | some body =>
            cases hlast : term f base ef.params.val (fun _ => none) rf.term link with
            | none => simp [hbody, hlast] at built
            | some last =>
              obtain ⟨body', run'⟩ := mapM_some_of_forall (f := fun i => instr g base' ef.params.val i link)
                (xs := rg.instrs.val) (by
                  intro i member
                  rcases instrs i member with check | ⟨rf', inF, inRow⟩
                  · exact check_some check
                  · obtain ⟨code', built'⟩ := mapM_mem_some hblocks inF
                    unfold block at built'
                    cases hbody' : rf'.instrs.val.mapM (fun i => instr f base ef.params.val i link) with
                    | none => simp [hbody'] at built'
                    | some body'' =>
                      obtain ⟨b, hb⟩ := mapM_mem_some hbody' inRow
                      exact same.instr_some hb)
              obtain ⟨last', hlast'⟩ :
                  ∃ last', term g base' ef.params.val (fun _ => none) rg.term link = some last' := by
                rw [sameTerm]
                exact same.term_some hlast
              exact ⟨body' ++ [FullSsa.Block.control last'], by simp [run', hlast']⟩)
      simp [run]

theorem block_at_of_layout (check : LowerRtPlacement.RuntimeCheck) {f g : ssa.SsaFunction}
    (layout : g.blocks.val.map (LowerRtPlacement.blockWithoutChecks check) =
      f.blocks.val.map (LowerRtPlacement.blockWithoutChecks check))
    {j : Nat} {rg : ssa.SsaBlock} (at_ : g.blocks.val[j]? = some rg) :
    ∃ rf, f.blocks.val[j]? = some rf ∧
      LowerRtPlacement.blockWithoutChecks check rg = LowerRtPlacement.blockWithoutChecks check rf := by
  have hj := congrArg (fun l => l[j]?) layout
  simp only [List.getElem?_map, at_, Option.map_some] at hj
  cases hf : f.blocks.val[j]? with
  | none => rw [hf] at hj; cases hj
  | some rf => rw [hf] at hj; exact ⟨rf, rfl, Option.some.inj hj⟩

theorem check_of_not_kept {check : LowerRtPlacement.RuntimeCheck} {i : ssa.SsaInstr}
    (dropped : check.keepInstruction i = false) : IsCheck i := by
  cases check <;> cases i <;> simp_all [LowerRtPlacement.RuntimeCheck.keepInstruction, IsCheck]

/-- A pass that only moves its own kind of check (`insert_cycle_reductions`,
`rebuild_heap_checks`) keeps the shape and the rows up to checks. -/
theorem shape_of_layout (check : LowerRtPlacement.RuntimeCheck) {f g : ssa.SsaFunction}
    (layout : LowerRtPlacement.functionHeader g = LowerRtPlacement.functionHeader f ∧
      g.blocks.val.map (LowerRtPlacement.blockWithoutChecks check) =
        f.blocks.val.map (LowerRtPlacement.blockWithoutChecks check)) :
    SameShape f g ∧ RowsMovedChecks f g := by
  obtain ⟨header, rows⟩ := layout
  have types : g.val_types = f.val_types := congrArg (fun h => h.val_types) header
  have modAtom : g.mod_atom = f.mod_atom := congrArg (fun h => h.mod_atom) header
  have rowsAt := fun {j} {rg} (h : g.blocks.val[j]? = some rg) => block_at_of_layout check rows h
  have lengths : g.blocks.val.length = f.blocks.val.length := by
    simpa only [List.length_map] using congrArg List.length rows
  refine ⟨⟨fun id => .inl (by rw [types]), modAtom, fun j => ?_⟩,
    ⟨fun j rg at_ => ?_, fun rf head => ?_, fun j rf at_ d id free member => ?_⟩⟩
  · cases hg : g.blocks.val[j]? with
    | none =>
      have : f.blocks.val[j]? = none := by
        rw [List.getElem?_eq_none_iff] at hg ⊢; omega
      simp [this]
    | some rg =>
      obtain ⟨rf, hf, same⟩ := rowsAt hg
      simp only [LowerRtPlacement.blockWithoutChecks, Prod.mk.injEq] at same
      simp [hf, same.2.1]
  · obtain ⟨rf, hf, same⟩ := rowsAt at_
    simp only [LowerRtPlacement.blockWithoutChecks, Prod.mk.injEq] at same
    obtain ⟨_, params, term, kept⟩ := same
    refine ⟨rf, hf, params, term, fun i member => ?_⟩
    cases hk : check.keepInstruction i
    · exact .inl (check_of_not_kept hk)
    · have : i ∈ rg.instrs.val.filter check.keepInstruction := List.mem_filter.mpr ⟨member, hk⟩
      rw [kept] at this
      exact .inr ⟨rf, List.mem_of_getElem? hf, (List.mem_filter.mp this).1⟩
  · have hf : f.blocks.val[0]? = some rf := by simpa only [List.head?_eq_getElem?] using head
    have nonempty : 0 < g.blocks.val.length := by
      have := (List.getElem?_eq_some_iff.mp hf).1; omega
    obtain ⟨rg, hg⟩ : ∃ rg, g.blocks.val[0]? = some rg := ⟨_, List.getElem?_eq_getElem nonempty⟩
    obtain ⟨rf', hf', same⟩ := rowsAt hg
    rw [hf] at hf'; cases hf'
    simp only [LowerRtPlacement.blockWithoutChecks, Prod.mk.injEq] at same
    exact ⟨rg, by simpa only [List.head?_eq_getElem?] using hg, same.2.1⟩
  · have inside : j < g.blocks.val.length := by
      have := (List.getElem?_eq_some_iff.mp at_).1; omega
    obtain ⟨rg, hg⟩ : ∃ rg, g.blocks.val[j]? = some rg := ⟨_, List.getElem?_eq_getElem inside⟩
    obtain ⟨rf', hf', same⟩ := rowsAt hg
    rw [at_] at hf'; cases hf'
    simp only [LowerRtPlacement.blockWithoutChecks, Prod.mk.injEq] at same
    have kept : ssa.SsaInstr.MakeFun d id free ∈ rf.instrs.val.filter check.keepInstruction :=
      List.mem_filter.mpr ⟨member, by cases check <;> rfl⟩
    rw [← same.2.2.2] at kept
    exact ⟨rg, List.mem_of_getElem? hg, (List.mem_filter.mp kept).1⟩

theorem rowsUpToChecks_refl (f : ssa.SsaFunction) : RowsMovedChecks f f :=
  ⟨fun _ rg at_ => ⟨rg, at_, rfl, rfl, fun _ member => .inr ⟨rg, List.mem_of_getElem? at_, member⟩⟩,
    fun rf head => ⟨rf, head, rfl⟩, fun _ rf at_ _ _ _ member => ⟨rf, List.mem_of_getElem? at_, member⟩⟩

/-- A pass that keeps the function header keeps its call header and id. -/
theorem callee_of_header {f g : ssa.SsaFunction}
    (header : LowerRtPlacement.functionHeader g = LowerRtPlacement.functionHeader f) :
    SameCallee (f, 0) (g, 0) ∧ g.id = f.id :=
  ⟨⟨congrArg (fun h => h.mod_atom) header, congrArg (fun h => h.fun_atom) header,
    congrArg (fun h => h.conv) header, congrArg (fun h => h.param_types) header,
    congrArg (fun h => h.ret_types) header⟩, congrArg (fun h => h.id) header⟩

theorem sameShape_trans {f g h : ssa.SsaFunction} (fg : SameShape f g) (gh : SameShape g h) :
    SameShape f h := by
  refine ⟨fun id => ?_, gh.modAtom.trans fg.modAtom, fun j => (gh.params j).trans (fg.params j)⟩
  rcases gh.types id with hg | ⟨gNone, hTerm⟩
  · rcases fg.types id with gf | ⟨fNone, gTerm⟩
    · exact .inl (hg.trans gf)
    · exact .inr ⟨fNone, hg.trans gTerm⟩
  · rcases fg.types id with gf | ⟨_, gTerm⟩
    · exact .inr ⟨gf ▸ gNone, hTerm⟩
    · rw [gNone] at gTerm; cases gTerm

theorem rows_trans {f g h : ssa.SsaFunction} (fg : RowsMovedChecks f g) (gh : RowsMovedChecks g h) :
    RowsMovedChecks f h := by
  refine ⟨fun j rh at_ => ?_, fun rf head => ?_, fun j rf at_ d id free member => ?_⟩
  · obtain ⟨rg, atG, paramsG, termG, instrsG⟩ := gh.rows j rh at_
    obtain ⟨rf, atF, paramsF, termF, _⟩ := fg.rows j rg atG
    refine ⟨rf, atF, paramsG.trans paramsF, termG.trans termF, fun i member => ?_⟩
    rcases instrsG i member with check | ⟨rg', inG, inRow⟩
    · exact .inl check
    · obtain ⟨j', atJ'⟩ := List.getElem?_of_mem inG
      obtain ⟨_, _, _, _, instrsF⟩ := fg.rows j' rg' atJ'
      exact instrsF i inRow
  · obtain ⟨rg, headG, paramsG⟩ := fg.entry rf head
    obtain ⟨rh, headH, paramsH⟩ := gh.entry rg headG
    exact ⟨rh, headH, paramsH.trans paramsG⟩
  · obtain ⟨rg, inG, inRow⟩ := fg.closures j rf at_ d id free member
    obtain ⟨j', atJ'⟩ := List.getElem?_of_mem inG
    exact gh.closures j' rg atJ' d id free inRow

/-- **The program with one function replaced still lowers** when the new function has the old
one's call header and id and is the old one with checks inserted and literals moved. -/
theorem replace_lowers {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction}
    (pAt : p.functions.val[fi.val]? = some f) (header : SameCallee (f, 0) (g, 0)) (ident : g.id = f.id)
    (same : SameShape f g) (rows : RowsMovedChecks f g)
    {external : Exports} {source : FullSsa.Program}
    (lowered : BeamcProofs.Opt.Extracted.CoreToFullSsa.program p external = some source) :
    ∃ target, BeamcProofs.Opt.Extracted.CoreToFullSsa.program (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction p fi g) external = some target := by
  have captures := captureCounts_set_lookup_eq_of_keys pAt rfl lowered (by
      intro k v member
      obtain ⟨rg, inG, inRow⟩ := List.mem_flatMap.mp member
      obtain ⟨i, inInstrs, made⟩ := List.mem_filterMap.mp inRow
      cases i with
      | MakeFun d id free =>
        obtain ⟨j, atJ⟩ := List.getElem?_of_mem inG
        obtain ⟨rf, _, _, _, instrs⟩ := rows.rows j rg atJ
        rcases instrs _ inInstrs with check | ⟨rf', inF, inRow'⟩
        · simp [IsCheck] at check
        · exact List.mem_flatMap.mpr ⟨rf', inF, List.mem_filterMap.mpr ⟨_, inRow', made⟩⟩
      | _ => simp [Opt.Extracted.TcoConcrete.instrMakeFun] at made)
    (by
      intro k v member
      obtain ⟨rf, inF, inRow⟩ := List.mem_flatMap.mp member
      obtain ⟨i, inInstrs, made⟩ := List.mem_filterMap.mp inRow
      cases i with
      | MakeFun d id free =>
        obtain ⟨j, atJ⟩ := List.getElem?_of_mem inF
        obtain ⟨rg, inG, inRow'⟩ := rows.closures j rf atJ d id free inInstrs
        exact .inl ⟨v, List.mem_flatMap.mpr ⟨rg, inG, List.mem_filterMap.mpr ⟨_, inRow', made⟩⟩⟩
      | _ => simp [Opt.Extracted.TcoConcrete.instrMakeFun] at made)
  have funs := replace_closure_signatures pAt header ident captures
  refine program_replace pAt header ident funs (fun base => ?_) lowered
  obtain ⟨base0, code, original⟩ := program_function_some lowered (List.mem_of_getElem? pAt)
  obtain ⟨code', moved⟩ := function_some same rows (base' := base) original
  exact function_covers (replace_link_covers pAt header ident funs) moved

open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (captureCounts)

/-! ## The domain on `programExt` (`lowLinks`) -/

/-- No row follows a wait row in its block. -/
def WaitLast (rows : List ssa.SsaInstr) : Prop :=
  ∀ k i, rows[k]? = some i → isWait i = true → k + 1 = rows.length

/-- Each block of `g` has the terminator of the same block of `f`, and its rows other than checks
are rows of that block. -/
def SameBlockRows (f g : ssa.SsaFunction) : Prop :=
  ∀ (j : Nat) (rg : ssa.SsaBlock), g.blocks.val[j]? = some rg →
    ∃ rf, f.blocks.val[j]? = some rf ∧ rg.term = rf.term ∧
      ∀ i ∈ rg.instrs.val, isRuntimeCheck i = false → i ∈ rf.instrs.val

/-- Every block of the function ends its rows at a wait row, if it has one. -/
def WaitsLast (f : ssa.SsaFunction) : Prop :=
  ∀ (j : Nat) (b : ssa.SsaBlock), f.blocks.val[j]? = some b → WaitLast b.instrs.val

/-- The statement of **`functionExt_some`** for a pass that moves runtime checks (proved below,
`functionExtSome`, from C3's `SameShape.functionExt_some`): a function with runtime checks moved, its waits still last in their blocks and
its exception landings unchanged, still translates under `functionExt`, at any base and under any
link that covers the old one. -/
def FunctionExtSome : Prop :=
  ∀ (names : ExtCtx) {f g : ssa.SsaFunction} {base : Nat} {link next : Link}
    {rows : Array FullSsa.Block}, SameShape f g → RowsMovedChecks f g → SameBlockRows f g →
    WaitsLast g →
    (∀ e, handlerAt g e = handlerAt f e) → LinkCovers link next →
    functionExt names f base link = some rows →
    ∀ base', ∃ rows', functionExt names g base' next = some rows'

/-- The statement of **`functionExt_waits`** (proved below, `functionExtWaits`, from C3's
`functionExt_waits`): in a function that translates, a wait row is the last row of its block. -/
def FunctionExtWaits : Prop :=
  ∀ (names : ExtCtx) {f : ssa.SsaFunction} {base : Nat} {link : Link}
    {rows : Array FullSsa.Block}, functionExt names f base link = some rows → WaitsLast f

/-- The statement that **the heap pass keeps the exception landings** (proved below,
`heapHandlers`: `afterReductionHeader` skips every runtime check, #1180's `handlerAt_strip_heap`). -/
def HeapHandlers : Prop :=
  ∀ {f g : ssa.SsaFunction}, LowerRtPlacement.rebuildHeapChecks f = ok (.Ok g) →
    ∀ e, handlerAt g e = handlerAt f e

/-! ### Position facts consumed by `FunctionExtSome` (`WaitsLast g`, `handlers`) -/

theorem waitLast_cons {x : ssa.SsaInstr} {rows : List ssa.SsaInstr} (notWait : isWait x = false)
    (rest : WaitLast rows) : WaitLast (x :: rows) := by
  intro k i at_ wait
  cases k with
  | zero => simp at at_; subst at_; rw [notWait] at wait; cases wait
  | succ k =>
    have := rest k i (by simpa using at_) wait
    simp; omega

theorem waitLast_tail {x : ssa.SsaInstr} {rows : List ssa.SsaInstr} (h : WaitLast (x :: rows)) :
    WaitLast rows := by
  intro k i at_ wait
  have := h (k + 1) i (by simpa using at_) wait
  simp at this; omega

/-- Dropping rows that are not waits keeps the waits last. -/
theorem waitLast_filter {keep : ssa.SsaInstr → Bool}
    (keepsWaits : ∀ i, isWait i = true → keep i = true) :
    ∀ rows : List ssa.SsaInstr, WaitLast rows → WaitLast (rows.filter keep)
  | [], _ => by intro k i at_; simp at at_
  | x :: rest, h => by
    cases wx : isWait x
    · have tail := waitLast_filter keepsWaits rest (waitLast_tail h)
      cases kx : keep x
      · rw [List.filter_cons_of_neg (by simp [kx])]; exact tail
      · rw [List.filter_cons_of_pos kx]; exact waitLast_cons wx tail
    · have last := h 0 x rfl wx
      simp at last
      subst last
      rw [List.filter_cons_of_pos (keepsWaits x wx)]
      intro k i at_ _
      cases k with
      | zero => rfl
      | succ k => simp at at_

/-- Rows in front that are not waits keep the waits last. -/
theorem waitLast_append_front {front rows : List ssa.SsaInstr}
    (noWait : ∀ i ∈ front, isWait i = false) (h : WaitLast rows) : WaitLast (front ++ rows) := by
  induction front with
  | nil => simpa using h
  | cons x more ih =>
    exact waitLast_cons (noWait x (by simp))
      (ih (fun i inside => noWait i (List.mem_cons_of_mem _ inside)))

/-- The heap pass's rows keep the waits last: the checks it adds are each followed by an
allocation, so none comes after a wait. -/
theorem waitLast_heap {f : ssa.SsaFunction} :
    ∀ rows : List ssa.SsaInstr, LowerRtPlacement.HeapFollowed f rows →
      WaitLast (rows.filter LowerRtPlacement.RuntimeCheck.heap.keepInstruction) → WaitLast rows
  | [], _, _ => by intro k i at_; simp at at_
  | x :: rest, followed, h => by
    have followedRest : LowerRtPlacement.HeapFollowed f rest := by
      intro j w at_
      obtain ⟨y, next, alloc⟩ := followed (j + 1) w (by simpa using at_)
      exact ⟨y, by simpa using next, alloc⟩
    cases x with
    | HeapCheck w =>
      rw [List.filter_cons_of_neg (by simp [LowerRtPlacement.RuntimeCheck.keepInstruction])] at h
      exact waitLast_cons rfl (waitLast_heap rest followedRest h)
    | RecvWait a b =>
      rw [List.filter_cons_of_pos (by simp [LowerRtPlacement.RuntimeCheck.keepInstruction])] at h
      have empty : rest.filter LowerRtPlacement.RuntimeCheck.heap.keepInstruction = [] := by
        have := h 0 _ rfl rfl
        simpa using this
      cases rest with
      | nil => intro k i at_ _; cases k with | zero => rfl | succ k => simp at at_
      | cons y more =>
        exfalso
        cases y with
        | HeapCheck w =>
          obtain ⟨z, next, alloc⟩ := followed 1 w rfl
          cases more with
          | nil => simp at next
          | cons z' more' =>
            simp at next
            subst next
            cases z' with
            | HeapCheck w' => exact LowerRtPlacement.not_allocates_heapCheck w' alloc
            | _ => simp [List.filter_cons, LowerRtPlacement.RuntimeCheck.keepInstruction] at empty
        | _ => simp [List.filter_cons, LowerRtPlacement.RuntimeCheck.keepInstruction] at empty
    | _ =>
      rw [List.filter_cons_of_pos (by simp [LowerRtPlacement.RuntimeCheck.keepInstruction])] at h
      exact waitLast_cons rfl (waitLast_heap rest followedRest (waitLast_tail h))

/-- **L2 keeps the waits last.** -/
theorem waitsLast_inserted {f out : ssa.SsaFunction}
    (run : lower_rt.insert_cycle_reductions f = ok out) (waits : WaitsLast f) : WaitsLast out := by
  intro j rg at_
  obtain ⟨rf, atF, rows⟩ := LowerRtPlacement.insert_cycle_reductions_hoisted run j rg at_
  rcases rows with same | ⟨c, shape⟩
  · rw [same]; exact waits j rf atF
  · rw [shape]
    apply waitLast_append_front
    · intro i inside
      split at inside <;> simp_all [isWait]
    · exact waitLast_filter (fun i wait => by cases i <;> first | rfl | simp [isWait] at wait)
        _ (waits j rf atF)

/-- **L3 keeps the waits last.** -/
theorem waitsLast_rebuilt {f out : ssa.SsaFunction}
    (run : LowerRtPlacement.rebuildHeapChecks f = ok (.Ok out)) (waits : WaitsLast f) :
    WaitsLast out := by
  have layout := (LowerRtPlacement.rebuild_heap_checks_layout run).2
  have followed : ∀ (j : Nat) (b : ssa.SsaBlock), out.blocks.val[j]? = some b →
      LowerRtPlacement.HeapFollowed f b.instrs.val := by
    unfold LowerRtPlacement.rebuildHeapChecks at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    exact LowerRtPlacement.rebuild_heap_checks_w_followed run
  intro j rg at_
  have hj := congrArg (fun l => l[j]?) layout
  simp only [List.getElem?_map, at_, Option.map_some] at hj
  cases atF : f.blocks.val[j]? with
  | none => rw [atF] at hj; cases hj
  | some rf =>
    rw [atF] at hj
    simp only [Option.map_some, Option.some.injEq, LowerRtPlacement.blockWithoutChecks, Prod.mk.injEq] at hj
    apply waitLast_heap _ (followed j rg at_)
    rw [hj.2.2.2]
    exact waitLast_filter (fun i wait => by
      cases i <;> simp_all [isWait, LowerRtPlacement.RuntimeCheck.keepInstruction]) _ (waits j rf atF)

theorem sameBlockRows_refl (f : ssa.SsaFunction) : SameBlockRows f f :=
  fun _ rg found => ⟨rg, found, rfl, fun _ member _ => member⟩

theorem sameBlockRows_trans {f g h : ssa.SsaFunction} (fg : SameBlockRows f g)
    (gh : SameBlockRows g h) : SameBlockRows f h := by
  intro j rh at_
  obtain ⟨rg, atG, termG, rowsG⟩ := gh j rh at_
  obtain ⟨rf, atF, termF, rowsF⟩ := fg j rg atG
  exact ⟨rf, atF, termG.trans termF, fun i member check => rowsF i (rowsG i member check) check⟩

/-- A pass that only moves one kind of check keeps each block's other rows. -/
theorem sameBlockRows_of_layout (check : LowerRtPlacement.RuntimeCheck) {f g : ssa.SsaFunction}
    (layout : g.blocks.val.map (LowerRtPlacement.blockWithoutChecks check) =
      f.blocks.val.map (LowerRtPlacement.blockWithoutChecks check)) : SameBlockRows f g := by
  intro j rg at_
  have hj := congrArg (fun l => l[j]?) layout
  simp only [List.getElem?_map, at_, Option.map_some] at hj
  cases atF : f.blocks.val[j]? with
  | none => rw [atF] at hj; cases hj
  | some rf =>
    rw [atF] at hj
    simp only [Option.map_some, Option.some.injEq, LowerRtPlacement.blockWithoutChecks,
      Prod.mk.injEq] at hj
    refine ⟨rf, rfl, hj.2.2.1, fun i member notCheck => ?_⟩
    have kept : check.keepInstruction i = true := by
      cases check <;> cases i <;> simp_all [isRuntimeCheck, LowerRtPlacement.RuntimeCheck.keepInstruction]
    have inG : i ∈ rg.instrs.val.filter check.keepInstruction := List.mem_filter.mpr ⟨member, kept⟩
    rw [hj.2.2.2] at inG
    exact (List.mem_filter.mp inG).1

theorem handlerAt_of_blocks {f g : ssa.SsaFunction} (same : g.blocks.val = f.blocks.val)
    (e : ssa.BlockId) : handlerAt g e = handlerAt f e := by
  unfold handlerAt; rw [same]

/-- **A pass that only moves one kind of check keeps the exception landings**
(`handlerAt_strip_check`: `afterReductionHeader` skips every runtime check). -/
theorem handlers_of_layout (check : LowerRtPlacement.RuntimeCheck) {f out : ssa.SsaFunction}
    (layout : out.blocks.val.map (LowerRtPlacement.blockWithoutChecks check) =
      f.blocks.val.map (LowerRtPlacement.blockWithoutChecks check)) (e : ssa.BlockId) :
    handlerAt out e = handlerAt f e := by
  have stripped : (LowerRtReductionLink.strip (LowerRtReductionLink.checkFilter check) out).blocks.val =
      (LowerRtReductionLink.strip (LowerRtReductionLink.checkFilter check) f).blocks.val := by
    rw [LowerRtReductionLink.strip_rows, LowerRtReductionLink.strip_rows]
    apply List.ext_getElem?
    intro j
    have hj := congrArg (fun l => l[j]?) layout
    simp only [List.getElem?_map] at hj ⊢
    cases ho : out.blocks.val[j]? <;> cases hf : f.blocks.val[j]? <;> rw [ho, hf] at hj <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hj ⊢
    rename_i bo bf
    obtain ⟨id, params, instrs, term⟩ := bo
    obtain ⟨id', params', instrs', term'⟩ := bf
    simp only [LowerRtPlacement.blockWithoutChecks, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl, rfl, hi⟩ := hj
    simp only [LowerRtReductionLink.stripBlock, ssa.SsaBlock.mk.injEq, true_and, and_true]
    apply alloc.vec.Vec.ext
    cases check <;> simpa [alloc.vec.Vec.from_val, LowerRtReductionLink.checkFilter] using hi
  rw [← LowerRtReductionLink.handlerAt_strip_check check out e,
    ← LowerRtReductionLink.handlerAt_strip_check check f e]
  exact handlerAt_of_blocks stripped e

/-- **L2 keeps the exception landings.** -/
theorem handlers_inserted {f out : ssa.SsaFunction}
    (run : lower_rt.insert_cycle_reductions f = ok out) (e : ssa.BlockId) :
    handlerAt out e = handlerAt f e :=
  handlers_of_layout .reductions (LowerRtPlacement.insert_cycle_reductions_layout run).2 e

/-- **L3 keeps the exception landings** (was the named premise `HeapHandlers`,
`L-EXT-HANDLERS-HEAP`). -/
theorem heapHandlers : HeapHandlers := fun run e =>
  handlers_of_layout .heap (LowerRtPlacement.rebuild_heap_checks_layout run).2 e

/-- `WaitLast` is C3's `dropLast` form of "no row follows a wait row". -/
theorem waitLast_iff_dropLast (rows : List ssa.SsaInstr) :
    WaitLast rows ↔ ∀ i ∈ rows.dropLast, isWait i = false := by
  constructor
  · intro h i member
    obtain ⟨k, atK⟩ := List.getElem?_of_mem member
    rw [List.getElem?_dropLast] at atK
    split at atK
    · rename_i inside
      cases w : isWait i
      · rfl
      · have := h k i atK w
        omega
    · cases atK
  · intro h k i at_ wait
    have lt : k < rows.length := (List.getElem?_eq_some_iff.mp at_).1
    by_contra ne
    have inDrop : rows.dropLast[k]? = some i := by
      rw [List.getElem?_dropLast, if_pos (by omega)]; exact at_
    have := h i (List.mem_of_getElem? inDrop)
    rw [this] at wait
    cases wait

/-- **`functionExt_waits`** in the `WaitsLast` form (was a named premise). -/
theorem functionExtWaits : FunctionExtWaits := by
  intro names f base link rows lowered j b found
  exact (waitLast_iff_dropLast _).mpr (functionExt_waits lowered j b found)

/-- **`functionExt_some`** for a pass that moves runtime checks (was a named premise): C3's
`SameShape.functionExt_some` with its `RowsUpToChecks` assembled from `RowsMovedChecks.entry`,
`SameBlockRows` and `WaitsLast`. -/
theorem functionExtSome : FunctionExtSome := by
  intro names f g base link next rows same moved sameRows waits handlers cover lowered base'
  refine SameShape.functionExt_some same ?_ handlers cover lowered
  exact
    { rows := fun j rg at_ => by
        obtain ⟨rf, atF, term, kept⟩ := sameRows j rg at_
        exact ⟨rf, atF, term, fun i member notCheck => kept i member notCheck⟩
      entry := moved.entry
      waitsLast := fun j rg at_ => (waitLast_iff_dropLast _).mp (waits j rg at_) }

private theorem makeFuns_filter (check : LowerRtPlacement.RuntimeCheck) :
    ∀ l : List ssa.SsaInstr,
      (l.filter check.keepInstruction).filterMap Opt.Extracted.TcoConcrete.instrMakeFun =
        l.filterMap Opt.Extracted.TcoConcrete.instrMakeFun
  | [] => rfl
  | i :: rest => by
    have ih := makeFuns_filter check rest
    cases keep : check.keepInstruction i
    · have c := check_of_not_kept keep
      rw [List.filter_cons_of_neg (by simp [keep]), ih, List.filterMap_cons]
      cases i <;> simp_all [IsCheck, Opt.Extracted.TcoConcrete.instrMakeFun]
    · rw [List.filter_cons_of_pos (by simp [keep]), List.filterMap_cons, List.filterMap_cons, ih]

/-- A pass that only moves checks keeps the closures the function builds, in order. -/
theorem makeFuns_of_layout {check : LowerRtPlacement.RuntimeCheck} {f g : ssa.SsaFunction}
    (layout : g.blocks.val.map (LowerRtPlacement.blockWithoutChecks check) =
      f.blocks.val.map (LowerRtPlacement.blockWithoutChecks check)) :
    g.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns = f.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns := by
  have key : Opt.Extracted.TcoConcrete.blockMakeFuns = fun b =>
      (LowerRtPlacement.blockWithoutChecks check b).2.2.2.filterMap Opt.Extracted.TcoConcrete.instrMakeFun := by
    funext b
    simp only [Opt.Extracted.TcoConcrete.blockMakeFuns, LowerRtPlacement.blockWithoutChecks, makeFuns_filter]
  have h := congrArg (fun l : List (ssa.BlockId × alloc.vec.Vec ssa.ValId × ssa.SsaTerm ×
      List ssa.SsaInstr) => l.flatMap fun x => x.2.2.2.filterMap Opt.Extracted.TcoConcrete.instrMakeFun) layout
  simp only [List.flatMap_map] at h
  rw [key]
  exact h

private theorem flatMap_set_same {α β : Type} (F : α → List β) :
    ∀ (l : List α) (i : Nat) {a b : α}, l[i]? = some a → F b = F a → (l.set i b).flatMap F = l.flatMap F
  | [], _, _, _, h, _ => by simp at h
  | x :: xs, 0, a, b, h, e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [List.set, e]
  | x :: xs, i + 1, a, b, h, e => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set, List.flatMap_cons, flatMap_set_same F xs i h e]

private theorem captureCounts_eq (q : ssa.SsaProgram) :
    captureCounts q = q.functions.val.flatMap fun h => h.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns := by
  unfold captureCounts Opt.Extracted.TcoConcrete.blockMakeFuns
  congr 1

theorem captureCounts_replaced {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction}
    (pAt : p.functions.val[fi.val]? = some f)
    (same : g.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns = f.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns) :
    captureCounts (replaced p fi g) = captureCounts p := by
  rw [captureCounts_eq, captureCounts_eq]
  simp only [replaced, alloc.vec.Vec.set_val_eq]
  exact flatMap_set_same _ _ _ pAt same

/-- **One function replaced, on `programExt`.** The program with one function replaced by the
function with runtime checks moved still translates under `programExt`. -/
theorem replace_lowers_ext {p : ssa.SsaProgram} {fi : Usize}
    {f g : ssa.SsaFunction} (pAt : p.functions.val[fi.val]? = some f)
    (header : LowerRtPlacement.functionHeader g = LowerRtPlacement.functionHeader f)
    (same : SameShape f g) (rows : RowsMovedChecks f g) (sameRows : SameBlockRows f g)
    (waits : WaitsLast g)
    (handlers : ∀ e, handlerAt g e = handlerAt f e)
    (makeFuns : g.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns =
      f.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns)
    {external : Exports} {source : FullSsa.Program}
    (lowered : programExt p external = some source) :
    ∃ target, programExt (Opt.Extracted.Pipeline.replaceFunction p fi g) external = some target := by
  obtain ⟨callee, ident⟩ := callee_of_header header
  have captures : ∀ idx, (captureCounts (replaced p fi g)).lookup idx = (captureCounts p).lookup idx := by
    intro idx; rw [captureCounts_replaced pAt makeFuns]
  have funs := replace_closure_signatures pAt callee ident captures
  have cover := replace_link_covers pAt callee ident funs
  change ∃ target, programExt (replaced p fi g) external = some target
  rw [programExt_eq_with] at lowered ⊢
  apply programWith_of_members
  intro m h b member
  have inProgram := layout_mem member
  simp only [replaced, alloc.vec.Vec.set_val_eq] at inProgram
  rcases List.mem_or_eq_of_mem_set inProgram with old | rfl
  · obtain ⟨base0, placed⟩ := exists_module_function_at old
    obtain ⟨rows0, code, _⟩ := programWith_function_at extMember_sized lowered old placed
    exact functionExtSome _ (SameShape.refl h) (rowsUpToChecks_refl h) (sameBlockRows_refl h) (functionExtWaits _ code)
      (fun _ => rfl) cover code b
  · have inP := List.mem_of_getElem? pAt
    obtain ⟨base0, placed⟩ := exists_module_function_at inP
    obtain ⟨rows0, code, _⟩ := programWith_function_at extMember_sized lowered inP placed
    exact functionExtSome _ same rows sameRows waits handlers cover code b

/-- The program with its first `k` functions replaced by `gs` (and the rest kept). -/
def prefixed (p : ssa.SsaProgram) (gs : List ssa.SsaFunction) (k : Nat) : ssa.SsaProgram :=
  { p with
    functions := (alloc.vec.Vec.from ((gs.take k ++ p.functions.val.drop k).take p.functions.val.length)
      (le_trans (List.length_take_le _ _) p.functions.property)) }

theorem prefixed_val (p : ssa.SsaProgram) (gs : List ssa.SsaFunction) (k : Nat)
    (hlen : gs.length = p.functions.val.length) (hk : k ≤ p.functions.val.length) :
    (prefixed p gs k).functions.val = gs.take k ++ p.functions.val.drop k := by
  simp only [prefixed, alloc.vec.Vec.from_val]
  apply List.take_of_length_le
  simp [List.length_append, List.length_take, List.length_drop]
  omega

theorem prefixed_zero (p : ssa.SsaProgram) (gs : List ssa.SsaFunction) : prefixed p gs 0 = p := by
  cases p
  simp only [prefixed, List.take_zero, List.nil_append, List.drop_zero, List.take_length,
    alloc.vec.Vec.val_from]

/-- Stepping the prefix is `replaceFunction` at that slot. -/
theorem prefixed_succ (p : ssa.SsaProgram) (gs : List ssa.SsaFunction)
    (hlen : gs.length = p.functions.val.length) {k : Nat} (hk : k < p.functions.val.length) :
    ∃ i : Usize, i.val = k ∧
      prefixed p gs (k + 1) = Opt.Extracted.Pipeline.replaceFunction (prefixed p gs k) i (gs[k]'(by omega)) := by
  have bound : k < 2 ^ UScalarTy.Usize.numBits := by
    have := p.functions.property
    have hmax : 2 ^ UScalarTy.Usize.numBits - 1 = Usize.max := by
      rw [← UScalar.max_USize_eq, UScalar.max_def]
    omega
  refine ⟨UScalar.ofNatCore k bound, UScalar.ofNatCore_val_eq bound, ?_⟩
  simp only [Opt.Extracted.Pipeline.replaceFunction, prefixed]
  congr 1
  apply alloc.vec.Vec.ext
  rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.from_val, alloc.vec.Vec.from_val, UScalar.ofNatCore_val_eq]
  have e1 : (gs.take (k + 1) ++ p.functions.val.drop (k + 1)).take p.functions.val.length =
      gs.take (k + 1) ++ p.functions.val.drop (k + 1) :=
    List.take_of_length_le (by simp only [List.length_append, List.length_take, List.length_drop]; omega)
  have e2 : (gs.take k ++ p.functions.val.drop k).take p.functions.val.length =
      gs.take k ++ p.functions.val.drop k :=
    List.take_of_length_le (by simp only [List.length_append, List.length_take, List.length_drop]; omega)
  rw [e1, e2]
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  by_cases hj : j < k
  · rw [List.getElem?_append_left (by simp only [List.length_take]; omega), List.getElem?_append_left (by simp only [List.length_take]; omega)]
    simp [List.getElem?_take, hj, Nat.ne_of_gt hj, show j < k + 1 by omega]
  · by_cases hjk : j = k
    · subst hjk
      simp [List.getElem?_append_right, List.getElem?_append_left, List.getElem?_take, hk, hlen] <;> omega
    · rw [List.getElem?_append_right (by simp only [List.length_take]; omega), List.getElem?_append_right (by simp only [List.length_take]; omega)]
      simp only [List.length_take, List.getElem?_drop]
      have e1 : min (k + 1) gs.length = k + 1 := by omega
      have e2 : min k gs.length = k := by omega
      rw [e1, e2, if_neg (Ne.symm hjk)]
      congr 1
      omega

/-- **Every intermediate program of the lowering is in the domain**: replacing the functions one
by one by functions with checks moved keeps `programExt` defined. -/
theorem prefixed_lowers {p : ssa.SsaProgram} {gs : List ssa.SsaFunction}
    (hlen : gs.length = p.functions.val.length)
    (each : ∀ k (hk : k < p.functions.val.length),
      LowerRtPlacement.functionHeader (gs[k]'(by omega)) =
          LowerRtPlacement.functionHeader p.functions.val[k] ∧
        SameShape p.functions.val[k] (gs[k]'(by omega)) ∧
        RowsMovedChecks p.functions.val[k] (gs[k]'(by omega)) ∧
        SameBlockRows p.functions.val[k] (gs[k]'(by omega)) ∧
        (gs[k]'(by omega)).blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns =
          p.functions.val[k].blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns ∧
        WaitsLast (gs[k]'(by omega)) ∧
        ∀ e, handlerAt (gs[k]'(by omega)) e = handlerAt p.functions.val[k] e)
    {external : Exports} {source : FullSsa.Program} (lowered : programExt p external = some source) :
    ∀ k ≤ p.functions.val.length, ∃ target, programExt (prefixed p gs k) external = some target := by
  intro k
  induction k with
  | zero => intro _; exact ⟨source, by rw [prefixed_zero]; exact lowered⟩
  | succ k ih =>
    intro hk
    obtain ⟨mid, hmid⟩ := ih (by omega)
    obtain ⟨i, hi, step⟩ := prefixed_succ p gs hlen (k := k) (by omega)
    obtain ⟨header, same, rows, sameRows, makeFuns, waits, handlers⟩ := each k (by omega)
    have at_ : (prefixed p gs k).functions.val[i.val]? = some p.functions.val[k] := by
      rw [prefixed_val p gs k hlen (by omega), hi, List.getElem?_append_right (by simp only [List.length_take]; omega)]
      simp [List.getElem?_drop, show min k gs.length = k by omega]
    rw [step]
    exact replace_lowers_ext at_ header same rows sameRows waits handlers makeFuns hmid

/-- The last prefix is the lowered program. -/
theorem prefixed_all (p : ssa.SsaProgram) (low : lower_rt.LowProgram)
    (hlen : low.functions.val.length = p.functions.val.length) :
    prefixed p (low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa)) p.functions.val.length =
      BeamcProofs.Top.loweredProgram p low := by
  simp only [prefixed, BeamcProofs.Top.loweredProgram]
  congr 1
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.from_val, List.drop_length, List.append_nil]
  rw [List.take_of_length_le (by simp only [List.length_take, List.length_map]; omega)]
  exact List.take_of_length_le (by simp only [List.length_map]; omega)

/-- One certified-lowered function keeps its header, its shape, its rows up to checks and the
closures it builds. -/
theorem certified_function_shape {f withReds g : ssa.SsaFunction}
    (inserted : lower_rt.insert_cycle_reductions f = ok withReds)
    (rebuilt : LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok g)) :
    LowerRtPlacement.functionHeader g = LowerRtPlacement.functionHeader f ∧
      SameShape f g ∧ RowsMovedChecks f g ∧
      g.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns = f.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns := by
  have reds := LowerRtPlacement.insert_cycle_reductions_layout inserted
  have heap := LowerRtPlacement.rebuild_heap_checks_layout rebuilt
  obtain ⟨s1, r1⟩ := shape_of_layout .reductions reds
  obtain ⟨s2, r2⟩ := shape_of_layout .heap heap
  exact ⟨heap.1.trans reds.1, sameShape_trans s1 s2, rows_trans r1 r2,
    (makeFuns_of_layout heap.2).trans (makeFuns_of_layout reds.2)⟩

/-- **`lowLinks` in the certified build**: the lowered program, and every program on the way
(`prefixed_lowers`), translates under `programExt`, from `functionExtSome` (proved above for every
program). -/
theorem lowLinks_certified {p : ssa.SsaProgram} {target : Target}
    {mode : U64} {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    {external : Exports} {source : FullSsa.Program} (before : programExt p external = some source) :
    ∃ lowered, programExt (BeamcProofs.Top.loweredProgram p low) external = some lowered := by
  obtain ⟨all, _, hlen, each⟩ := lower_program_functions run
  have hlen' : (low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa)).length = p.functions.val.length := by simp [hlen]
  have shapes : ∀ k (hk : k < p.functions.val.length),
      LowerRtPlacement.functionHeader ((low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa))[k]'(by omega)) =
          LowerRtPlacement.functionHeader p.functions.val[k] ∧
        SameShape p.functions.val[k] ((low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa))[k]'(by omega)) ∧
        RowsMovedChecks p.functions.val[k] ((low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa))[k]'(by omega)) ∧
        SameBlockRows p.functions.val[k] ((low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa))[k]'(by omega)) ∧
        ((low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa))[k]'(by omega)).blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns =
          p.functions.val[k].blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns ∧
        WaitsLast ((low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa))[k]'(by omega)) ∧
        ∀ e, handlerAt ((low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa))[k]'(by omega)) e =
          handlerAt p.functions.val[k] e := by
    intro k hk
    have one := each k (by omega) hk
    obtain ⟨_, withReds, inserted, rebuilt, _⟩ := lower_function_certified cert one
    simp only [List.getElem_map]
    have inP : p.functions.val[k] ∈ p.functions.val := List.getElem_mem _
    obtain ⟨base, placed⟩ := exists_module_function_at inP
    obtain ⟨code, _, _⟩ := programExt_function_code before inP placed
    have waitsF := functionExtWaits _ code.lowered
    obtain ⟨h1, h2, h3, h4⟩ := certified_function_shape inserted rebuilt
    have sameRows := sameBlockRows_trans
      (sameBlockRows_of_layout .reductions (LowerRtPlacement.insert_cycle_reductions_layout inserted).2)
      (sameBlockRows_of_layout .heap (LowerRtPlacement.rebuild_heap_checks_layout rebuilt).2)
    exact ⟨h1, h2, h3, sameRows, h4, waitsLast_rebuilt rebuilt (waitsLast_inserted inserted waitsF),
      fun e => (heapHandlers rebuilt e).trans (handlers_inserted inserted e)⟩
  obtain ⟨lowered, h⟩ := prefixed_lowers hlen' shapes before p.functions.val.length le_rfl
  rw [prefixed_all p low hlen] at h
  exact ⟨lowered, h⟩

/-! ## `lowHop` in the certified build, on the reference translation -/

end DomainShape

end BeamcProofs.Sim.SsaToMach.LowerRtProgram
