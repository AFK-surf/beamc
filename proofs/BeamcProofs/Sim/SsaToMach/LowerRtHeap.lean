import BeamcProofs.Sim.SsaToMach.LowerRtPreemption

namespace BeamcProofs.Sim.SsaToMach.LowerRtPlacement

open Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec
open BeamcProofs.Ssa (bind_eq_ok ppEdge ppReds)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.Extracted (loop_partial)
open BeamcProofs.Opt.Extracted.MergeBlocks (clone_function)
open CycleReductions (checked_reduction_certificate functionRankBound)

/-- Production heap rebuilding computes the constant table and match-context
webs before invoking its extracted block writeback. Both analyses are the
existing Opt extractions of the same Rust functions. -/
noncomputable def rebuildHeapChecks (f : ssa.SsaFunction) :
    Aeneas.Std.Result (core.result.Result ssa.SsaFunction CompileError) := do
  let consts ← BeamcCore.Opt.lower_rt.const_table f
  let webs ← BeamcCore.Opt.lower_rt.bs_webs f
  lower_rt.rebuild_heap_checks_w f consts.deref webs

private theorem rebuild_heap_checks_w_block_count {input output : ssa.SsaFunction} {consts webs}
    (run : lower_rt.rebuild_heap_checks_w input consts webs = ok (.Ok output)) :
    output.blocks.val.length = input.blocks.val.length := by
  simp only [lower_rt.rebuild_heap_checks_w, clone_function, bind_ok] at run
  unfold lower_rt.rebuild_heap_checks_w_loop at run
  refine loop_partial _
    (fun (f, _) => f.blocks.val.length = input.blocks.val.length)
    (fun result => ∀ f, result = .Ok f → f.blocks.val.length = input.blocks.val.length)
    ?_ _ rfl _ run output rfl
  rintro ⟨f, cursor⟩ same
  constructor
  · intro result stopped output rfl
    simp only [lower_rt.rebuild_heap_checks_w_loop.body] at stopped
    split at stopped
    · obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp stopped
      obtain ⟨built, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      cases built with
      | Ok => simp [core.result.Result.Insts.CoreOpsTry.branch, bind_eq_ok] at rest
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
    · cases Result.ok_injective stopped
      exact same
  · rintro ⟨next, index⟩ advanced
    simp only [lower_rt.rebuild_heap_checks_w_loop.body] at advanced
    split at advanced
    · obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨built, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      cases built with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
      | Ok =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
        obtain ⟨⟨_, write⟩, opened, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨_, _, stored⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective stored))
        obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using same
    · cases Result.ok_injective advanced

theorem rebuild_heap_checks_block_count {input output : ssa.SsaFunction}
    (run : rebuildHeapChecks input = ok (.Ok output)) :
    output.blocks.val.length = input.blocks.val.length := by
  unfold rebuildHeapChecks at run
  obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, rebuilt⟩ := (bind_eq_ok _ _ _).mp rest
  exact rebuild_heap_checks_w_block_count rebuilt

/-- Applying the sorted literal moves changes only the instruction vectors
at existing block indices. The result holds for every successful plan. -/
theorem literal_placement_sink_block_count {input output : ssa.SsaFunction} {moves moved}
    (run : lower_rt.literal_placement.apply_moves input moves moved = ok output) :
    output.blocks.val.length = input.blocks.val.length := by
  unfold lower_rt.literal_placement.apply_moves at run
  obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp run
  split at rest
  · cases Result.ok_injective rest
    rfl
  · obtain ⟨⟨id, modAtom, funAtom, arity, conv, params, returns, blocks, values⟩, swept, result⟩ :=
      (bind_eq_ok _ _ _).mp rest
    cases Result.ok_injective result
    unfold lower_rt.literal_placement.apply_moves_loop at swept
    refine loop_partial _ (fun (f, _, _) => f.blocks.val.length = input.blocks.val.length)
      (fun (_, _, _, _, _, _, _, rows, _) => rows.val.length = input.blocks.val.length) ?_ _ rfl _ swept
    rintro ⟨f, cursor, index⟩ same
    constructor
    · intro completed stopped
      simp only [lower_rt.literal_placement.apply_moves_loop.body] at stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · cases Result.ok_injective stopped
        exact same
    · rintro ⟨next, following, slot⟩ advanced
      simp only [lower_rt.literal_placement.apply_moves_loop.body] at advanced
      split at advanced
      · obtain ⟨⟨_, write⟩, opened, rest⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨⟨_, _⟩, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨⟨_, write'⟩, reopened, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨_, _, stored⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective stored))
        obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ reopened
        obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using same
      · cases Result.ok_injective advanced

/-- Every update in the extracted float-check pass writes an existing
block slot. The returned block vector therefore has its original length. -/
theorem elide_float_checks_block_count {input output : ssa.SsaFunction}
    (run : lower_rt.elide_float_checks input = ok output) :
    output.blocks.val.length = input.blocks.val.length := by
  simp only [lower_rt.elide_float_checks, clone_function, bind_ok] at run
  obtain ⟨⟨id, modAtom, funAtom, arity, conv, params, returns, blocks, values⟩, swept, result⟩ :=
    (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective result
  unfold lower_rt.elide_float_checks_loop at swept
  refine loop_partial _ (fun (f, _) => f.blocks.val.length = input.blocks.val.length)
    (fun (_, _, _, _, _, _, _, rows, _) => rows.val.length = input.blocks.val.length) ?_ _ rfl _ swept
  rintro ⟨f, index⟩ same
  constructor
  · intro completed stopped
    simp only [lower_rt.elide_float_checks_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact same
  · rintro ⟨next, cursor⟩ advanced
    simp only [lower_rt.elide_float_checks_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨_, write⟩, opened, rest⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, stored⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective stored))
      obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using same
    · cases Result.ok_injective advanced

/-- The small-pool branch selects empty slices. Large-pool move planning
remains a separate obligation, with the actual extracted writeback recorded. -/
inductive LiteralPlacement : ssa.SsaFunction → ssa.SsaFunction → Prop where
  | small {f} : lower_rt.literal_placement.has_large_pool f = ok false → LiteralPlacement f f
  | large {input output} :
      lower_rt.literal_placement.has_large_pool input = ok true →
      (∃ moves moved, lower_rt.literal_placement.apply_moves input moves moved = ok output) →
      LiteralPlacement input output

theorem LiteralPlacement.applied (placement : LiteralPlacement input output) :
    ∃ moves moved, lower_rt.literal_placement.apply_moves input moves moved = ok output := by
  cases placement with
  | large _ written => exact written
  | small _ =>
    refine ⟨(alloc.vec.Vec.new _).deref, (alloc.vec.Vec.new _).deref, ?_⟩
    simp only [lower_rt.literal_placement.apply_moves,
      show core.slice.Slice.is_empty (alloc.vec.Vec.new (Usize × Usize × U32 × U32)).deref =
        ok true by rfl, bind_ok, ite_true]

/-- Checks in `lower_split_function`, starting after wide operations have
already been split or ruled out. Literal placement applies the planner's
moves with the extracted writeback. -/
structure CheckedLowering (split withReds rebuilt floated withHeap : ssa.SsaFunction) : Prop where
  shaped : lower_rt.verify_function_shape split = ok (.Ok ())
  inserted : lower_rt.insert_cycle_reductions split = ok withReds
  checkedReds : lower_rt.verify_cycle_reductions withReds = ok (.Ok ())
  rebuiltChecks : rebuildHeapChecks withReds = ok (.Ok rebuilt)
  elided : lower_rt.elide_float_checks rebuilt = ok floated
  sunk : LiteralPlacement floated withHeap
  checkedHeap : lower_rt.verify_cycle_reductions withHeap = ok (.Ok ())

theorem CheckedLowering.heap_block_count
    (checks : CheckedLowering split withReds rebuilt floated withHeap) :
    withHeap.blocks.val.length = withReds.blocks.val.length := by
  obtain ⟨_, _, sunk⟩ := checks.sunk.applied
  exact (literal_placement_sink_block_count sunk).trans
    ((elide_float_checks_block_count checks.elided).trans
      (rebuild_heap_checks_block_count checks.rebuiltChecks))

theorem CheckedLowering.certificate (checks : CheckedLowering split withReds rebuilt floated withHeap)
    (machine : Mach.RedsMachine)
    (projects : ∀ u v, machine.edge u v → ppEdge withHeap u v)
    (charges : ∀ u, ppReds withHeap u → machine.isRedsNode u) :
    Nonempty (Mach.ReductionCertificate machine (functionRankBound withHeap)) := by
  apply checked_reduction_certificate _ checks.checkedHeap machine projects charges
  rw [checks.heap_block_count, insert_cycle_reductions_block_count checks.inserted]
  exact LowerRtShape.function_vertex_bound checks.shaped

end BeamcProofs.Sim.SsaToMach.LowerRtPlacement
