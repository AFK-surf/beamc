import BeamcProofs.Sim.SsaToMach.LowerRtPreemption

namespace BeamcProofs.Sim.SsaToMach.LowerRtPlacement

open Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec
open BeamcProofs.Ssa (bind_eq_ok ppEdge ppReds)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.Extracted (loop_partial)
open BeamcProofs.Opt.Extracted.MergeBlocks (clone_function)
open CycleReductions (checked_reduction_certificate functionRankBound)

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

/-- Checks in `lower_split_function`, starting after wide operations have
already been split or ruled out. The heap-rebuild and literal-placement
steps enter through their block-count obligations. -/
structure CheckedLowering (split withReds rebuilt floated withHeap : ssa.SsaFunction) : Prop where
  shaped : lower_rt.verify_function_shape split = ok (.Ok ())
  inserted : lower_rt.insert_cycle_reductions split = ok withReds
  checkedReds : lower_rt.verify_cycle_reductions withReds = ok (.Ok ())
  rebuiltCount : rebuilt.blocks.val.length = withReds.blocks.val.length
  elided : lower_rt.elide_float_checks rebuilt = ok floated
  sunkCount : withHeap.blocks.val.length = floated.blocks.val.length
  checkedHeap : lower_rt.verify_cycle_reductions withHeap = ok (.Ok ())

theorem CheckedLowering.heap_block_count
    (checks : CheckedLowering split withReds rebuilt floated withHeap) :
    withHeap.blocks.val.length = withReds.blocks.val.length :=
  checks.sunkCount.trans ((elide_float_checks_block_count checks.elided).trans checks.rebuiltCount)

theorem CheckedLowering.certificate (checks : CheckedLowering split withReds rebuilt floated withHeap)
    (machine : Mach.RedsMachine)
    (projects : ∀ u v, machine.edge u v → ppEdge withHeap u v)
    (charges : ∀ u, ppReds withHeap u → machine.isRedsNode u) :
    Nonempty (Mach.ReductionCertificate machine (functionRankBound withHeap)) := by
  apply checked_reduction_certificate _ checks.checkedHeap machine projects charges
  rw [checks.heap_block_count, insert_cycle_reductions_block_count checks.inserted]
  exact LowerRtShape.function_vertex_bound checks.shaped

end BeamcProofs.Sim.SsaToMach.LowerRtPlacement
