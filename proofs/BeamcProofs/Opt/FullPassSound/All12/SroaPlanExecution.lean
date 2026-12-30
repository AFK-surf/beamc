import BeamcProofs.Opt.FullPassSound.All12.SroaPlanBegin
import BeamcProofs.Opt.FullPassSound.All12.SroaPlanPrefix
import BeamcProofs.Opt.FullPassSound.All12.SroaPlanInstall
import BeamcProofs.Opt.FullPassSound.All12.SroaPlanVerify
import BeamcProofs.Opt.FullPassSound.All12.SroaPlanVerifyOutput
import BeamcProofs.Opt.FullPassSound.All12.SroaPlanPre
import BeamcProofs.Opt.FullPassSound.All12.SroaPlanPost
import BeamcProofs.Opt.FullPassSound.All12.SroaPlanScalar
import BeamcProofs.Opt.FullPassSound.All12.SroaPlanFinish
import BeamcProofs.Opt.FullPassSound.All12.OptimizerFixture
import BeamcProofs.Opt.Extracted.SroaScopePlan
import BeamcProofs.Opt.Extracted.FinishForwarding
import BeamcProofs.Opt.Extracted.PipelineFinish

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted
open BeamcProofs.Ssa (bind_eq_ok)

theorem verified_input : Sroa.AllVerified input := by
  intro f member
  have same : f = sourceFunction := List.mem_singleton.mp member
  subst f
  refine ⟨source_code_verified, by decide, ?_⟩
  intro graph ran
  obtain ⟨expected, steps, fits⟩ := source_segments
  exact (ok_injective (ran.symm.trans steps)).symm ▸ fits

theorem slot_cases {fi : Usize} (inside : fi.val < output.functions.val.length) :
    fi = 0#usize ∨ fi = 1#usize := by
  change fi.val < 2 at inside
  by_cases zero : fi.val = 0
  · exact .inl (UScalar.eq_of_val_eq zero)
  · exact .inr (UScalar.eq_of_val_eq (by change fi.val = 1; omega))

private theorem round_step {round : U32} {fi next : Usize}
    (inside : fi < prepared.p.functions.len)
    (advance : fi + 1#usize = ok next)
    (pre : opt.scalar_pre output prepared.fx fi prepared.st = ok (output, prepared.fx, prepared.st))
    (spec : opt.scalar_spec prepared fi = ok prepared)
    (post : opt.scalar_post output prepared.fx fi prepared.st = ok (output, prepared.fx, prepared.st)) :
    opt.scalar_round_loop.body round prepared fi = ok (.cont (prepared, next)) := by
  have middle : (if round = 1#u32 then opt.scalar_spec prepared fi else ok prepared) = ok prepared := by
    split
    · exact spec
    · rfl
  change opt.scalar_pre prepared.p prepared.fx fi prepared.st =
    ok (prepared.p, prepared.fx, prepared.st) at pre
  simp only [opt.scalar_round_loop.body, ite_eq_left inside, pre, bind_ok]
  change (do
    let mid ← (if round = 1#u32 then opt.scalar_spec prepared fi else ok prepared)
    let (q, facts, stats) ← opt.scalar_post mid.p mid.fx fi mid.st
    let next ← fi + 1#usize
    ok (ControlFlow.cont ({ mid with p := q, fx := facts, st := stats }, next))) = _
  change opt.scalar_post prepared.p prepared.fx fi prepared.st =
    ok (prepared.p, prepared.fx, prepared.st) at post
  simp only [middle, bind_tc_eq, bind_ok, post, advance]

theorem stable_round {round : U32} : opt.scalar_round prepared round = ok prepared := by
  have first : opt.scalar_round_loop.body round prepared 0#usize = ok (.cont (prepared, 1#usize)) :=
    round_step (by change 0 < 2; decide) (KernelEval.k_add_usize _ _ _ rfl) pre_wrapper spec_wrapper post_wrapper
  have second : opt.scalar_round_loop.body round prepared 1#usize = ok (.cont (prepared, 2#usize)) :=
    round_step (by change 1 < 2; decide) (KernelEval.k_add_usize _ _ _ rfl) pre_worker spec_worker post_worker
  let body := fun (state : opt.OptRun × Usize) => opt.scalar_round_loop.body round state.1 state.2
  have oneStep {i j : Usize} (step : opt.scalar_round_loop.body round prepared i = ok (.cont (prepared, j))) :
      Aeneas.Std.loop body (prepared, i) = Aeneas.Std.loop body (prepared, j) := by
    rw [loop.eq_1]
    change Aeneas.Std.bind (opt.scalar_round_loop.body round prepared i) _ = _
    rw [step, bind_ok]
  have outside : ¬(2#usize : Usize) < prepared.p.functions.len := by change ¬ 2 < 2; decide
  unfold opt.scalar_round opt.scalar_round_loop
  rw [oneStep first, oneStep second, loop.eq_1]
  dsimp only [body]
  simp only [opt.scalar_round_loop.body, ite_eq_right outside, bind_ok]
  exact end_round_stable round

theorem rounds_run : opt.optimize_program_with_verify_loop prepared 0#u32 = ok prepared :=
  OptimizerFixture.threeRounds stable_round stable_round stable_round

private theorem output_slot {fi : Usize} {f : ssa.SsaFunction}
    (selected : output.functions.val[fi.val]? = some f) : f = wrapper ∨ f = worker := by
  rcases slot_cases (List.getElem?_eq_some_iff.mp selected).1 with rfl | rfl
  · exact .inl (Option.some.inj (selected.symm.trans rfl))
  · exact .inr (Option.some.inj (selected.symm.trans rfl))

theorem cleanup_stable {fi : Usize} {f g : ssa.SsaFunction}
    (selected : output.functions.val[fi.val]? = some f) (run : ValidatedSteps.CleansTo f g) : g = f := by
  rcases output_slot selected with rfl | rfl
  · exact ValidatedSteps.CleansTo.fixed core_cleanup_wrapper schedule_wrapper run
  · exact ValidatedSteps.CleansTo.fixed core_cleanup_worker schedule_worker run

theorem forward_reference {fi : Usize} {f : ssa.SsaFunction}
    (selected : output.functions.val[fi.val]? = some f) : ValidatedSteps.ForwardsTo f 0#u32 f := by
  rcases output_slot selected with rfl | rfl
  · exact ⟨_, _, forward_wrapper⟩
  · exact ⟨_, _, forward_worker⟩

private theorem no_counted_loops {f : ssa.SsaFunction}
    (scanned : (do
      let graph ← opt.cfg.build f
      let loops ← opt.cfg.natural_loops f graph
      let defs ← opt.cfg.def_sites f
      opt.spec.unroll_counted_loop0 f loops defs (alloc.vec.Vec.new _) 0#usize) =
        ok (alloc.vec.Vec.new _)) : FinishForwarding.NoCountedLoops f := by
  obtain ⟨graph, cfg, rest⟩ := (bind_eq_ok _ _ _).mp scanned
  obtain ⟨loops, natural, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨defs, sites, ran⟩ := (bind_eq_ok _ _ _).mp rest
  exact ⟨graph, loops, defs, cfg, natural, sites, ran⟩

theorem forward_static {fi : Usize} {f : ssa.SsaFunction}
    (selected : output.functions.val[fi.val]? = some f) : FinishForwarding.StaticInput f := by
  have empty : FinishForwarding.NoCountedLoops f := by
    rcases output_slot selected with rfl | rfl
    · exact no_counted_loops unroll_scan_wrapper
    · exact no_counted_loops unroll_scan_worker
  refine ⟨empty, ?_⟩
  rcases output_slot selected with rfl | rfl
  · exact remat_wrapper
  · exact remat_worker

theorem forward_stable {fi : Usize} {f g : ssa.SsaFunction} {n : U32}
    (selected : output.functions.val[fi.val]? = some f) (run : ValidatedSteps.ForwardsTo f n g) :
    n = 0#u32 ∧ g = f :=
  FinishForwarding.fixed (forward_reference selected) (forward_static selected) run

theorem finish_one_stable {fi : Usize} {f g : ssa.SsaFunction}
    (selected : output.functions.val[fi.val]? = some f)
    (run : ∃ st st', opt.finish_one f st = ok (g, st')) : g = f := by
  obtain ⟨cleaned, forwarded, _, first, forward, last⟩ := Pipeline.finish_one_stages run
  cases cleanup_stable selected first
  cases (forward_stable selected forward).2
  exact cleanup_stable selected last

end BeamcProofs.Opt.FullPassSound.SroaPlanExample
