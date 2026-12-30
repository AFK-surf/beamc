import BeamcProofs.Opt.Extracted.PipelineDriverProjection
import BeamcProofs.Opt.Extracted.RematConsts
import BeamcProofs.Opt.Extracted.ScheduleArithmetic
import BeamcProofs.Opt.Extracted.UnrollBitstring
import BeamcProofs.Opt.Extracted.DceStage
import BeamcProofs.Opt.Extracted.ValidatedSteps

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation (PairedReachable Relocation StateAgreement MatchStep observable_trace_refines_paired)
open FullPassSound.Gvn (RelatedExecution)

variable {World : Type} {runtime : Runtime World} {ctx : DriverProjection World}

/-- A local site's operands and control flow only need to correspond at
paired states reachable from the two actual driver entries. -/
structure ReachableSites (runtime : Runtime World) (source target : Program)
    (s₀ t₀ : State World)
    (Site : (State World → State World → Prop) → State World → State World → Prop) where
  related : State World → State World → Prop
  entry : related s₀ t₀
  atSite : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    related s t → Site related s t

structure RelocatedSites (runtime : Runtime World) (source target : Program)
    (s₀ t₀ : State World) (Site : Relocation → State World → State World → Prop) where
  layout : Relocation
  entry : StateAgreement layout s₀ t₀
  atSite : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    StateAgreement layout s t → Site layout s t

private theorem replaceFunction_twice (p : ssa.SsaProgram) (i : Usize) (f g : ssa.SsaFunction) :
    replaceFunction (replaceFunction p i f) i g = replaceFunction p i g := by
  unfold replaceFunction
  congr 1
  apply alloc.vec.Vec.ext
  simp [alloc.vec.Vec.set_val_eq, List.set_set]

private theorem replacement_selected {p : ssa.SsaProgram} {f : ssa.SsaFunction} {i : Usize}
    (read : p.functions.val[i.val]? = some f) (g : ssa.SsaFunction) :
    (replaceFunction p i g).functions.val[i.val]? = some g := by
  simp only [replaceFunction, alloc.vec.Vec.set_val_eq,
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]

private theorem dce_target_translation {p q : ssa.SsaProgram} {i : Usize} {edit : Dce.DceExecution p q i}
    (domain : Dce.DceInputDomain edit (ctx.program p))
    (source : CoreToFullSsa.program (funIndex := none) p (ctx.external p) = some (ctx.program p))
    (exports : ctx.external q = edit.edit.pcLayout.exports (ctx.external p)) :
    CoreToFullSsa.program (funIndex := none) q (edit.edit.pcLayout.exports (ctx.external p)) = some (ctx.program q) := by
  obtain ⟨target, lowered⟩ := edit.reference_lowering source domain.blocksFit domain.declarations
  have atProjection : CoreToFullSsa.program (funIndex := none) q (ctx.external q) = some target := by
    rw [exports]
    exact lowered
  rw [ctx.program_eq atProjection]
  exact lowered

structure DceSite (ctx : DriverProjection World) (runtime : Runtime World)
    {p q : ssa.SsaProgram} {i : Usize} (edit : Dce.DceExecution p q i) where
  domain : Dce.DceInputDomain edit (ctx.program p)
  source : CoreToFullSsa.program (funIndex := none) p (ctx.external p) = some (ctx.program p)
  targetExports : ctx.external q = edit.edit.pcLayout.exports (ctx.external p)
  exports : Gvn.ReferenceExternalEntries p (ctx.external p)
  entry : RelatedExecution
    (edit.reference domain (ctx.external p) source (dce_target_translation domain source targetExports) exports)
    runtime (ctx.initial p) (ctx.initial q)

/-- The DCE position in cleanup can use the checked omission shapes and
the two exported entries directly. -/
theorem DceSite.of_static {p q : ssa.SsaProgram} {i : Usize} {edit : Dce.DceExecution p q i}
    (checked : Dce.StaticInput edit (ctx.program p))
    (source : CoreToFullSsa.program (funIndex := none) p (ctx.external p) = some (ctx.program p))
    (targetExports : ctx.external q = edit.edit.pcLayout.exports (ctx.external p))
    (exports : Gvn.ReferenceExternalEntries p (ctx.external p))
    (call : ExportedCall) (process : Process World) {original optimized : Point}
    (valid : call.ValidFor (ctx.program p))
    (originalEntry : call.entry (ctx.program p) = some original)
    (optimizedEntry : call.entry (ctx.program q) = some optimized)
    (originalState : ctx.initial p = State.initial original process call.args)
    (optimizedState : ctx.initial q = State.initial optimized process call.args) :
    Nonempty (DceSite ctx runtime edit) := by
  have domain := checked.domain
  have lowered := dce_target_translation domain source targetExports
  have entry := (edit.reference domain (ctx.external p) source lowered exports).initial
    (runtime := runtime) call process valid originalEntry optimizedEntry
  rw [← originalState, ← optimizedState] at entry
  exact ⟨⟨domain, source, targetExports, exports, entry⟩⟩

private theorem dce_has_entry {f g : ssa.SsaFunction} (ran : opt.rewrite.dce f = ok g)
    (changed : f ≠ g) : ∃ entry, f.blocks.val[0]? = some entry := by
  cases blocks : f.blocks.val with
  | cons head rest => exact ⟨head, rfl⟩
  | nil =>
    obtain ⟨_, _, swept, _, ⟨sameLength, _⟩, compacted, header⟩ := InstDce.dce_sweep_stage ran
    have length := congrArg List.length (InstDce.parameter_rewrite_frame compacted)
    change (g.blocks.val.map _).length = (swept.val.map _).length at length
    simp only [List.length_map] at length
    have empty : g.blocks.val = [] := List.length_eq_zero_iff.mp (by
      rw [length, sameLength, blocks]
      rfl)
    have sameBlocks : g.blocks = f.blocks := alloc.vec.Vec.ext _ _ (empty.trans blocks.symm)
    exact (changed (by rw [header, sameBlocks])).elim

private theorem dce_function_refines {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction}
    (selected : p.functions.val[i.val]? = some f) (ran : opt.rewrite.dce f = ok g)
    (changed : f ≠ g)
    (sites : ∀ edit : Dce.DceExecution p (replaceFunction p i g) i,
      Nonempty (DceSite ctx runtime edit)) : Between runtime ctx.program ctx.initial p (replaceFunction p i g) := by
  obtain ⟨_, entry⟩ := dce_has_entry ran changed
  obtain ⟨edit⟩ := Dce.dce_execution selected entry ran
  obtain ⟨site⟩ := sites edit
  have target := dce_target_translation site.domain site.source site.targetExports
  obtain ⟨code⟩ := edit.selected_code site.source target
  exact refines_of_simulation
    ((edit.reference site.domain (ctx.external p) site.source target site.exports).simulationOfReplay
      (Dce.replay code)) site.entry

/-- Cleanup uses the exact unreachable-code, merge, and DCE edits. For the
scheduler, the local obligations refer to one actual adjacent arithmetic
swap, including the state reached at either order's overflow exit. -/
structure CleanupSites (ctx : DriverProjection World) (runtime : Runtime World)
    (p : ssa.SsaProgram) (i : Usize) : Prop where
  unreachable : ∀ {f g}, opt.rewrite.remove_unreachable f = ok g → f ≠ g →
    Nonempty (RelocatedSites runtime
      (ctx.program (replaceFunction p i f)) (ctx.program (replaceFunction p i g))
      (ctx.initial (replaceFunction p i f)) (ctx.initial (replaceFunction p i g))
      (ProgramSimulation.Site runtime (ctx.program (replaceFunction p i f))
        (ctx.program (replaceFunction p i g))))
  merge : ∀ {f g n}, opt.rewrite.merge_blocks f = ok (n, g) →
    Nonempty (RelocatedSites runtime
      (ctx.program (replaceFunction p i f)) (ctx.program (replaceFunction p i g))
      (ctx.initial (replaceFunction p i f)) (ctx.initial (replaceFunction p i g))
      (fun layout s t => ∀ output : MergeBlocks.Output f g n,
        MergeBlocks.Site runtime (ctx.program (replaceFunction p i f))
          (ctx.program (replaceFunction p i g)) layout output s t))
  dce : ∀ {f g} (edit : Dce.DceExecution (replaceFunction p i f)
      (replaceFunction (replaceFunction p i f) i g) i),
    Nonempty (DceSite ctx runtime edit)
  swap : ∀ {f g} (_edit : ScheduleArithmetic.Swap f g),
    Nonempty (ReachableSites runtime
      (ctx.program (replaceFunction p i f)) (ctx.program (replaceFunction p i g))
      (ctx.initial (replaceFunction p i f)) (ctx.initial (replaceFunction p i g))
      (fun related s t => MatchStep (step runtime (ctx.program (replaceFunction p i f))) related s
        (step runtime (ctx.program (replaceFunction p i g)) t)))

private theorem swap_history_refines {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction}
    (links : CleanupSites ctx runtime p i) (history : ScheduleArithmetic.History f g) :
    Between runtime ctx.program ctx.initial (replaceFunction p i f) (replaceFunction p i g) := by
  induction history with
  | refl => exact refines_refl runtime _ _
  | tail _ accepted ih =>
    obtain ⟨edit⟩ := accepted
    obtain ⟨sites⟩ := links.swap edit
    exact ih.trans ⟨observable_trace_refines_paired runtime _ _ sites.related _ _ sites.entry sites.atSite,
      fun _ _ _ done => NativeTco.matched_final_run sites.atSite ⟨[], [], .refl _, .refl _, rfl⟩ sites.entry done⟩

theorem cleanup_function_refines {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction}
    (selected : p.functions.val[i.val]? = some f) (ran : BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo f g)
    (sites : CleanupSites ctx runtime p i) :
    Between runtime ctx.program ctx.initial p (replaceFunction p i g) := by
  let program (fn : ssa.SsaFunction) := ctx.program (replaceFunction p i fn)
  let initial (fn : ssa.SsaFunction) := ctx.initial (replaceFunction p i fn)
  have result := cleanup_refines runtime ran program initial
    (unreachable := fun {before after} pass => by
      by_cases same : before = after
      · subst after
        exact refines_refl runtime _ _
      · obtain ⟨linked⟩ := sites.unreachable pass same
        exact RemoveUnreachable.semantic_refinement runtime pass linked.layout _ _ linked.entry
          (fun eq => False.elim (same eq.symm)) (fun _ => linked.atSite))
    (merge := fun pass => by
      obtain ⟨linked⟩ := sites.merge pass
      exact MergeBlocks.semantic_refinement runtime pass _ _ linked.layout _ _ linked.entry
        (fun rows s t reached related => linked.atSite s t reached related rows))
    (dce := fun {before after} pass => by
      by_cases same : before = after
      · subst after
        exact refines_refl runtime _ _
      · have refined := dce_function_refines (replacement_selected selected before) pass same
          (sites.dce (f := before) (g := after))
        simpa only [replaceFunction_twice] using refined)
    (schedule := fun outcome => by
      rcases outcome with ⟨_, pass⟩ | same | ⟨_, pass, _⟩
      · exact swap_history_refines sites (ScheduleArithmetic.schedule_history pass)
      · subst same
        exact refines_refl runtime _ _
      · exact swap_history_refines sites (ScheduleArithmetic.schedule_history pass))
  simpa only [program, initial, replaceFunction_self selected] using result

/-- The middle phase of `finish_one` composes the actual parameter edit,
unrolled groups and literal copies. Each certificate refers to the
intermediate program in which its instructions were installed. -/
structure FinishSites (ctx : DriverProjection World) (runtime : Runtime World)
    (p : ssa.SsaProgram) (i : Usize) : Prop where
  forward : ∀ {f g n}, ForwardRewrite.Forwarding f g n →
    Nonempty (ReachableSites runtime
      (ctx.program (replaceFunction p i f)) (ctx.program (replaceFunction p i g))
      (ctx.initial (replaceFunction p i f)) (ctx.initial (replaceFunction p i g))
      (ForwardRewrite.Site runtime (ctx.program (replaceFunction p i f)) (ctx.program (replaceFunction p i g))))
  integer : ∀ {f g c} (group : UnrollCounted.IntegerGroup f g c),
    Nonempty (UnrollSimulation.IntegerProjection runtime
      (ctx.program (replaceFunction p i f)) (ctx.program (replaceFunction p i g)) group
      (ctx.initial (replaceFunction p i f)) (ctx.initial (replaceFunction p i g)))
  bitstring : ∀ {f g c} (group : UnrollBitGuard.BitstringGroup f g c),
    Nonempty (UnrollBitstring.Projection runtime
      (ctx.program (replaceFunction p i f)) (ctx.program (replaceFunction p i g)) group
      (ctx.initial (replaceFunction p i f)) (ctx.initial (replaceFunction p i g)))
  remat : ∀ {f g n}, opt.rewrite.remat_consts f = ok (n, g) →
    Nonempty (ReachableSites runtime
      (ctx.program (replaceFunction p i f)) (ctx.program (replaceFunction p i g))
      (ctx.initial (replaceFunction p i f)) (ctx.initial (replaceFunction p i g))
      (RematConsts.Site runtime (ctx.program (replaceFunction p i f)) (ctx.program (replaceFunction p i g))))

theorem finish_function_refines {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction}
    (selected : p.functions.val[i.val]? = some f) (ran : ∃ st st', opt.finish_one f st = ok (g, st'))
    (cleanup : CleanupLink runtime ctx.program ctx.initial) (cover : f ≠ g → FinishSites ctx runtime p i) :
    Between runtime ctx.program ctx.initial p (replaceFunction p i g) := by
  by_cases unchanged : f = g
  · subst g
    rw [replaceFunction_self selected]
    exact refines_refl runtime _ _
  have sites := cover unchanged
  let program (fn : ssa.SsaFunction) := ctx.program (replaceFunction p i fn)
  let initial (fn : ssa.SsaFunction) := ctx.initial (replaceFunction p i fn)
  have result := finish_one_refines runtime ran program initial
    (cleanup := fun {before _} pass => by
      have refined := cleanup (replacement_selected selected before) pass
      simpa only [replaceFunction_twice] using refined)
    (forward := fun edit expanded outcome => by
      obtain ⟨edges⟩ := sites.forward edit
      refine ⟨edit.semantic_refinement runtime _ _ edges.related _ _ edges.entry (fun _ => edges.atSite),
        UnrollBitstring.semantic_refinement runtime expanded program initial sites.integer sites.bitstring, ?_⟩
      rcases outcome with ⟨_, copied⟩ | same | ⟨_, copied, _⟩
      · obtain ⟨literals⟩ := sites.remat copied
        exact RematConsts.semantic_refinement runtime copied _ _ literals.related _ _ literals.entry
          (fun _ _ _ _ _ _ _ _ _ => literals.atSite)
      · subst same
        exact refines_refl runtime _ _
      · obtain ⟨literals⟩ := sites.remat copied
        exact RematConsts.semantic_refinement runtime copied _ _ literals.related _ _ literals.entry
          (fun _ _ _ _ _ _ _ _ _ => literals.atSite))
  simpa only [program, initial, replaceFunction_self selected] using result

end BeamcProofs.Opt.Extracted.Pipeline
