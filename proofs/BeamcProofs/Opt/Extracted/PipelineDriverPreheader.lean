import BeamcProofs.Opt.Extracted.PipelineDriverFinish
import BeamcProofs.Opt.Extracted.SpecLoopProduction
import BeamcProofs.Opt.FullPassSound.Licm.Preheader

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open InstDceFull (writeArguments)
open BeamcProofs.Ssa (bind_eq_ok)
open FullPassSound.Licm (AppendedPreheader)
open ProgramSimulation (Relocation StateAgreement MatchStep Steps observable_trace_refines_paired)
open LiftCfgSimulation (ControlStep selectedEdge)

private theorem no_preheader_unchanged {p q : ssa.SsaProgram} {i h : Usize}
    {facts next : opt.facts.Facts} {body : opt.util.BitSet}
    (ran : opt.licm.preheader p i facts h body = ok (none, q, next)) : q = p := by
  unfold opt.licm.preheader at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨outside, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨empty, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  by_cases noPreds : empty = true
  · simp only [noPreds, ite_true] at ran
    cases ok_injective ran
    rfl
  · simp only [noPreds] at ran
    by_cases single : outside.len = 1#usize
    · simp only [single, ite_true] at ran
      obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
      obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
      obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
      obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
      obtain ⟨direct, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
      by_cases reused : direct = true
      · simp only [reused, ite_true] at ran
        cases ok_injective ran
      · simp only [reused] at ran
        by_cases first : h = 0#usize
        · simp only [first, ite_true] at ran
          cases ok_injective ran
          rfl
        · simp [first, bind_eq_ok] at ran
    · simp only [single, ite_false] at ran
      by_cases first : h = 0#usize
      · simp only [first, ite_true] at ran
        cases ok_injective ran
        rfl
      · simp [first, bind_eq_ok] at ran

/-- Entering the appended preheader matches the source transfer to the loop
header. The new jump then forwards the fresh parameters silently. -/
inductive PreheaderSite {World : Type} (runtime : Runtime World) (source target : Program)
    (layout : Relocation) {p q : ssa.SsaProgram} {i h ph : Usize} {facts next : opt.facts.Facts}
    {outside : alloc.vec.Vec U32} (edit : AppendedPreheader p q i h ph facts next outside)
    (s t : State World) : Prop where
  | aligned : ProgramSimulation.Site runtime source target layout s t →
      PreheaderSite runtime source target layout edit s t
  | enter {pred : U32} {sourceBase targetBase sourceCost targetCost : Nat}
      {s' t' : State World} :
      pred ∈ outside.val →
      s'.frame.point.pc = CoreToFullSsa.blockPc edit.source sourceBase h.val →
      t'.frame.point.pc = CoreToFullSsa.blockPc
        { edit.updated with blocks := edit.retargeted } targetBase ph.val →
      ControlStep runtime source s sourceCost s' →
      ControlStep runtime target t targetCost t' →
      StateAgreement layout s' t' → PreheaderSite runtime source target layout edit s t
  | forward {base : Nat} {entry : List ssa.ValId} {edge : Edge}
      {bindings : List (Nat × FullVal)} :
      t.frame.point.pc = CoreToFullSsa.blockPc { edit.updated with blocks := edit.retargeted } base ph.val →
      CoreToFullSsa.edge { edit.updated with blocks := edit.retargeted } base entry
        (UScalar.cast .U32 h) edit.fresh.val = some edge →
      CoreToFullSsa.codeAt target t = some (selectedEdge edge) →
      edge.arguments.mapM (fun (dst, operand) => (operand.read t.frame.regs).map (dst, ·)) = some bindings →
      (let written := (t.withRegs (writeArguments t.frame.regs bindings)).atPc edge.target
       let cost := if edge.target ≤ t.frame.point.pc then 1 else 0
       StateAgreement layout s { written with process := { written.process with
         reds := (BeamcProofs.Spec.charge runtime.sliceReds t.process.reds cost).2 } }) →
      PreheaderSite runtime source target layout edit s t

private theorem charge_is_silent (slice budget cost : Nat) :
    eraseInternalEvents (BeamcProofs.Spec.charge slice budget cost).1 = [] := by
  simpa only [LiftCfgSimulation.chargePath, List.append_nil] using
    UnrollSimulation.erase_charges slice budget [cost]

theorem PreheaderSite.matches {World : Type} {runtime : Runtime World} {source target : Program}
    {layout : Relocation} {p q : ssa.SsaProgram} {i h ph : Usize} {facts next : opt.facts.Facts}
    {outside : alloc.vec.Vec U32} {edit : AppendedPreheader p q i h ph facts next outside}
    {s t : State World} (site : PreheaderSite runtime source target layout edit s t)
    (related : StateAgreement layout s t) :
    MatchStep (step runtime source) (StateAgreement layout) s (step runtime target t) := by
  cases site with
  | aligned atSite => exact atSite.match_step related
  | enter _ _ _ left right landed =>
    rw [right.step_eq]
    exact ⟨_, _, by simpa only [List.append_nil] using Steps.next left.step_eq (.refl _),
      (charge_is_silent _ _ _).trans (charge_is_silent _ _ _).symm, landed⟩
  | forward _ _ placed read landed =>
    have transfer := LiftCfgSimulation.control_edge_step runtime target t
      (yes := _) (no := _) (choose := true) placed rfl read
    rw [transfer.step_eq]
    exact ⟨[], _, .refl _, (charge_is_silent _ _ _).symm, landed⟩

theorem spec_preparation_refines {World : Type} {ctx : DriverProjection World} {runtime : Runtime World}
    {p q : ssa.SsaProgram} {i h : Usize} {facts next : opt.facts.Facts}
    (prepared : SpecLoop.Preparation p q i h facts next)
    (sites : ∀ {ph outside} (edit : AppendedPreheader p q i h ph facts next outside),
      Nonempty (RelocatedSites runtime (ctx.program p) (ctx.program q) (ctx.initial p) (ctx.initial q)
        (fun layout s t => PreheaderSite runtime (ctx.program p) (ctx.program q) layout edit s t))) :
    Between runtime ctx.program ctx.initial p q := by
  cases found : prepared.preheader with
  | none =>
    have same := no_preheader_unchanged (found ▸ prepared.preparedBy)
    subst q
    exact refines_refl runtime _ _
  | some ph =>
    obtain ⟨_, _, _, _, _, _, actual⟩ := FullPassSound.Licm.production_preheader
      (found ▸ prepared.preparedBy)
    cases actual with
    | reuse _ _ _ _ _ _ _ _ _ same _ =>
      subst q
      exact refines_refl runtime _ _
    | append appended =>
      obtain ⟨edit⟩ := appended
      obtain ⟨linked⟩ := sites edit
      have matching s t reached agreement := (linked.atSite s t reached agreement).matches agreement
      exact ⟨observable_trace_refines_paired runtime _ _ _ _ _ linked.entry matching,
        fun _ _ _ done => NativeTco.matched_final_run matching ⟨[], [], .refl _, .refl _, rfl⟩ linked.entry done⟩

end BeamcProofs.Opt.Extracted.Pipeline
