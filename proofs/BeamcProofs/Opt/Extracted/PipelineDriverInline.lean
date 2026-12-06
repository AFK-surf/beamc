import BeamcProofs.Opt.Extracted.PipelineDriverProjection
import BeamcProofs.Opt.Extracted.BsmProgramInstantiation
import BeamcProofs.Opt.Extracted.BsmVerifyBridge
import BeamcProofs.Opt.Extracted.BsmFuncWfChain

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open ProgramSimulation (PairedReachable Relocation StateAgreement MatchStep observable_trace_refines_paired)

variable {World : Type} {runtime : Runtime World} {ctx : DriverProjection World}

/-- Evidence for the actual tail-call edit, including its entry relocation,
backedge arguments and any reduction charge inserted by production TCO. -/
structure TcoSites (ctx : DriverProjection World) (runtime : Runtime World)
    {p q : ssa.SsaProgram} {i : Usize} (output : TcoOutput p q i) where
  layout : Relocation
  entry : StateAgreement layout (ctx.initial p) (ctx.initial q)
  sites : ∀ s t,
    PairedReachable (step runtime (ctx.program p)) (step runtime (ctx.program q))
      (ctx.initial p) (ctx.initial q) s t →
    StateAgreement layout s t → NativeTco.NativeSite runtime (ctx.program p) (ctx.program q) output layout s t

theorem tco_function_refines {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {n : U32}
    (ran : opt.tco.tco p i facts = ok (n, q, next))
    (sites : ∀ output : TcoOutput p q i, Nonempty (TcoSites ctx runtime output)) :
    Between runtime ctx.program ctx.initial p q := by
  rcases tco_output ran with ⟨_, rfl, _⟩ | changed
  · exact refines_refl runtime _ _
  · obtain ⟨output⟩ := changed
    obtain ⟨site⟩ := sites output
    have matched (s t) (reached : PairedReachable
        (step runtime (ctx.program p)) (step runtime (ctx.program q)) (ctx.initial p) (ctx.initial q) s t)
        (related : StateAgreement site.layout s t) :
        MatchStep (step runtime (ctx.program p)) (StateAgreement site.layout) s
          (step runtime (ctx.program q) t) := (site.sites s t reached related).match related
    exact ⟨observable_trace_refines_paired runtime _ _ _ _ _ site.entry matched,
      fun _ _ _ done => NativeTco.matched_final_run matched ⟨[], [], .refl _, .refl _, rfl⟩ site.entry done⟩

theorem hoist_function_refines {p : ssa.SsaProgram} {f g : ssa.SsaFunction}
    {i : Usize} {facts next : opt.facts.Facts} {n : U32}
    (selected : p.functions.val[i.val]? = some f)
    (ran : opt.bsm.hoist_starts f facts i = ok (n, g, next))
    (site : ∀ {before after old new header} (edit : Bsm.Hoist before after old new i header),
      Nonempty (Bsm.Linked runtime
        (ctx.program (replaceFunction p i before)) (ctx.program (replaceFunction p i after))
        (ctx.initial (replaceFunction p i before)) (ctx.initial (replaceFunction p i after)) edit)) :
    Between runtime ctx.program ctx.initial p (replaceFunction p i g) := by
  have proof := Bsm.semantic_refinement runtime ran (fun fn => ctx.program (replaceFunction p i fn))
    (fun fn => ctx.initial (replaceFunction p i fn)) (fun edit => site edit)
  simpa only [replaceFunction_self selected] using proof

/-- Concrete `CoreToFullSsa.program` BSM function refinement: replaces `Bsm.Linked` with
purely static `HoistProgramWf` + `HoistBeforeSsaWf` + `HoistSourceStaticWf` quantified ONLY over
functions actually reachable along `Bsm.HoistChain f i` and non-entry headers `0 < header.val`. -/
theorem hoist_function_refines_closed {p : ssa.SsaProgram} {f g : ssa.SsaFunction}
    {i : Usize} {facts next : opt.facts.Facts} {n : U32}
    {external : Exports} {source target : Program} {sPt tPt : Point}
    (call : FullPassSound.ExportedCall) (process : Process World)
    (selected : p.functions.val[i.val]? = some f)
    (ran : BsmExt.opt.bsm.hoist_starts f facts i = ok (n, g, next))
    (sourceLink : CoreToFullSsa.program p external = some source)
    (targetLink : CoreToFullSsa.program (replaceFunction p i g) external = some target)
    (hs : call.entry source = some sPt)
    (ht : call.entry target = some tPt)
    (projs : ∀ fn, Bsm.HoistChain f i fn →
      ∃ code pt, CoreToFullSsa.program (replaceFunction p i fn) external = some code ∧
        call.entry code = some pt)
    (wf : ∀ {before after old new header} (edit : Bsm.Hoist before after old new i header),
      Bsm.HoistChain f i before →
      0 < header.val →
      Bsm.SoleUseAtStart before header edit.index edit.parameter →
      Bsm.HasContextEdge before edit.position edit.marks edit.incoming →
      Bsm.HoistProgramWf (replaceFunction p i before) i header before external ∧
      Bsm.HoistBeforeSsaWf edit ∧
      ∀ {src tgt : Program} (lay : Bsm.HoistExtProgramLayout src tgt edit),
        Nonempty (Bsm.HoistSourceStaticWf runtime lay)) :
    ForwardRewrite.Refines runtime source target
      (State.initial sPt process call.args) (State.initial tPt process call.args) := by
  let prog (fn : ssa.SsaFunction) : Program :=
    (CoreToFullSsa.program (replaceFunction p i fn) external).getD source
  let init (fn : ssa.SsaFunction) : State World :=
    State.initial ((call.entry (prog fn)).getD sPt) process call.args
  have hprogF : prog f = source := by
    simp only [prog, replaceFunction_self selected, sourceLink, Option.getD_some]
  have hprogG : prog g = target := by
    simp only [prog, targetLink, Option.getD_some]
  have hinitF : init f = State.initial sPt process call.args := by
    simp only [init, hprogF, hs, Option.getD_some]
  have hinitG : init g = State.initial tPt process call.args := by
    simp only [init, hprogG, ht, Option.getD_some]
  have href := (Bsm.semantic_refinement_ext_chain runtime ran prog init
    fun {before after _ _ header} edit hchain hpos hsole hctx => by
      obtain ⟨codeB, ptB, hcodeB, hptB⟩ := projs before hchain
      obtain ⟨codeA, ptA, hcodeA, hptA⟩ := projs after (.step hchain hpos edit hsole hctx)
      have hprogB : prog before = codeB := by simp only [prog, hcodeB, Option.getD_some]
      have hprogA : prog after = codeA := by simp only [prog, hcodeA, Option.getD_some]
      have hrepAt : (replaceFunction p i before).functions.val[i.val]? = some before := by
        simp only [replaceFunction, alloc.vec.Vec.set_val_eq]
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1]
      have hrepSet : replaceFunction (replaceFunction p i before) i after = replaceFunction p i after := by
        simp only [replaceFunction]
        congr 1
        apply alloc.vec.Vec.ext
        simp [alloc.vec.Vec.set_val_eq]
      obtain ⟨hpwf, hbwf, hswf⟩ := wf edit hchain hpos hsole hctx
      refine ⟨?_⟩
      simpa only [init, hprogB, hprogA, hptB, hptA, Option.getD_some] using
        Bsm.hoistConcrete_toLinked hrepAt edit hsole hcodeB (hrepSet ▸ hcodeA)
          hpwf hbwf (fun lay => Classical.choice (hswf lay)) call process hptB hptA).2
  simpa only [hprogF, hprogG, hinitF, hinitG] using href

/-- Front A-17: Concrete `CoreToFullSsa.program` BSM function refinement taking ONLY **initial**
`HoistProgramInitWf p i f external` AND **initial** `SsaFuncCoreWf f` (both propagated
automatically along `Bsm.HoistChain f i` via `hoistProgramWf_of_chain` and
`hoistChain_ssaFuncCoreWf`), plus `HoistSourceStaticRemaining` pinned to the **exact concrete
layout** produced by `hoistProgram_layout_and_link` (ZERO quantification over arbitrary layouts). -/
theorem hoist_function_refines_initWf {p : ssa.SsaProgram} {f g : ssa.SsaFunction}
    {i : Usize} {facts next : opt.facts.Facts} {n : U32}
    {external : Exports} {source target : Program} {sPt tPt : Point}
    (call : FullPassSound.ExportedCall) (process : Process World)
    (selected : p.functions.val[i.val]? = some f)
    (ran : BsmExt.opt.bsm.hoist_starts f facts i = ok (n, g, next))
    (sourceLink : CoreToFullSsa.program p external = some source)
    (targetLink : CoreToFullSsa.program (replaceFunction p i g) external = some target)
    (hs : call.entry source = some sPt)
    (ht : call.entry target = some tPt)
    (hinitWf : Bsm.HoistProgramInitWf p i f external)
    (hcoreWf : Bsm.SsaFuncCoreWf f)
    (hvtAll : ∀ {before after old new header} (edit : Bsm.Hoist before after old new i header),
      Bsm.HoistChain f i before → 0 < header.val →
      Bsm.SoleUseAtStart before header edit.index edit.parameter →
      Bsm.HasContextEdge before edit.position edit.marks edit.incoming →
      before.val_types.val.length + edit.incoming.val.length < 2 ^ 32)
    (projs : ∀ fn, Bsm.HoistChain f i fn →
      ∃ code pt, CoreToFullSsa.program (replaceFunction p i fn) external = some code ∧
        call.entry code = some pt)
    (wf : ∀ {before after old new header} (edit : Bsm.Hoist before after old new i header)
      (hchain : Bsm.HoistChain f i before)
      (hpos : 0 < header.val)
      (hsole : Bsm.SoleUseAtStart before header edit.index edit.parameter)
      (hctx : Bsm.HasContextEdge before edit.position edit.marks edit.incoming),
      ∃ (hsuccOk : ∀ (bU : Usize) (blk : ssa.SsaBlock), before.blocks.val[bU.val]? = some blk →
          ∃ succ, opt.cfg.block_succs before bU = ok succ),
        ∀ {src tgt : Program}
          (hcodeB : CoreToFullSsa.program (replaceFunction p i before) external = some src)
          (hcodeA : CoreToFullSsa.program (replaceFunction p i after) external = some tgt),
          have hrepAt : (replaceFunction p i before).functions.val[i.val]? = some before := by
            simp only [replaceFunction, alloc.vec.Vec.set_val_eq]
            rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1]
          have hrepSet : replaceFunction (replaceFunction p i before) i after = replaceFunction p i after := by
            simp only [replaceFunction]
            congr 1; apply alloc.vec.Vec.ext; simp [alloc.vec.Vec.set_val_eq]
          Nonempty (Bsm.HoistSourceStaticRemaining runtime
            (Bsm.hoistProgram_layout_and_link hrepAt edit hcodeB (hrepSet ▸ hcodeA)
              (Bsm.hoistProgramWf_of_chain selected hinitWf hchain hpos)
              (Bsm.hoistBeforeSsaWf_of_funcWf edit
                ((Bsm.hoistChain_ssaFuncCoreWf hcoreWf hvtAll hchain).toStaticWf hsuccOk)
                (hvtAll edit hchain hpos hsole hctx))).1)) :
    ForwardRewrite.Refines runtime source target
      (State.initial sPt process call.args) (State.initial tPt process call.args) := by
  let prog (fn : ssa.SsaFunction) : Program :=
    (CoreToFullSsa.program (replaceFunction p i fn) external).getD source
  let init (fn : ssa.SsaFunction) : State World :=
    State.initial ((call.entry (prog fn)).getD sPt) process call.args
  have hprogF : prog f = source := by
    simp only [prog, replaceFunction_self selected, sourceLink, Option.getD_some]
  have hprogG : prog g = target := by
    simp only [prog, targetLink, Option.getD_some]
  have hinitF : init f = State.initial sPt process call.args := by
    simp only [init, hprogF, hs, Option.getD_some]
  have hinitG : init g = State.initial tPt process call.args := by
    simp only [init, hprogG, ht, Option.getD_some]
  have href := (Bsm.semantic_refinement_ext_chain runtime ran prog init
    fun {before after _ _ header} edit hchain hpos hsole hctx => by
      obtain ⟨codeB, ptB, hcodeB, hptB⟩ := projs before hchain
      obtain ⟨codeA, ptA, hcodeA, hptA⟩ := projs after (.step hchain hpos edit hsole hctx)
      have hprogB : prog before = codeB := by simp only [prog, hcodeB, Option.getD_some]
      have hprogA : prog after = codeA := by simp only [prog, hcodeA, Option.getD_some]
      have hrepAt : (replaceFunction p i before).functions.val[i.val]? = some before := by
        simp only [replaceFunction, alloc.vec.Vec.set_val_eq]
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1]
      have hrepSet : replaceFunction (replaceFunction p i before) i after = replaceFunction p i after := by
        simp only [replaceFunction]
        congr 1; apply alloc.vec.Vec.ext; simp [alloc.vec.Vec.set_val_eq]
      obtain ⟨hsuccOk, hrem⟩ := wf edit hchain hpos hsole hctx
      refine ⟨?_⟩
      simpa only [init, hprogB, hprogA, hptB, hptA, Option.getD_some] using
        Bsm.hoistConcrete_toLinked_initWf hrepAt edit hsole hcodeB (hrepSet ▸ hcodeA)
          (Bsm.hoistProgramWf_of_chain selected hinitWf hchain hpos)
          ((Bsm.hoistChain_ssaFuncCoreWf hcoreWf hvtAll hchain).toStaticWf hsuccOk)
          (hvtAll edit hchain hpos hsole hctx) (Classical.choice (hrem hcodeB hcodeA))
          call process hptB hptA).2
  simpa only [hprogF, hprogG, hinitF, hinitG] using href

end BeamcProofs.Opt.Extracted.Pipeline
