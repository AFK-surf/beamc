import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary
import BeamcProofs.Opt.Extracted.InlineRefinement
import BeamcProofs.Opt.Extracted.InlineResolveRefinement
import BeamcProofs.Opt.Extracted.NativeTco
import BeamcProofs.Opt.Extracted.BsmRefinement
import BeamcProofs.Opt.Extracted.BsmProgramInstantiation
import BeamcProofs.Opt.Extracted.BsmVerifyBridge
import BeamcProofs.Opt.Extracted.BsmFuncWfChain
import BeamcProofs.Opt.Extracted.PipelineDriverInline
import BeamcProofs.Opt.Extracted.SroaRefinement
import BeamcProofs.Opt.Extracted.SroaPhisRefinement
import BeamcProofs.Opt.Extracted.DualAbiRefinement
import BeamcProofs.Opt.Extracted.SpecretRefinement
import BeamcProofs.Opt.Extracted.SpecLoopRefinement
import BeamcProofs.Opt.Extracted.UnboxRefinement
import BeamcProofs.Opt.Extracted.UnboxScalarRefinement
import BeamcProofs.Opt.Extracted.SinkSimulation
import BeamcProofs.Opt.Extracted.EscapeRefinement
import BeamcProofs.Opt.Extracted.CanonCmpsRefinement
import BeamcProofs.Opt.Extracted.LocalFixpointRefinement
import BeamcProofs.Opt.Extracted.RemoveUnreachable
import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Opt.Extracted.UnrollSimulation

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted

/-- Lift the extracted production `opt.inline.inline_site` refinement into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofInline {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts facts' : opt.facts.Facts} {key : opt.inline.InlineKey}
    (run : opt.inline.inline_site p facts key = ok (true, q, facts'))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ related : State World → State World → Prop,
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          ∀ out : InlineSite.Production p q facts facts' key, ∀ u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v → InlineRefinement.Site runtime source target out related u v)
    (progress : StageProgress contract source target) :
    ProductionOptStage contract source target :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨related, entry, cover⟩ := links runtime valid linked call process validCall ht hs
    exact InlineRefinement.semantic_refinement runtime run source target _ _ related entry cover) progress

/-- Lift the extracted production `opt.tco.tco` refinement (`NativeTco`) into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofNativeTco {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts} {count : U32}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    {external : Exports} {source target : FullSsa.Program}
    (sourceLink : CoreToFullSsa.program p external = some source)
    (targetLink : CoreToFullSsa.program q external = some target)
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ layout : ProgramSimulation.Relocation,
          ProgramSimulation.StateAgreement layout
            (State.initial s process call.args) (State.initial t process call.args) ∧
          (q = p → State.initial s process call.args = State.initial t process call.args) ∧
          ∀ (output : TcoOutput p q fi) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement layout u v →
            NativeTco.NativeSite runtime source target output layout u v)
    (progress : StageProgress contract source target) :
    ProductionOptStage contract source target :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨layout, start, identity, covered⟩ := links runtime valid linked call process validCall ht hs
    exact NativeTco.tco_semantic_refinement runtime run sourceLink targetLink layout _ _ start identity covered) progress

/-- Lift the extracted production `opt.bsm.hoist_starts` refinement into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofBsm {contract : ProgramPassContract}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → FullSsa.Program)
    (boundary : StageBoundary (program before) (program after))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program before).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program before) →
        call.entry (program after) = some t → call.entry (program before) = some s →
        ∃ entry : ssa.SsaFunction → State World,
          entry before = State.initial s process call.args ∧
          entry after = State.initial t process call.args ∧
          ∀ {f g fx gx h} (edit : Bsm.Hoist f g fx gx fi h),
            Nonempty (Bsm.Linked runtime (program f) (program g) (entry f) (entry g) edit))
    (progress : StageProgress contract (program before) (program after)) :
    ProductionOptStage contract (program before) (program after) :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨entry, hBefore, hAfter, link⟩ := links runtime valid linked call process validCall ht hs
    rw [← hBefore, ← hAfter]
    exact Bsm.semantic_refinement runtime run program entry link) progress

/-- **Single-Edit Infinite-Trace Refinement from `Bsm.WholeFunctionLink` (closes Carbon #497 P2-1):**
Uses `WholeFunctionSite.stepProgress` with the 2-valued rank `if Nonempty (InsertedAt target t edit) then 1 else 0`
to discharge `InfiniteTraceRefinesAt` constructively with ZERO caller-supplied rank or `PairedStepProgress`! -/
theorem bsmWholeFunctionLink_infinite {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Bsm.Hoist before after facts next fi h}
    {hsole : Bsm.SoleUseAtStart before h edit.index edit.parameter}
    (wf : Bsm.WholeFunctionLink runtime source target s₀ t₀ edit hsole) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ := by
  classical
  let rank : State World → State World → Nat := fun t _ =>
    if Nonempty (Bsm.InsertedAt target t edit) then 1 else 0
  refine infinite_refines_of_paired_stutter (rank := rank) wf.entry ?_
  intro s t hreach hrel output t' ht
  rcases (wf.classify s t hreach hrel).stepProgress ht with
    ⟨first, mid, rest, nextS, h1, h2, hobs, hrel'⟩ | ⟨rfl, hrel', hIns, hNotIns⟩
  · obtain ⟨m, seg⟩ := steps_to_segment h2
    exact ⟨m + 1, first ++ rest, nextS, Segment.cons h1 seg, hrel', hobs, fun h0 => by omega⟩
  · refine ⟨0, [], s, .nil s, hrel', rfl, fun _ => ?_⟩
    simp only [rank, hIns, hNotIns, ↓reduceIte]
    omega

/-- **Multi-Step Infinite-Trace Refinement along `BsmExt.opt.bsm.hoist_starts` (`bsmExt_infinite_chain`):**
Composes `bsmWholeFunctionLink_infinite` across every accepted rewrite in `BsmExt.opt.bsm.hoist_starts`
via `infinite_refines_trans` and `InfiniteTraceRefines.refl`, closing Carbon #497 P2-1. -/
theorem bsmExt_infinite_chain {World : Type} (runtime : Runtime World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → FullSsa.Program) (entry : ssa.SsaFunction → State World)
    (link : ∀ {f g fx gx h} (edit : Bsm.Hoist f g fx gx fi h),
      Bsm.HoistChain before fi f → 0 < h.val →
      (hsole : Bsm.SoleUseAtStart f h edit.index edit.parameter) →
      Bsm.HasContextEdge f edit.position edit.marks edit.incoming →
      Nonempty (Bsm.WholeFunctionLink runtime (program f) (program g) (entry f) (entry g) edit hsole)) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (program after))
      (FullSsa.step runtime (program before)) (entry after) (entry before) := by
  suffices hres : Bsm.HoistChain before fi after ∧
      InfiniteTraceRefinesAt (FullSsa.step runtime (program after))
        (FullSsa.step runtime (program before)) (entry after) (entry before) from hres.2
  unfold BsmExt.opt.bsm.hoist_starts at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, pass, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  unfold BsmExt.opt.bsm.hoist_starts_loop at pass
  refine BeamcProofs.Opt.Extracted.loop_partial _
    (fun (f, _, _, h) =>
      0 < h.val ∧ Bsm.HoistChain before fi f ∧
      InfiniteTraceRefinesAt (FullSsa.step runtime (program f))
        (FullSsa.step runtime (program before)) (entry f) (entry before))
    (fun (id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt, _, _) =>
      let f : ssa.SsaFunction := ⟨id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt⟩
      Bsm.HoistChain before fi f ∧
      InfiniteTraceRefinesAt (FullSsa.step runtime (program f))
        (FullSsa.step runtime (program before)) (entry f) (entry before))
    ?_ _ ⟨by decide, .refl, InfiniteTraceRefines.refl _ _⟩ _ pass
  rintro ⟨f, fx, n, h⟩ ⟨hpos, hchain, prior⟩
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _⟩ stop
    simp only [BsmExt.opt.bsm.hoist_starts_loop.body] at stop
    split at stop
    · simp [BeamcProofs.Ssa.bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact ⟨hchain, prior⟩
  · rintro ⟨g, gx, count, j⟩ step
    simp only [BsmExt.opt.bsm.hoist_starts_loop.body] at step
    split at step
    · obtain ⟨⟨changed, _, _⟩, edit, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, hinc, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have hjPos : 0 < j.val := by
        have := BeamcProofs.Ssa.add1_ok _ _ hinc
        omega
      rcases Bsm.hoist_one_ext edit with ⟨_, rfl, _⟩ | ⟨_, _, out, hsole, hctx⟩
      · exact ⟨hjPos, hchain, prior⟩
      · obtain ⟨wf⟩ := link out hchain hpos hsole hctx
        exact ⟨hjPos, .step hchain hpos out hsole hctx,
          infinite_refines_trans (bsmWholeFunctionLink_infinite wf) prior⟩
    · cases Result.ok_injective step

/-- Lift the extracted production `BsmExt.opt.bsm.hoist_starts` refinement into a
`ProductionOptStage` directly on concrete `CoreToFullSsa.program (Pipeline.replaceFunction p fi ·) external`:
- Takes BOTH `HoistProgramInitWf` AND `SsaFuncCoreWf before` **ONLY ONCE on the initial function `before`**
  (propagated automatically along `Bsm.HoistChain before fi` via `hoistProgramWf_of_chain` and
  `hoistChain_ssaFuncCoreWf`, with `block_succs` totality discharged constructively via
  `block_succs_ok_of_coreWf` — ZERO per-step `hsuccOk`);
- Discharges ALL 7 structural/semantic fields of `HoistSourceStaticWf` (`uniqueDefEntry`,
  `uniqueDefNonStart`, `externalEntry`, `externalStackPres`, `selfExportsArity`, `selfFunsArity`,
  `selfLocalTarget`) constructively from `CoreToFullSsa.program` + `ProgramReplaceInfo`, and
  propagates pure-SSA `HoistSsaAvailability` automatically along `Bsm.HoistChain` via
  `hoistChain_ssaAvailability` (requiring ONLY **initial** `havail : Bsm.HoistSsaAvailability before` —
  ZERO per-step `havail`, ZERO per-step `hsuccOk`, ZERO per-step `wf`);
- Discharges `StageProgress` + `PreemptionCertificate` **100% automatically** via
  `StageProgress.ofCoreLowering targetLink` + `bsmExt_infinite_chain` (closing Carbon #497 P2-1
  with ZERO caller-supplied `PairedStepProgress` or `rank`). -/
theorem ProductionOptStage.ofBsmConcrete {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    {external : Exports} {source target : FullSsa.Program}
    (selected : p.functions.val[fi.val]? = some before)
    (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (sourceLink : CoreToFullSsa.program p external = some source)
    (targetLink : CoreToFullSsa.program (Pipeline.replaceFunction p fi after) external = some target)
    (hinitWf : Bsm.HoistProgramInitWf p fi before external)
    (hcoreWf : Bsm.SsaFuncCoreWf before)
    (hvtAll : ∀ {f g fx gx h} (edit : Bsm.Hoist f g fx gx fi h),
      Bsm.HoistChain before fi f → 0 < h.val →
      Bsm.SoleUseAtStart f h edit.index edit.parameter →
      Bsm.HasContextEdge f edit.position edit.marks edit.incoming →
      f.val_types.val.length + edit.incoming.val.length < 2 ^ 31)
    (havail : Bsm.HoistSsaAvailability before)
    (boundary : StageBoundary source target)
    (projs : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source →
        call.entry target = some t → call.entry source = some s →
        ∀ fn, Bsm.HoistChain before fi fn →
          ∃ code pt, CoreToFullSsa.program (Pipeline.replaceFunction p fi fn) external = some code ∧
            call.entry code = some pt) :
    ProductionOptStage contract source target :=
  .ofRefines boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      have hproj := projs runtime valid linked call process validCall ht hs
      exact Pipeline.hoist_function_refines_initWf (runtime := runtime) call process selected run
        sourceLink targetLink hs ht hinitWf hcoreWf hvtAll hproj havail)
    (StageProgress.ofCoreLowering targetLink
      (fun {World} runtime valid linked call process {t s} validCall ht hs => by
        have hproj := projs runtime valid linked call process validCall ht hs
        let prog (fn : ssa.SsaFunction) : FullSsa.Program :=
          (CoreToFullSsa.program (Pipeline.replaceFunction p fi fn) external).getD source
        let init (fn : ssa.SsaFunction) : State World :=
          State.initial ((call.entry (prog fn)).getD s) process call.args
        have hprogB : prog before = source := by
          simp only [prog, Pipeline.replaceFunction_self selected, sourceLink, Option.getD_some]
        have hprogA : prog after = target := by
          simp only [prog, targetLink, Option.getD_some]
        have hinitB : init before = State.initial s process call.args := by
          simp only [init, hprogB, hs, Option.getD_some]
        have hinitA : init after = State.initial t process call.args := by
          simp only [init, hprogA, ht, Option.getD_some]
        have hinf := bsmExt_infinite_chain runtime run prog init
          fun {f g _ _ h} edit hchain hpos hsole hctx => by
            obtain ⟨codeB, ptB, hcodeB, hptB⟩ := hproj f hchain
            obtain ⟨codeA, ptA, hcodeA, hptA⟩ := hproj g (.step hchain hpos edit hsole hctx)
            have hprogF : prog f = codeB := by simp only [prog, hcodeB, Option.getD_some]
            have hprogG : prog g = codeA := by simp only [prog, hcodeA, Option.getD_some]
            have hrepAt : (Pipeline.replaceFunction p fi f).functions.val[fi.val]? = some f := by
              simp only [Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq]
              rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1]
            have hrepSet : Pipeline.replaceFunction (Pipeline.replaceFunction p fi f) fi g =
                Pipeline.replaceFunction p fi g := by
              simp only [Pipeline.replaceFunction]
              congr 1; apply alloc.vec.Vec.ext; simp [alloc.vec.Vec.set_val_eq]
            have hvt32 : f.val_types.val.length + edit.incoming.val.length < 2 ^ 32 := by
              have := hvtAll edit hchain hpos hsole hctx; omega
            refine ⟨?_⟩
            simpa only [init, hprogF, hprogG, hptB, hptA, Option.getD_some] using
              Bsm.hoistConcrete_wholeFunctionLink_initWf hrepAt edit hsole hcodeB (hrepSet ▸ hcodeA)
                (Bsm.hoistProgramWf_of_chain selected hinitWf hchain hpos)
                (Bsm.hoistChain_ssaFuncCoreWf hcoreWf hvtAll hchain).toStaticWf
                hvt32 (Bsm.hoistChain_ssaAvailability hcoreWf hvtAll havail hchain) call process hptB hptA
        simpa only [hprogB, hprogA, hinitB, hinitA] using hinf))

/-- **Verified-Entry BSM Production Stage (`ProductionOptStage.ofBsmVerified`):**
Direct zero-interface lift from `ssa.verify.verify_code before = ok 0#u8` and
`CoreToFullSsa.program p external = some source` into a full `ProductionOptStage`
(finite + infinite trace refinement + preemption certificate):
- Discharges `HoistSsaAvailability before` directly via `Bsm.HoistSsaAvailability.ofVerifyCode'`
  (zero `SegGraphSound`, zero manual dominance hypotheses);
- Discharges `SsaFuncCoreWf before` directly via `Bsm.SsaFuncCoreWf.ofVerifyCodeAndProgram`
  (zero manual `noSwitch`, zero manual `edgeArgTypes` / `edgesInBounds`);
- Discharges `StageProgress` + `PreemptionCertificate` via `ProductionOptStage.ofBsmConcrete`. -/
theorem ProductionOptStage.ofBsmVerified {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    {external : Exports} {source target : FullSsa.Program}
    (selected : p.functions.val[fi.val]? = some before)
    (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (sourceLink : CoreToFullSsa.program p external = some source)
    (targetLink : CoreToFullSsa.program (Pipeline.replaceFunction p fi after) external = some target)
    (hverify : ssa.verify.verify_code before = ok 0#u8)
    (hblocksBound : before.blocks.val.length < 2 ^ 32)
    (hvalTypesBound : before.val_types.val.length < 2 ^ 31)
    (hinstrBound : (before.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (huniqueDef : ∀ v b1 p1 b2 p2,
      Bsm.SsaDefSiteAt before v b1 p1 → Bsm.SsaDefSiteAt before v b2 p2 → b1 = b2 ∧ p1 = p2)
    (hdefsInBounds : ∀ v b pos, Bsm.SsaDefSiteAt before v b pos → v.val < before.val_types.val.length)
    (hbsm : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat)
      (dsts args : alloc.vec.Vec ssa.ValId) (fail : ssa.BlockId) (res param : ssa.ValId),
      before.blocks.val[b]? = some blk →
      blk.instrs.val[row]? = some (.Prim dsts .BsStartMatch args (some fail)) →
      dsts.val[0]? = some res → args.val[0]? = some param →
      before.val_types.val[res.val]? = some .Term ∧ before.val_types.val[param.val]? = some .Term)
    (huses : ∀ (b : Nat) (blk : ssa.SsaBlock), before.blocks.val[b]? = some blk →
      (∀ ins ∈ blk.instrs.val,
        ∃ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us ∧
          ∀ u ∈ us.val, u.val < before.val_types.val.length) ∧
      (∃ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us ∧
        ∀ u ∈ us.val, u.val < before.val_types.val.length))
    (hnonDefInstrsBound : ∀ (b : Nat) (blk : ssa.SsaBlock), before.blocks.val[b]? = some blk →
      (blk.instrs.val.filter (fun ins => (Bsm.allInstrDests ins).isEmpty)).length + 2 ≤ 2 ^ 31)
    (hinitWf : Bsm.HoistProgramInitWf p fi before external)
    (hvtAll : ∀ {f g fx gx h} (edit : Bsm.Hoist f g fx gx fi h),
      Bsm.HoistChain before fi f → 0 < h.val →
      Bsm.SoleUseAtStart f h edit.index edit.parameter →
      Bsm.HasContextEdge f edit.position edit.marks edit.incoming →
      f.val_types.val.length + edit.incoming.val.length < 2 ^ 31)
    (boundary : StageBoundary source target)
    (projs : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (_ : Process World) {t s : Point},
        call.ValidFor source →
        call.entry target = some t → call.entry source = some s →
        ∀ fn, Bsm.HoistChain before fi fn →
          ∃ code pt, CoreToFullSsa.program (Pipeline.replaceFunction p fi fn) external = some code ∧
            call.entry code = some pt) :
    ProductionOptStage contract source target :=
  ProductionOptStage.ofBsmConcrete selected run sourceLink targetLink hinitWf
    (Bsm.SsaFuncCoreWf.ofVerifyCodeAndProgram selected sourceLink hverify hblocksBound
      huniqueDef hdefsInBounds hbsm huses hvalTypesBound hnonDefInstrsBound)
    hvtAll
    (Bsm.HoistSsaAvailability.ofVerifyCode' hverify hinstrBound)
    boundary projs

/-- Lift the extracted production `opt.sroa.sroa` refinement into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofSroa {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
    (program : ssa.SsaProgram → FullSsa.Program)
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          ∀ {before after fi arity} (out : Sroa.AppliedOne before after fi arity),
            Nonempty (Sroa.ApplicationLink runtime (program before) (program after)
              (initial before) (initial after) out))
    (progress : StageProgress contract (program p) (program q)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
    rw [← hP, ← hQ]
    exact Sroa.semantic_refinement runtime run program initial link) progress

/-- Lift the extracted production `opt.sroa.sroa_phis` refinement into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofSroaPhis {contract : ProgramPassContract}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.sroa.sroa_phis p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → FullSsa.Program)
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          ∀ {before after : ssa.SsaProgram} {known updated : opt.facts.Facts}
            (edit : SroaPhis.Round fi before after known updated),
            Nonempty (SroaPhis.Linked runtime (program before) (program after)
              (initial before) (initial after) edit))
    (progress : StageProgress contract (program p) (program q)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
    rw [← hP, ← hQ]
    exact SroaPhis.semantic_refinement runtime run program initial link) progress

/-- Lift the extracted production `opt.dualabi.dual_abi` refinement into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofDualAbi {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {marked finalMarks : opt.util.BitSet} {ws : Slice witness.FuncTypeWitness}
    {specs : alloc.vec.Vec opt.dualabi.Spec}
    (run : opt.dualabi.dual_abi p facts ws marked = ok (specs, q, updated, finalMarks))
    (program : ssa.SsaProgram → FullSsa.Program)
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          ∀ {before after known w wid}, opt.dualabi.valid before known w = ok true →
            DualAbi.Specialized before after (UScalar.cast .Usize w.func) wid
              w.param_types.deref w.ret_types.deref →
            Nonempty (DualAbi.Linked runtime (program before) (program after)
              (initial before) (initial after)))
    (progress : StageProgress contract (program p) (program q)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
    rw [← hP, ← hQ]
    exact DualAbi.semantic_refinement runtime run program initial link) progress

/-- Lift the extracted production `opt.dualabi.redirect_all` refinement into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofDualAbiRedirect {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {specs : Slice opt.dualabi.Spec}
    (run : opt.dualabi.redirect_all p facts specs = ok (q, updated))
    (program : ssa.SsaProgram → FullSsa.Program)
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          ∀ {before after : ssa.SsaProgram} {caller spec boxed},
            DualAbi.CallerSequence caller spec boxed before.functions after.functions →
            Nonempty (DualAbi.Linked runtime (program before) (program after)
              (initial before) (initial after)))
    (progress : StageProgress contract (program p) (program q)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
    rw [← hP, ← hQ]
    exact DualAbi.redirect_semantic_refinement runtime run program initial link) progress

/-- Lift the extracted production `opt.specret.spec_return` refinement into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofSpecret {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {wi si : Usize} {facts updated : opt.facts.Facts}
    (run : opt.specret.spec_return p facts wi = ok (some si, q, updated))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ related : State World → State World → Prop,
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          ∀ out : Specret.Production p q wi si, ∀ u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v → Specret.Site runtime source target out related u v)
    (progress : StageProgress contract source target) :
    ProductionOptStage contract source target :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨related, entry, cover⟩ := links runtime valid linked call process validCall ht hs
    exact Specret.semantic_refinement runtime run source target _ _ related entry cover) progress

/-- Lift the extracted production `opt.spec.spec_loops` refinement into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofSpecLoop {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts}
    {excluded : opt.util.BitSet} {created : alloc.vec.Vec Usize}
    (run : opt.spec.spec_loops p fi facts excluded = ok (created, q, updated))
    (program : ssa.SsaProgram → FullSsa.Program)
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ {before prepared h known next}, SpecLoop.Preparation before prepared fi h known next →
            ForwardRewrite.Refines runtime (program before) (program prepared)
              (initial before) (initial prepared)) ∧
          (∀ {prepared output h worker body preheader known next}
              (version : SpecLoop.Version prepared output fi h worker body preheader known next),
            Nonempty (SpecLoop.Linked runtime (program prepared) (program output)
              (initial prepared) (initial output) version)))
    (progress : StageProgress contract (program p) (program q)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨initial, hP, hQ, prepares, link⟩ := links runtime valid linked call process validCall ht hs
    rw [← hP, ← hQ]
    exact SpecLoop.semantic_refinement runtime run program initial prepares link) progress

/-- Lift the extracted production `opt.unbox.unbox_floats` refinement into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofUnboxFloats {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox_floats p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → FullSsa.Program)
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          ∀ edit : Unbox.Rewrite p q fi facts next count,
            Nonempty (Unbox.Linked runtime (program p) (program q) (initial p) (initial q) edit))
    (progress : StageProgress contract (program p) (program q)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
    rw [← hP, ← hQ]
    exact Unbox.semantic_refinement runtime run program initial link) progress

/-- Lift the extracted production `opt.unbox.unbox` scalar unboxing refinement
into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofUnboxScalar {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → FullSsa.Program)
    (boundary : StageBoundary (program p) (program q))
    (supported : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.SupportedScalar p q fi facts next count stages)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ stages : UnboxScalar.Sequence p q fi facts next count,
            ∀ edit : UnboxScalar.IntRewrite p stages.ints fi facts stages.intFacts stages.nInt,
              Nonempty (UnboxScalar.IntegerLink runtime (program p) (program stages.ints)
                (initial p) (initial stages.ints) edit)) ∧
          (∀ stages : UnboxScalar.Sequence p q fi facts next count,
            ∀ edit : Unbox.Rewrite stages.compared q fi stages.comparisonFacts next stages.nFloat,
              Nonempty (Unbox.Linked runtime (program stages.compared) (program q)
                (initial stages.compared) (initial q) edit)))
    (progress : StageProgress contract (program p) (program q)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨initial, hP, hQ, intLink, floatLink⟩ := links runtime valid linked call process validCall ht hs
    rw [← hP, ← hQ]
    exact UnboxScalar.semantic_refinement runtime run program initial supported intLink floatLink) progress

/-- Lift the extracted production `opt.unbox.unbox` projection refinement
(`UnboxScalar.semantic_refinement_on_projection`) into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofUnboxScalarOnProjection {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → FullSsa.Program) (external : Exports)
    (boundary : StageBoundary (program p) (program q))
    (projection : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      CoreToFullSsa.program stages.ints external = some (program stages.ints))
    (conversion : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoConversion stages.ints fi stages.intFacts)
    (squareRoot : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoSqrt stages.converted fi stages.conversionFacts)
    (truncation : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoTrunc stages.squareRoot fi stages.squareRootFacts)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ stages : UnboxScalar.Sequence p q fi facts next count,
            ∀ edit : UnboxScalar.IntRewrite p stages.ints fi facts stages.intFacts stages.nInt,
              Nonempty (UnboxScalar.IntegerLink runtime (program p) (program stages.ints)
                (initial p) (initial stages.ints) edit)) ∧
          (∀ stages : UnboxScalar.Sequence p q fi facts next count,
            ∀ edit : Unbox.Rewrite stages.compared q fi stages.comparisonFacts next stages.nFloat,
              Nonempty (Unbox.Linked runtime (program stages.compared) (program q)
                (initial stages.compared) (initial q) edit)))
    (progress : StageProgress contract (program p) (program q)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨initial, hP, hQ, intLink, floatLink⟩ := links runtime valid linked call process validCall ht hs
    rw [← hP, ← hQ]
    exact UnboxScalar.semantic_refinement_on_projection runtime run program initial external
      projection conversion squareRoot truncation intLink floatLink) progress

/-- Lift the extracted production `opt.sink.sink_boxes` refinement into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofSink {contract : ProgramPassContract}
    {before after : ssa.SsaFunction} {moves : U32}
    (run : opt.sink.sink_boxes before = ok (moves, after))
    (program : ssa.SsaFunction → FullSsa.Program)
    (boundary : StageBoundary (program before) (program after))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program before).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program before) →
        call.entry (program after) = some t → call.entry (program before) = some s →
        ∃ root : ssa.SsaFunction → State World,
          root before = State.initial s process call.args ∧
          root after = State.initial t process call.args ∧
          ∀ {input output : ssa.SsaFunction} {count : U32} (sweep : SinkLayout.Sweep input output count),
            ∃ layout, ProgramSimulation.StateAgreement layout (root input) (root output) ∧
              ∀ u v, ProgramSimulation.PairedReachable
                  (FullSsa.step runtime (program input)) (FullSsa.step runtime (program output))
                  (root input) (root output) u v →
                ProgramSimulation.StateAgreement layout u v →
                SinkSimulation.Site runtime (program input) (program output) layout sweep u v)
    (progress : StageProgress contract (program before) (program after)) :
    ProductionOptStage contract (program before) (program after) :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨root, hBefore, hAfter, cover⟩ := links runtime valid linked call process validCall ht hs
    rw [← hBefore, ← hAfter]
    exact SinkSimulation.semantic_refinement run runtime program root cover) progress

/-- Lift the extracted production `opt.escape.apply` pass into a
`ProductionOptStage`. Because escape flags preserve the `CoreToFullSsa`
projection identically (`EscapeFlags.program_projection`), no extra boundary or
progress obligations are required. -/
theorem ProductionOptStage.ofEscapeApply (contract : ProgramPassContract)
    {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {hints : Slice witness.EscapeWitness} {claims : Slice witness.NoEscapeParam}
    {stats : opt.escape.EscapeStats}
    (run : opt.escape.apply p fx hints claims = ok (stats, q))
    {external : Exports} {source target : FullSsa.Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target) :
    ProductionOptStage contract source target := by
  have same : source = target := by
    rw [EscapeFlags.program_projection (EscapeFlags.apply_rows run).1 external, after] at before
    exact Option.some.inj before.symm
  exact .ofIdentity contract same

/-- Lift the extracted production `opt.escape.apply_with_live` pass into a
`ProductionOptStage` with no extra boundary or progress obligations. -/
theorem ProductionOptStage.ofEscapeApplyWithLive (contract : ProgramPassContract)
    {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {hints : Slice witness.EscapeWitness} {claims : Slice witness.NoEscapeParam}
    {live : Slice Bool} {stats : opt.escape.EscapeStats}
    (run : opt.escape.apply_with_live p fx hints claims live = ok (stats, q))
    {external : Exports} {source target : FullSsa.Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target) :
    ProductionOptStage contract source target := by
  have same : source = target := by
    rw [EscapeFlags.program_projection (EscapeFlags.apply_with_live_rows run).1 external, after] at before
    exact Option.some.inj before.symm
  exact .ofIdentity contract same

/-- Lift the extracted production `opt.escape.sanitize_flags` pass into a
`ProductionOptStage` with no extra boundary or progress obligations. -/
theorem ProductionOptStage.ofEscapeSanitizeFlags (contract : ProgramPassContract)
    {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {claims : Slice witness.NoEscapeParam} {count : U32}
    (run : opt.escape.sanitize_flags p fx claims = ok (count, q))
    {external : Exports} {source target : FullSsa.Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target) :
    ProductionOptStage contract source target := by
  have same : source = target := by
    rw [EscapeFlags.program_projection
      ((EscapeFlags.sanitize_flags_rows run).1.weaken (fun _ _ h => h.1)) external, after] at before
    exact Option.some.inj before.symm
  exact .ofIdentity contract same

/-- Lift the extracted production `opt.escape.sanitize_function_flags` pass into
a `ProductionOptStage` with no extra boundary or progress obligations. -/
theorem ProductionOptStage.ofEscapeSanitizeFunctionFlags (contract : ProgramPassContract)
    {p : ssa.SsaProgram} {f out : ssa.SsaFunction}
    {fi : Usize} {fx : opt.facts.Facts} {index : EscapeFlags.ClaimIndex}
    {live : Slice Bool} {count : U32}
    (found : p.functions.val[fi.val]? = some f)
    (run : opt.escape.sanitize_function_flags f fi fx index live = ok (count, out))
    {external : Exports} {source target : FullSsa.Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program { p with functions := p.functions.set fi out } external = some target) :
    ProductionOptStage contract source target := by
  obtain ⟨_, _, rows, _⟩ := EscapeFlags.sanitize_function_rows run
  have progRows : EscapeFlags.ProgramRows EscapeFlags.SameOperands p
      { p with functions := p.functions.set fi out } := by
    refine ⟨rfl, ?_⟩
    rw [alloc.vec.Vec.set_val_eq]
    exact EscapeFlags.edit_list (EscapeFlags.FunctionRows.refl (r := EscapeFlags.SameOperands) (fun _ => rfl))
      found (rows.weaken (fun _ _ h => h.1))
  have same : source = target := by
    rw [EscapeFlags.program_projection progRows external, after] at before
    exact Option.some.inj before.symm
  exact .ofIdentity contract same

/-- Lift the extracted production `opt.fold.canon_cmps` pass on the projected
fragment (`CanonCmps.unchanged_on_projection`) into a `ProductionOptStage` with
no extra boundary or progress obligations. -/
theorem ProductionOptStage.ofCanonCmpsOnProjection (contract : ProgramPassContract)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.fold.canon_cmps p fi facts = ok (count, q, next))
    {external : Exports} {source target : FullSsa.Program}
    (sourceCode : CoreToFullSsa.program p external = some source)
    (targetCode : CoreToFullSsa.program q external = some target) :
    ProductionOptStage contract source target := by
  have same : source = target := by
    rw [(CanonCmps.unchanged_on_projection run sourceCode).1, sourceCode] at targetCode
    exact Option.some.inj targetCode
  exact .ofIdentity contract same

/-- Lift the general extracted production `opt.fold.canon_cmps` refinement
(`CanonCmps.semantic_refinement`) into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofCanonCmps {contract : ProgramPassContract}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.fold.canon_cmps p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → FullSsa.Program)
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          ∀ output : CanonCmps.Rewrite fi p q facts next count,
            ∀ {b before after known updated n m}
              (edit : CanonCmps.BranchEdit fi b output.uses before after known updated n m),
              let prior := { p with functions := p.functions.set fi { output.source with blocks := before } }
              let result := { p with functions := p.functions.set fi { output.source with blocks := after } }
              Nonempty (CanonCmps.Linked runtime (program prior) (program result)
                (initial prior) (initial result) edit))
    (progress : StageProgress contract (program p) (program q)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
    rw [← hP, ← hQ]
    exact CanonCmps.semantic_refinement runtime run program initial link) progress

/-- Lift the extracted production `opt.fold.local_fixpoint` solver into a
`ProductionOptStage` with no extra boundary or progress obligations. -/
theorem ProductionOptStage.ofLocalFixpoint (contract : ProgramPassContract)
    {p : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {accepted : Bool}
    (_run : opt.fold.local_fixpoint p fi facts = ok (accepted, next))
    {external : Exports} {source target : FullSsa.Program}
    (sourceCode : CoreToFullSsa.program p external = some source)
    (targetCode : CoreToFullSsa.program p external = some target) :
    ProductionOptStage contract source target :=
  .ofIdentity contract (Option.some.inj (sourceCode.symm.trans targetCode))

/-- Lift the extracted production `opt.rewrite.forward_single_pred_params`
three-phase refinement into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofForwardRewrite {contract : ProgramPassContract}
    {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.forward_single_pred_params input = ok (count, output))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∀ {forwarded unrolled n u r},
          ForwardRewrite.Forwarding input forwarded n →
          opt.spec.unroll_counted forwarded = ok (u, unrolled) →
          opt.rewrite.remat_consts unrolled = ok (r, output) →
          ∃ p q mid₁ mid₂,
            ForwardRewrite.Refines runtime source p (State.initial s process call.args) mid₁ ∧
            ForwardRewrite.Refines runtime p q mid₁ mid₂ ∧
            ForwardRewrite.Refines runtime q target mid₂ (State.initial t process call.args))
    (progress : StageProgress contract source target) :
    ProductionOptStage contract source target :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
    ForwardRewrite.semantic_refinement runtime run source target _ _
      (links runtime valid linked call process validCall ht hs)) progress

/-- Lift the extracted production `opt.rewrite.remove_unreachable` refinement into
a `ProductionOptStage`. -/
theorem ProductionOptStage.ofRemoveUnreachable {contract : ProgramPassContract}
    {sourceFn targetFn : ssa.SsaFunction}
    (run : opt.rewrite.remove_unreachable sourceFn = ok targetFn)
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ relocation : ProgramSimulation.Relocation,
          ProgramSimulation.StateAgreement relocation
            (State.initial s process call.args) (State.initial t process call.args) ∧
          (targetFn = sourceFn →
            source = target ∧ State.initial s process call.args = State.initial t process call.args) ∧
          ∀ (_layout : RemoveUnreachable.Layout sourceFn targetFn) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement relocation u v →
            ProgramSimulation.Site runtime source target relocation u v)
    (progress : StageProgress contract source target) :
    ProductionOptStage contract source target :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨relocation, start, identity, covered⟩ := links runtime valid linked call process validCall ht hs
    exact RemoveUnreachable.semantic_refinement runtime run relocation _ _ start identity covered) progress

/-- Lift the extracted production `opt.rewrite.merge_blocks` refinement into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofMergeBlocks {contract : ProgramPassContract}
    {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks input = ok (count, output))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ layout : ProgramSimulation.Relocation,
          ProgramSimulation.StateAgreement layout
            (State.initial s process call.args) (State.initial t process call.args) ∧
          ∀ (outputRows : MergeBlocks.Output input output count) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement layout u v →
            MergeBlocks.Site runtime source target layout outputRows u v)
    (progress : StageProgress contract source target) :
    ProductionOptStage contract source target :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨layout, start, cover⟩ := links runtime valid linked call process validCall ht hs
    exact MergeBlocks.semantic_refinement runtime run source target layout _ _ start cover) progress

/-- Lift the extracted production counted integer unrolling pass
(`UnrollSimulation.forward_rewrite_refines`) into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofUnrollCounted {contract : ProgramPassContract}
    {before after : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.forward_single_pred_params before = ok (count, after))
    (code : ssa.SsaFunction → FullSsa.Program)
    (boundary : StageBoundary (code before) (code after))
    (integer : ∀ {f g n}, ForwardRewrite.Forwarding before f n →
      ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
        ∀ p : UnrollCounted.Production f g u, ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (code before).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (code before) →
        call.entry (code after) = some t → call.entry (code before) = some s →
        ∃ initial : ssa.SsaFunction → State World,
          initial before = State.initial s process call.args ∧
          initial after = State.initial t process call.args ∧
          (∀ {f n}, ForwardRewrite.Forwarding before f n →
            ForwardRewrite.Refines runtime (code before) (code f) (initial before) (initial f)) ∧
          (∀ {f n}, opt.rewrite.remat_consts f = ok (n, after) →
            ForwardRewrite.Refines runtime (code f) (code after) (initial f) (initial after)) ∧
          (∀ {f g n}, ForwardRewrite.Forwarding before f n →
            ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
              ∀ p : UnrollCounted.Production f g u,
                ∀ {current updated : ssa.SsaFunction} {k : Usize} {c : opt.spec.Counted},
                  UnrollCounted.Applied p.found f k current → p.found.val[k.val]? = some c →
                  ∀ group : UnrollCounted.IntegerGroup current updated c,
                    Nonempty (UnrollSimulation.IntegerProjection runtime (code current) (code updated) group
                      (initial current) (initial updated))))
    (progress : StageProgress contract (code before) (code after)) :
    ProductionOptStage contract (code before) (code after) :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨initial, hBefore, hAfter, forward, remat, cover⟩ :=
      links runtime valid linked call process validCall ht hs
    rw [← hBefore, ← hAfter]
    exact UnrollSimulation.forward_rewrite_refines runtime run code initial forward remat integer cover) progress

/-- Lift the extracted production `opt.inline.resolve` + `opt.inline.inline_site`
refinement (`InlineResolve.semantic_refinement`) into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofInlineResolve {contract : ProgramPassContract}
    {original current output : ssa.SsaProgram} {plans : Slice witness.InlineSitePlan}
    {recursive : opt.util.BitSet} {keys : InlineResolve.Keys} {key : opt.inline.InlineKey}
    {facts after : opt.facts.Facts}
    (resolve : opt.inline.resolve original plans recursive = ok keys)
    (selected : key ∈ keys.val)
    (applySite : opt.inline.inline_site current facts key = ok (true, output, after))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ related : State World → State World → Prop,
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          ∀ (_ : InlineResolve.Resolved original.functions plans recursive key)
            (applied : InlineSite.Production current output facts after key) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v → InlineRefinement.Site runtime source target applied related u v)
    (progress : StageProgress contract source target) :
    ProductionOptStage contract source target :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨related, entry, cover⟩ := links runtime valid linked call process validCall ht hs
    exact InlineResolve.semantic_refinement runtime resolve selected applySite
      source target _ _ related entry cover) progress

section ProgressLiftedStages

/-- Upgraded `ofRemoveUnreachable` discharging both `StageProgress.infinite`
(via `infinite_refines_of_paired_stutter`) and `StageProgress.preemption`
(via `preemption_of_reachable_replay`). -/
theorem ProductionOptStage.ofRemoveUnreachableWithProgress {contract : ProgramPassContract}
    {sourceFn targetFn : ssa.SsaFunction}
    (run : opt.rewrite.remove_unreachable sourceFn = ok targetFn)
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (relocation : ProgramSimulation.Relocation) (rank : State World → State World → Nat),
          ProgramSimulation.StateAgreement relocation
            (State.initial s process call.args) (State.initial t process call.args) ∧
          (targetFn = sourceFn →
            source = target ∧ State.initial s process call.args = State.initial t process call.args) ∧
          (∀ (_layout : RemoveUnreachable.Layout sourceFn targetFn) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement relocation u v →
            ProgramSimulation.Site runtime source target relocation u v) ∧
          PairedStepProgress runtime source target (ProgramSimulation.StateAgreement relocation) rank
            (State.initial s process call.args) (State.initial t process call.args))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofRemoveUnreachable run boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨relocation, _, start, identity, covered, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨relocation, start, identity, covered⟩)
    (.ofPairedProgress
      (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨relocation, rank, start, _, _, stepProgress⟩ :=
          links runtime valid linked call process validCall ht hs
        exact ⟨ProgramSimulation.StateAgreement relocation, rank, start, stepProgress⟩)
      preemption)

/-- Upgraded `ofMergeBlocks` discharging both `StageProgress.infinite` and
`StageProgress.preemption` via `MatchProgress`. -/
theorem ProductionOptStage.ofMergeBlocksWithProgress {contract : ProgramPassContract}
    {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks input = ok (count, output))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (layout : ProgramSimulation.Relocation) (rank : State World → State World → Nat),
          ProgramSimulation.StateAgreement layout
            (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ (outputRows : MergeBlocks.Output input output count) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement layout u v →
            MergeBlocks.Site runtime source target layout outputRows u v) ∧
          PairedStepProgress runtime source target (ProgramSimulation.StateAgreement layout) rank
            (State.initial s process call.args) (State.initial t process call.args))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofMergeBlocks run boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨layout, _, start, cover, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨layout, start, cover⟩)
    (.ofPairedProgress
      (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨layout, rank, start, _, stepProgress⟩ :=
          links runtime valid linked call process validCall ht hs
        exact ⟨ProgramSimulation.StateAgreement layout, rank, start, stepProgress⟩)
      preemption)

/-- Upgraded `ofSink` discharging both `StageProgress.infinite` and
`StageProgress.preemption` via `MatchProgress`. -/
theorem ProductionOptStage.ofSinkWithProgress {contract : ProgramPassContract}
    {before after : ssa.SsaFunction} {moves : U32}
    (run : opt.sink.sink_boxes before = ok (moves, after))
    (program : ssa.SsaFunction → FullSsa.Program)
    (boundary : StageBoundary (program before) (program after))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program before).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program before) →
        call.entry (program after) = some t → call.entry (program before) = some s →
        ∃ (root : ssa.SsaFunction → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          root before = State.initial s process call.args ∧
          root after = State.initial t process call.args ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ {input output : ssa.SsaFunction} {count : U32} (sweep : SinkLayout.Sweep input output count),
            ∃ layout, ProgramSimulation.StateAgreement layout (root input) (root output) ∧
              ∀ u v, ProgramSimulation.PairedReachable
                  (FullSsa.step runtime (program input)) (FullSsa.step runtime (program output))
                  (root input) (root output) u v →
                ProgramSimulation.StateAgreement layout u v →
                SinkSimulation.Site runtime (program input) (program output) layout sweep u v) ∧
          PairedStepProgress runtime (program before) (program after) related rank
            (State.initial s process call.args) (State.initial t process call.args))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program before).RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime (program before) (program after) related)) :
    ProductionOptStage contract (program before) (program after) :=
  .ofSink run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨root, _, _, hBefore, hAfter, _, cover, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨root, hBefore, hAfter, cover⟩)
    (.ofPairedProgress
      (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨_, related, rank, _, _, entry, _, stepProgress⟩ :=
          links runtime valid linked call process validCall ht hs
        exact ⟨related, rank, entry, stepProgress⟩)
      preemption)

/-- Upgraded `ofInline` discharging both `StageProgress.infinite` and
`StageProgress.preemption` via `MatchProgress`. -/
theorem ProductionOptStage.ofInlineWithProgress {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts facts' : opt.facts.Facts} {key : opt.inline.InlineKey}
    (run : opt.inline.inline_site p facts key = ok (true, q, facts'))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ out : InlineSite.Production p q facts facts' key, ∀ u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v → InlineRefinement.Site runtime source target out related u v) ∧
          PairedStepProgress runtime source target related rank
            (State.initial s process call.args) (State.initial t process call.args))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofInline run boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨related, _, entry, cover, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, entry, cover⟩)
    (.ofPairedProgress
      (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨related, rank, entry, _, stepProgress⟩ :=
          links runtime valid linked call process validCall ht hs
        exact ⟨related, rank, entry, stepProgress⟩)
      preemption)

/-- Upgraded `ofInlineResolve` discharging both `StageProgress.infinite` and
`StageProgress.preemption` via `MatchProgress`. -/
theorem ProductionOptStage.ofInlineResolveWithProgress {contract : ProgramPassContract}
    {original current output : ssa.SsaProgram} {plans : Slice witness.InlineSitePlan}
    {recursive : opt.util.BitSet} {keys : InlineResolve.Keys} {key : opt.inline.InlineKey}
    {facts after : opt.facts.Facts}
    (resolve : opt.inline.resolve original plans recursive = ok keys)
    (selected : key ∈ keys.val)
    (applySite : opt.inline.inline_site current facts key = ok (true, output, after))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ (_ : InlineResolve.Resolved original.functions plans recursive key)
            (applied : InlineSite.Production current output facts after key) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v → InlineRefinement.Site runtime source target applied related u v) ∧
          PairedStepProgress runtime source target related rank
            (State.initial s process call.args) (State.initial t process call.args))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofInlineResolve resolve selected applySite boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨related, _, entry, cover, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, entry, cover⟩)
    (.ofPairedProgress
      (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨related, rank, entry, _, stepProgress⟩ :=
          links runtime valid linked call process validCall ht hs
        exact ⟨related, rank, entry, stepProgress⟩)
      preemption)

/-- Upgraded `ofSpecret` discharging both `StageProgress.infinite` and
`StageProgress.preemption` via `MatchProgress`. -/
theorem ProductionOptStage.ofSpecretWithProgress {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {wi si : Usize} {facts updated : opt.facts.Facts}
    (run : opt.specret.spec_return p facts wi = ok (some si, q, updated))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ out : Specret.Production p q wi si, ∀ u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v → Specret.Site runtime source target out related u v) ∧
          PairedStepProgress runtime source target related rank
            (State.initial s process call.args) (State.initial t process call.args))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofSpecret run boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨related, _, entry, cover, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, entry, cover⟩)
    (.ofPairedProgress
      (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨related, rank, entry, _, stepProgress⟩ :=
          links runtime valid linked call process validCall ht hs
        exact ⟨related, rank, entry, stepProgress⟩)
      preemption)

/-- Upgraded `ofNativeTco` discharging both `StageProgress.infinite` and
`StageProgress.preemption` via `MatchProgress`. -/
theorem ProductionOptStage.ofNativeTcoWithProgress {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts} {count : U32}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    {external : Exports} {source target : FullSsa.Program}
    (sourceLink : CoreToFullSsa.program p external = some source)
    (targetLink : CoreToFullSsa.program q external = some target)
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (layout : ProgramSimulation.Relocation) (rank : State World → State World → Nat),
          ProgramSimulation.StateAgreement layout
            (State.initial s process call.args) (State.initial t process call.args) ∧
          (q = p → State.initial s process call.args = State.initial t process call.args) ∧
          (∀ (output : TcoOutput p q fi) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement layout u v →
            NativeTco.NativeSite runtime source target output layout u v) ∧
          PairedStepProgress runtime source target (ProgramSimulation.StateAgreement layout) rank
            (State.initial s process call.args) (State.initial t process call.args))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofNativeTco run sourceLink targetLink boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨layout, _, start, identity, covered, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨layout, start, identity, covered⟩)
    (.ofPairedProgress
      (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨layout, rank, start, _, _, stepProgress⟩ :=
          links runtime valid linked call process validCall ht hs
        exact ⟨ProgramSimulation.StateAgreement layout, rank, start, stepProgress⟩)
      preemption)

/-- Upgraded `ofCanonCmps` discharging both `StageProgress.infinite` and
`StageProgress.preemption` via `MatchProgress`. -/
theorem ProductionOptStage.ofCanonCmpsWithProgress {contract : ProgramPassContract}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.fold.canon_cmps p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → FullSsa.Program)
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ (initial : ssa.SsaProgram → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ output : CanonCmps.Rewrite fi p q facts next count,
            ∀ {b before after known updated n m}
              (edit : CanonCmps.BranchEdit fi b output.uses before after known updated n m),
              let prior := { p with functions := p.functions.set fi { output.source with blocks := before } }
              let result := { p with functions := p.functions.set fi { output.source with blocks := after } }
              Nonempty (CanonCmps.Linked runtime (program prior) (program result)
                (initial prior) (initial result) edit)) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime (program p) (program q) related)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofCanonCmps run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, _, _, hP, hQ, _, link, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, link⟩)
    (.ofPairedProgress
      (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨_, related, rank, _, _, entry, _, stepProgress⟩ :=
          links runtime valid linked call process validCall ht hs
        exact ⟨related, rank, entry, stepProgress⟩)
      preemption)

end ProgressLiftedStages

section AutoProgressStages

/-- Strong `RemoveUnreachable` stage constructor: derives `InfiniteTraceRefinesAt`
**automatically** from the existing `ProgramSimulation.Site` coverage via
`removeUnreachable_infinite`, requiring no separate `PairedStepProgress` premise. -/
theorem ProductionOptStage.ofRemoveUnreachableAuto {contract : ProgramPassContract}
    {sourceFn targetFn : ssa.SsaFunction}
    (run : opt.rewrite.remove_unreachable sourceFn = ok targetFn)
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ relocation : ProgramSimulation.Relocation,
          ProgramSimulation.StateAgreement relocation
            (State.initial s process call.args) (State.initial t process call.args) ∧
          (targetFn = sourceFn →
            source = target ∧ State.initial s process call.args = State.initial t process call.args) ∧
          ∀ (_layout : RemoveUnreachable.Layout sourceFn targetFn) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement relocation u v →
            ProgramSimulation.Site runtime source target relocation u v)
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofRemoveUnreachable run boundary links
    { infinite := fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨relocation, start, identity, covered⟩ :=
          links runtime valid linked call process validCall ht hs
        exact removeUnreachable_infinite runtime run relocation _ _ start identity covered
      preemption := fun {_} runtime valid linked cert => by
        obtain ⟨_, ⟨replay⟩⟩ := preemption runtime valid linked
        exact ⟨preemption_of_reachable_replay replay cert⟩ }

/-- Strong `MergeBlocks` stage constructor: derives `InfiniteTraceRefinesAt`
**automatically** from the existing `MergeBlocks.Site` coverage via
`mergeBlocks_infinite`, requiring no separate `PairedStepProgress` premise. -/
theorem ProductionOptStage.ofMergeBlocksAuto {contract : ProgramPassContract}
    {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks input = ok (count, output))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ layout : ProgramSimulation.Relocation,
          ProgramSimulation.StateAgreement layout
            (State.initial s process call.args) (State.initial t process call.args) ∧
          ∀ (outputRows : MergeBlocks.Output input output count) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement layout u v →
            MergeBlocks.Site runtime source target layout outputRows u v)
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofMergeBlocks run boundary links
    { infinite := fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨layout, start, cover⟩ :=
          links runtime valid linked call process validCall ht hs
        exact mergeBlocks_infinite runtime run layout _ _ start cover
      preemption := fun {_} runtime valid linked cert => by
        obtain ⟨_, ⟨replay⟩⟩ := preemption runtime valid linked
        exact ⟨preemption_of_reachable_replay replay cert⟩ }

/-- Strong `Inline` stage constructor: automatically discharges `enter`, `exit`,
and `removedEntryCheck` sites via `inlineSite_progress`, requiring progress only
on `retained` sites. -/
theorem ProductionOptStage.ofInlineAuto {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts facts' : opt.facts.Facts} {key : opt.inline.InlineKey}
    (run : opt.inline.inline_site p facts key = ok (true, q, facts'))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ out : InlineSite.Production p q facts facts' key, ∀ u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v → InlineRefinement.Site runtime source target out related u v) ∧
          (∀ u v, ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v →
            ProgramSimulation.MatchStep (FullSsa.step runtime source) related u (FullSsa.step runtime target v) →
            ∀ {output v'}, FullSsa.step runtime target v = .next output v' →
              ∃ n trace u',
                Segment (FullSsa.step runtime source) u n trace u' ∧
                related u' v' ∧
                eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
                (n = 0 → rank v' u' < rank v u)))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofInline run boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨related, _, entry, cover, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, entry, cover⟩)
    (.ofPairedProgress
      (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨related, rank, entry, cover, retained⟩ :=
          links runtime valid linked call process validCall ht hs
        obtain ⟨out⟩ := InlineSite.production run
        exact ⟨related, rank, entry, fun u v reached rel {_ _} step =>
          inlineSite_progress (cover out u v reached rel) (retained u v reached rel) step⟩)
      preemption)

/-- Strong `InlineResolve` stage constructor: automatically discharges `enter`,
`exit`, and `removedEntryCheck` sites via `inlineSite_progress`, requiring
progress only on `retained` sites. -/
theorem ProductionOptStage.ofInlineResolveAuto {contract : ProgramPassContract}
    {original current output : ssa.SsaProgram} {plans : Slice witness.InlineSitePlan}
    {recursive : opt.util.BitSet} {keys : InlineResolve.Keys} {key : opt.inline.InlineKey}
    {facts after : opt.facts.Facts}
    (resolve : opt.inline.resolve original plans recursive = ok keys)
    (selected : key ∈ keys.val)
    (applySite : opt.inline.inline_site current facts key = ok (true, output, after))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ (_ : InlineResolve.Resolved original.functions plans recursive key)
            (applied : InlineSite.Production current output facts after key) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v → InlineRefinement.Site runtime source target applied related u v) ∧
          (∀ u v, ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v →
            ProgramSimulation.MatchStep (FullSsa.step runtime source) related u (FullSsa.step runtime target v) →
            ∀ {obs v'}, FullSsa.step runtime target v = .next obs v' →
              ∃ n trace u',
                Segment (FullSsa.step runtime source) u n trace u' ∧
                related u' v' ∧
                eraseRuntimeEvents trace = eraseRuntimeEvents obs ∧
                (n = 0 → rank v' u' < rank v u)))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofInlineResolve resolve selected applySite boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨related, _, entry, cover, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, entry, cover⟩)
    (.ofPairedProgress
      (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨related, rank, entry, cover, retained⟩ :=
          links runtime valid linked call process validCall ht hs
        obtain ⟨res, applied⟩ := InlineResolve.used_key resolve selected applySite
        obtain ⟨r⟩ := res
        obtain ⟨a⟩ := applied
        exact ⟨related, rank, entry, fun u v reached rel {_ _} step =>
          inlineSite_progress (cover r a u v reached rel) (retained u v reached rel) step⟩)
      preemption)

/-- Strong `NativeTco` stage constructor: automatically discharges `ordinary`
sites via `nativeTcoSite_progress`, requiring only a local stutter rank decrease
at non-advancing TCO trampoline/charge sites. -/
theorem ProductionOptStage.ofNativeTcoAuto {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts} {count : U32}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    {external : Exports} {source target : FullSsa.Program}
    (sourceLink : CoreToFullSsa.program p external = some source)
    (targetLink : CoreToFullSsa.program q external = some target)
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (layout : ProgramSimulation.Relocation) (rank : State World → State World → Nat),
          ProgramSimulation.StateAgreement layout
            (State.initial s process call.args) (State.initial t process call.args) ∧
          (q = p → State.initial s process call.args = State.initial t process call.args) ∧
          (∀ (output : TcoOutput p q fi) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement layout u v →
            NativeTco.NativeSite runtime source target output layout u v) ∧
          (∀ u v obs v', FullSsa.step runtime target v = .next obs v' →
            ProgramSimulation.StateAgreement layout u v' → rank v' u < rank v u))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofNativeTco run sourceLink targetLink boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨layout, _, start, identity, covered, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨layout, start, identity, covered⟩)
    { infinite := fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨layout, rank, start, identity, covered, stutterRank⟩ :=
          links runtime valid linked call process validCall ht hs
        rcases tco_output run with same | hOut
        · have sameProg : source = target := Option.some.inj (sourceLink.symm.trans (same.2.1 ▸ targetLink))
          have sameInit := identity same.2.1
          subst sameProg
          rw [← sameInit]
          exact InfiniteTraceRefines.refl _ _
        · obtain ⟨out⟩ := hOut
          exact infinite_refines_of_paired_stutter start (fun u v reached rel {_ _} step =>
            nativeTcoSite_progress (covered out u v reached rel) rel
              (fun {obs v'} s' r' => stutterRank u v obs v' s' r') step)
      preemption := fun {_} runtime valid linked cert => by
        obtain ⟨_, ⟨replay⟩⟩ := preemption runtime valid linked
        exact ⟨preemption_of_reachable_replay replay cert⟩ }

/-- Strong `Specret` stage constructor: automatically discharges `success` sites
via `specretSite_progress`, requiring only a local stutter rank decrease at
`attempt`/`fallback` and progress at `retained`. -/
theorem ProductionOptStage.ofSpecretAuto {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {wi si : Usize} {facts updated : opt.facts.Facts}
    (run : opt.specret.spec_return p facts wi = ok (some si, q, updated))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ out : Specret.Production p q wi si, ∀ u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v → Specret.Site runtime source target out related u v) ∧
          (∀ u v obs v', FullSsa.step runtime target v = .next obs v' →
            related u v' → rank v' u < rank v u) ∧
          (∀ u v, ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v →
            ProgramSimulation.MatchStep (FullSsa.step runtime source) related u (FullSsa.step runtime target v) →
            ∀ {obs v'}, FullSsa.step runtime target v = .next obs v' →
              ∃ n trace u',
                Segment (FullSsa.step runtime source) u n trace u' ∧
                related u' v' ∧
                eraseRuntimeEvents trace = eraseRuntimeEvents obs ∧
                (n = 0 → rank v' u' < rank v u)))
    (preemption : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∃ related : State World → State World → Prop,
        Nonempty (ReachablePreemptionReplay runtime source target related)) :
    ProductionOptStage contract source target :=
  .ofSpecret run boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨related, _, entry, cover, _, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, entry, cover⟩)
    (.ofPairedProgress
      (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
        obtain ⟨related, rank, entry, cover, stutterRank, retained⟩ :=
          links runtime valid linked call process validCall ht hs
        obtain ⟨out⟩ := Specret.production run
        exact ⟨related, rank, entry, fun u v reached rel {_ _} step =>
          specretSite_progress (cover out u v reached rel)
            (fun {obs v'} s' r' => stutterRank u v obs v' s' r') (retained u v reached rel) step⟩)
      preemption)

end AutoProgressStages

section ClosedStages

/-- Fully closed `RemoveUnreachable` stage constructor: derives BOTH
`InfiniteTraceRefinesAt` (from `ProgramSimulation.Site` coverage via
`removeUnreachable_infinite`) AND `PreemptionCertificate` (from `CoreToFullSsa.program`
lowering via `preemption_of_core_lowering`), requiring zero `StageProgress`,
`PairedStepProgress`, or `preemption` premises. -/
theorem ProductionOptStage.ofRemoveUnreachableClosed {contract : ProgramPassContract}
    {sourceFn targetFn : ssa.SsaFunction}
    (run : opt.rewrite.remove_unreachable sourceFn = ok targetFn)
    {targetCore : ssa.SsaProgram} {external : Exports} {source target : FullSsa.Program}
    (targetLowered : CoreToFullSsa.program targetCore external = some target)
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ relocation : ProgramSimulation.Relocation,
          ProgramSimulation.StateAgreement relocation
            (State.initial s process call.args) (State.initial t process call.args) ∧
          (targetFn = sourceFn →
            source = target ∧ State.initial s process call.args = State.initial t process call.args) ∧
          ∀ (_layout : RemoveUnreachable.Layout sourceFn targetFn) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement relocation u v →
            ProgramSimulation.Site runtime source target relocation u v) :
    ProductionOptStage contract source target :=
  .ofRemoveUnreachable run boundary links
    (.ofCoreLowering targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨relocation, start, identity, covered⟩ :=
        links runtime valid linked call process validCall ht hs
      exact removeUnreachable_infinite runtime run relocation _ _ start identity covered))

/-- Fully closed `MergeBlocks` stage constructor: derives BOTH
`InfiniteTraceRefinesAt` (from `MergeBlocks.Site` coverage via `mergeBlocks_infinite`)
AND `PreemptionCertificate` (from `CoreToFullSsa.program` lowering via
`preemption_of_core_lowering`), requiring zero `StageProgress`,
`PairedStepProgress`, or `preemption` premises. -/
theorem ProductionOptStage.ofMergeBlocksClosed {contract : ProgramPassContract}
    {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks input = ok (count, output))
    {targetCore : ssa.SsaProgram} {external : Exports} {source target : FullSsa.Program}
    (targetLowered : CoreToFullSsa.program targetCore external = some target)
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ layout : ProgramSimulation.Relocation,
          ProgramSimulation.StateAgreement layout
            (State.initial s process call.args) (State.initial t process call.args) ∧
          ∀ (outputRows : MergeBlocks.Output input output count) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement layout u v →
            MergeBlocks.Site runtime source target layout outputRows u v) :
    ProductionOptStage contract source target :=
  .ofMergeBlocks run boundary links
    (.ofCoreLowering targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨layout, start, cover⟩ :=
        links runtime valid linked call process validCall ht hs
      exact mergeBlocks_infinite runtime run layout _ _ start cover))

/-- Closed `CanonCmps` stage constructor: discharges `PreemptionCertificate`
automatically from `CoreToFullSsa.program` lowering via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofCanonCmpsClosed {contract : ProgramPassContract}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.fold.canon_cmps p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ (initial : ssa.SsaProgram → State World) (related : State World → State World → Prop)
          (rank : State World → State World → Nat),
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ output : CanonCmps.Rewrite fi p q facts next count,
            ∀ {b before after known updated n m}
              (edit : CanonCmps.BranchEdit fi b output.uses before after known updated n m),
              let prior := { p with functions := p.functions.set fi { output.source with blocks := before } }
              let result := { p with functions := p.functions.set fi { output.source with blocks := after } }
              Nonempty (CanonCmps.Linked runtime (program prior) (program result)
                (initial prior) (initial result) edit)) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofCanonCmps run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, _, _, hP, hQ, _, link, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, link⟩)
    (.ofCoreLowering targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, related, rank, _, _, entry, _, stepProgress⟩ :=
        links runtime valid linked call process validCall ht hs
      exact infinite_refines_of_paired_stutter entry stepProgress))

/-- Closed `Inline` stage constructor: automatically discharges `enter`, `exit`,
and `removedEntryCheck` sites via `inlineSite_progress` AND discharges
`PreemptionCertificate` automatically via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofInlineClosed {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts facts' : opt.facts.Facts} {key : opt.inline.InlineKey}
    (run : opt.inline.inline_site p facts key = ok (true, q, facts'))
    {external : Exports} {source target : FullSsa.Program}
    (targetLowered : CoreToFullSsa.program q external = some target)
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ out : InlineSite.Production p q facts facts' key, ∀ u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v → InlineRefinement.Site runtime source target out related u v) ∧
          (∀ u v, ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v →
            ProgramSimulation.MatchStep (FullSsa.step runtime source) related u (FullSsa.step runtime target v) →
            ∀ {output v'}, FullSsa.step runtime target v = .next output v' →
              ∃ n trace u',
                Segment (FullSsa.step runtime source) u n trace u' ∧
                related u' v' ∧
                eraseRuntimeEvents trace = eraseRuntimeEvents output ∧
                (n = 0 → rank v' u' < rank v u))) :
    ProductionOptStage contract source target :=
  .ofInline run boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨related, _, entry, cover, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, entry, cover⟩)
    (.ofCoreLowering targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨related, rank, entry, cover, retained⟩ :=
        links runtime valid linked call process validCall ht hs
      obtain ⟨out⟩ := InlineSite.production run
      exact infinite_refines_of_paired_stutter entry (fun u v reached rel {_ _} step =>
        inlineSite_progress (cover out u v reached rel) (retained u v reached rel) step)))

/-- Closed `InlineResolve` stage constructor: automatically discharges `enter`,
`exit`, and `removedEntryCheck` sites via `inlineSite_progress` AND discharges
`PreemptionCertificate` automatically via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofInlineResolveClosed {contract : ProgramPassContract}
    {original current output : ssa.SsaProgram} {plans : Slice witness.InlineSitePlan}
    {recursive : opt.util.BitSet} {keys : InlineResolve.Keys} {key : opt.inline.InlineKey}
    {facts after : opt.facts.Facts}
    (resolve : opt.inline.resolve original plans recursive = ok keys)
    (selected : key ∈ keys.val)
    (applySite : opt.inline.inline_site current facts key = ok (true, output, after))
    {external : Exports} {source target : FullSsa.Program}
    (targetLowered : CoreToFullSsa.program output external = some target)
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ (_ : InlineResolve.Resolved original.functions plans recursive key)
            (applied : InlineSite.Production current output facts after key) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v → InlineRefinement.Site runtime source target applied related u v) ∧
          (∀ u v, ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v →
            ProgramSimulation.MatchStep (FullSsa.step runtime source) related u (FullSsa.step runtime target v) →
            ∀ {obs v'}, FullSsa.step runtime target v = .next obs v' →
              ∃ n trace u',
                Segment (FullSsa.step runtime source) u n trace u' ∧
                related u' v' ∧
                eraseRuntimeEvents trace = eraseRuntimeEvents obs ∧
                (n = 0 → rank v' u' < rank v u))) :
    ProductionOptStage contract source target :=
  .ofInlineResolve resolve selected applySite boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨related, _, entry, cover, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, entry, cover⟩)
    (.ofCoreLowering targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨related, rank, entry, cover, retained⟩ :=
        links runtime valid linked call process validCall ht hs
      obtain ⟨res, applied⟩ := InlineResolve.used_key resolve selected applySite
      obtain ⟨r⟩ := res
      obtain ⟨a⟩ := applied
      exact infinite_refines_of_paired_stutter entry (fun u v reached rel {_ _} step =>
        inlineSite_progress (cover r a u v reached rel) (retained u v reached rel) step)))

/-- Closed `NativeTco` stage constructor: automatically discharges `ordinary`
sites via `nativeTcoSite_progress` AND discharges `PreemptionCertificate`
directly from `targetLink` via `preemption_of_core_lowering` (zero extra
parameters compared to `ofNativeTcoAuto`, removing `preemption` entirely). -/
theorem ProductionOptStage.ofNativeTcoClosed {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts} {count : U32}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    {external : Exports} {source target : FullSsa.Program}
    (sourceLink : CoreToFullSsa.program p external = some source)
    (targetLink : CoreToFullSsa.program q external = some target)
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (layout : ProgramSimulation.Relocation) (rank : State World → State World → Nat),
          ProgramSimulation.StateAgreement layout
            (State.initial s process call.args) (State.initial t process call.args) ∧
          (q = p → State.initial s process call.args = State.initial t process call.args) ∧
          (∀ (output : TcoOutput p q fi) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement layout u v →
            NativeTco.NativeSite runtime source target output layout u v) ∧
          (∀ u v obs v', FullSsa.step runtime target v = .next obs v' →
            ProgramSimulation.StateAgreement layout u v' → rank v' u < rank v u)) :
    ProductionOptStage contract source target :=
  .ofNativeTco run sourceLink targetLink boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨layout, _, start, identity, covered, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨layout, start, identity, covered⟩)
    (.ofCoreLowering targetLink (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨layout, rank, start, identity, covered, stutterRank⟩ :=
        links runtime valid linked call process validCall ht hs
      rcases tco_output run with same | hOut
      · have sameProg : source = target := Option.some.inj (sourceLink.symm.trans (same.2.1 ▸ targetLink))
        have sameInit := identity same.2.1
        subst sameProg
        rw [← sameInit]
        exact InfiniteTraceRefines.refl _ _
      · obtain ⟨out⟩ := hOut
        exact infinite_refines_of_paired_stutter start (fun u v reached rel {_ _} step =>
          nativeTcoSite_progress (covered out u v reached rel) rel
            (fun {obs v'} s' r' => stutterRank u v obs v' s' r') step)))

/-- Closed `Specret` stage constructor: automatically discharges `success` sites
via `specretSite_progress` AND discharges `PreemptionCertificate` automatically
via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofSpecretClosed {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {wi si : Usize} {facts updated : opt.facts.Facts}
    (run : opt.specret.spec_return p facts wi = ok (some si, q, updated))
    {external : Exports} {source target : FullSsa.Program}
    (targetLowered : CoreToFullSsa.program q external = some target)
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          (∀ out : Specret.Production p q wi si, ∀ u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v → Specret.Site runtime source target out related u v) ∧
          (∀ u v obs v', FullSsa.step runtime target v = .next obs v' →
            related u v' → rank v' u < rank v u) ∧
          (∀ u v, ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            related u v →
            ProgramSimulation.MatchStep (FullSsa.step runtime source) related u (FullSsa.step runtime target v) →
            ∀ {obs v'}, FullSsa.step runtime target v = .next obs v' →
              ∃ n trace u',
                Segment (FullSsa.step runtime source) u n trace u' ∧
                related u' v' ∧
                eraseRuntimeEvents trace = eraseRuntimeEvents obs ∧
                (n = 0 → rank v' u' < rank v u))) :
    ProductionOptStage contract source target :=
  .ofSpecret run boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨related, _, entry, cover, _, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, entry, cover⟩)
    (.ofCoreLowering targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨related, rank, entry, cover, stutterRank, retained⟩ :=
        links runtime valid linked call process validCall ht hs
      obtain ⟨out⟩ := Specret.production run
      exact infinite_refines_of_paired_stutter entry (fun u v reached rel {_ _} step =>
        specretSite_progress (cover out u v reached rel)
          (fun {obs v'} s' r' => stutterRank u v obs v' s' r') (retained u v reached rel) step)))

/-- Closed `Sink` stage constructor: automatically discharges `aligned` and
`removed` sites across all sweeps via `sink_infinite` (`sinkSite_progress`),
requiring only a per-sweep local `Nat` stutter rank decrease at `inserted` sites,
AND discharges `PreemptionCertificate` automatically via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofSinkClosed {contract : ProgramPassContract}
    {before after : ssa.SsaFunction} {moves : U32}
    (run : opt.sink.sink_boxes before = ok (moves, after))
    (program : ssa.SsaFunction → FullSsa.Program)
    {targetCore : ssa.SsaProgram} {external : Exports}
    (targetLowered : CoreToFullSsa.program targetCore external = some (program after))
    (boundary : StageBoundary (program before) (program after))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program before).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program before) →
        call.entry (program after) = some t → call.entry (program before) = some s →
        ∃ root : ssa.SsaFunction → State World,
          root before = State.initial s process call.args ∧
          root after = State.initial t process call.args ∧
          ∀ {input output : ssa.SsaFunction} {count : U32} (sweep : SinkLayout.Sweep input output count),
            ∃ (layout : ProgramSimulation.Relocation) (rank : State World → State World → Nat),
              ProgramSimulation.StateAgreement layout (root input) (root output) ∧
              (∀ u v, ProgramSimulation.PairedReachable
                  (FullSsa.step runtime (program input)) (FullSsa.step runtime (program output))
                  (root input) (root output) u v →
                ProgramSimulation.StateAgreement layout u v →
                SinkSimulation.Site runtime (program input) (program output) layout sweep u v) ∧
              (∀ {sCur tCur : State World}
                  (atDest : SinkSimulation.ProjectedSite sweep output (program output) tCur)
                  (value : FullVal),
                rank (atDest.advance value) sCur < rank tCur sCur)) :
    ProductionOptStage contract (program before) (program after) :=
  .ofSink run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨root, hBefore, hAfter, cover⟩ := links runtime valid linked call process validCall ht hs
      exact ⟨root, hBefore, hAfter, fun sweep => by
        obtain ⟨layout, _, start, sites, _⟩ := cover sweep
        exact ⟨layout, start, sites⟩⟩)
    (.ofCoreLowering targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨root, hBefore, hAfter, cover⟩ := links runtime valid linked call process validCall ht hs
      rw [← hBefore, ← hAfter]
      exact sink_infinite runtime run program root cover))

/-- Closed `ForwardRewrite` three-phase stage constructor: discharges
`PreemptionCertificate` automatically via `preemption_of_core_lowering` and
lifts a `PairedStepProgress` witness directly via `StageProgress.ofCoreLoweringPaired`. -/
theorem ProductionOptStage.ofForwardRewriteClosed {contract : ProgramPassContract}
    {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.forward_single_pred_params input = ok (count, output))
    {targetCore : ssa.SsaProgram} {external : Exports} {source target : FullSsa.Program}
    (targetLowered : CoreToFullSsa.program targetCore external = some target)
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        (∀ {forwarded unrolled n u r},
          ForwardRewrite.Forwarding input forwarded n →
          opt.spec.unroll_counted forwarded = ok (u, unrolled) →
          opt.rewrite.remat_consts unrolled = ok (r, output) →
          ∃ p q mid₁ mid₂,
            ForwardRewrite.Refines runtime source p (State.initial s process call.args) mid₁ ∧
            ForwardRewrite.Refines runtime p q mid₁ mid₂ ∧
            ForwardRewrite.Refines runtime q target mid₂ (State.initial t process call.args)) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime source target related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract source target :=
  .ofForwardRewrite run boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (links runtime valid linked call process validCall ht hs).1)
    (.ofCoreLoweringPaired targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (links runtime valid linked call process validCall ht hs).2))

/-- Closed `Bsm` (`opt.bsm.hoist_starts`) stage constructor: discharges
`PreemptionCertificate` automatically via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofBsmClosed {contract : ProgramPassContract}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → FullSsa.Program)
    {targetCore : ssa.SsaProgram} {external : Exports}
    (targetLowered : CoreToFullSsa.program targetCore external = some (program after))
    (boundary : StageBoundary (program before) (program after))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program before).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program before) →
        call.entry (program after) = some t → call.entry (program before) = some s →
        ∃ (entry : ssa.SsaFunction → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          entry before = State.initial s process call.args ∧
          entry after = State.initial t process call.args ∧
          (∀ {f g fx gx h} (edit : Bsm.Hoist f g fx gx fi h),
            Nonempty (Bsm.Linked runtime (program f) (program g) (entry f) (entry g) edit)) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program before) (program after) related rank
            (State.initial s process call.args) (State.initial t process call.args)) :
    ProductionOptStage contract (program before) (program after) :=
  .ofBsm run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨entry, _, _, hBefore, hAfter, link, _, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨entry, hBefore, hAfter, link⟩)
    (.ofCoreLoweringPaired targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, related, rank, _, _, _, hStart, hProg⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, rank, hStart, hProg⟩))

/-- Closed `Sroa` (`opt.sroa.sroa`) stage constructor: discharges
`PreemptionCertificate` automatically via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofSroaClosed {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ (initial : ssa.SsaProgram → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ {before after fi arity} (out : Sroa.AppliedOne before after fi arity),
            Nonempty (Sroa.ApplicationLink runtime (program before) (program after)
              (initial before) (initial after) out)) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofSroa run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, _, _, hP, hQ, link, _, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, link⟩)
    (.ofCoreLoweringPaired targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, related, rank, _, _, _, hStart, hProg⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, rank, hStart, hProg⟩))

/-- Closed `SroaPhis` (`opt.sroa.sroa_phis`) stage constructor: discharges
`PreemptionCertificate` automatically via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofSroaPhisClosed {contract : ProgramPassContract}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.sroa.sroa_phis p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ (initial : ssa.SsaProgram → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ {before after : ssa.SsaProgram} {known updated : opt.facts.Facts}
            (edit : SroaPhis.Round fi before after known updated),
            Nonempty (SroaPhis.Linked runtime (program before) (program after)
              (initial before) (initial after) edit)) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofSroaPhis run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, _, _, hP, hQ, link, _, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, link⟩)
    (.ofCoreLoweringPaired targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, related, rank, _, _, _, hStart, hProg⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, rank, hStart, hProg⟩))

/-- Closed `DualAbi` (`opt.dualabi.dual_abi`) stage constructor: discharges
`PreemptionCertificate` automatically via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofDualAbiClosed {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {marked finalMarks : opt.util.BitSet} {ws : Slice witness.FuncTypeWitness}
    {specs : alloc.vec.Vec opt.dualabi.Spec}
    (run : opt.dualabi.dual_abi p facts ws marked = ok (specs, q, updated, finalMarks))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ (initial : ssa.SsaProgram → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ {before after known w wid}, opt.dualabi.valid before known w = ok true →
            DualAbi.Specialized before after (UScalar.cast .Usize w.func) wid
              w.param_types.deref w.ret_types.deref →
            Nonempty (DualAbi.Linked runtime (program before) (program after)
              (initial before) (initial after))) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofDualAbi run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, _, _, hP, hQ, link, _, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, link⟩)
    (.ofCoreLoweringPaired targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, related, rank, _, _, _, hStart, hProg⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, rank, hStart, hProg⟩))

/-- Closed `DualAbiRedirect` (`opt.dualabi.redirect_all`) stage constructor:
discharges `PreemptionCertificate` automatically via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofDualAbiRedirectClosed {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {specs : Slice opt.dualabi.Spec}
    (run : opt.dualabi.redirect_all p facts specs = ok (q, updated))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ (initial : ssa.SsaProgram → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ {before after : ssa.SsaProgram} {caller spec boxed},
            DualAbi.CallerSequence caller spec boxed before.functions after.functions →
            Nonempty (DualAbi.Linked runtime (program before) (program after)
              (initial before) (initial after))) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofDualAbiRedirect run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, _, _, hP, hQ, link, _, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, link⟩)
    (.ofCoreLoweringPaired targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, related, rank, _, _, _, hStart, hProg⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, rank, hStart, hProg⟩))

/-- Closed `SpecLoop` (`opt.spec.spec_loops`) stage constructor: discharges
`PreemptionCertificate` automatically via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofSpecLoopClosed {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts}
    {excluded : opt.util.BitSet} {created : alloc.vec.Vec Usize}
    (run : opt.spec.spec_loops p fi facts excluded = ok (created, q, updated))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ (initial : ssa.SsaProgram → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ {before prepared h known next}, SpecLoop.Preparation before prepared fi h known next →
            ForwardRewrite.Refines runtime (program before) (program prepared)
              (initial before) (initial prepared)) ∧
          (∀ {prepared output h worker body preheader known next}
              (version : SpecLoop.Version prepared output fi h worker body preheader known next),
            Nonempty (SpecLoop.Linked runtime (program prepared) (program output)
              (initial prepared) (initial output) version)) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofSpecLoop run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, _, _, hP, hQ, prep, link, _, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, prep, link⟩)
    (.ofCoreLoweringPaired targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, related, rank, _, _, _, _, hStart, hProg⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, rank, hStart, hProg⟩))

/-- Closed `UnboxFloats` (`opt.unbox.unbox_floats`) stage constructor: discharges
`PreemptionCertificate` automatically via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofUnboxFloatsClosed {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox_floats p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ (initial : ssa.SsaProgram → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ edit : Unbox.Rewrite p q fi facts next count,
            Nonempty (Unbox.Linked runtime (program p) (program q) (initial p) (initial q) edit)) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofUnboxFloats run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, _, _, hP, hQ, link, _, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, link⟩)
    (.ofCoreLoweringPaired targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, related, rank, _, _, _, hStart, hProg⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, rank, hStart, hProg⟩))

/-- Closed `UnboxScalar` (`opt.unbox.unbox`) stage constructor: discharges
`PreemptionCertificate` automatically via `preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofUnboxScalarClosed {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (supported : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.SupportedScalar p q fi facts next count stages)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ (initial : ssa.SsaProgram → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ stages : UnboxScalar.Sequence p q fi facts next count,
            ∀ edit : UnboxScalar.IntRewrite p stages.ints fi facts stages.intFacts stages.nInt,
              Nonempty (UnboxScalar.IntegerLink runtime (program p) (program stages.ints)
                (initial p) (initial stages.ints) edit)) ∧
          (∀ stages : UnboxScalar.Sequence p q fi facts next count,
            ∀ edit : Unbox.Rewrite stages.compared q fi stages.comparisonFacts next stages.nFloat,
              Nonempty (Unbox.Linked runtime (program stages.compared) (program q)
                (initial stages.compared) (initial q) edit)) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofUnboxScalar run program boundary supported
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, _, _, hP, hQ, intLink, floatLink, _, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, intLink, floatLink⟩)
    (.ofCoreLoweringPaired targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, related, rank, _, _, _, _, hStart, hProg⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, rank, hStart, hProg⟩))

/-- Closed `UnboxScalarOnProjection` (`opt.unbox.unbox` projection refinement)
stage constructor: discharges `PreemptionCertificate` automatically via
`preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofUnboxScalarOnProjectionClosed {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → FullSsa.Program) (external : Exports)
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (projection : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      CoreToFullSsa.program stages.ints external = some (program stages.ints))
    (conversion : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoConversion stages.ints fi stages.intFacts)
    (squareRoot : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoSqrt stages.converted fi stages.conversionFacts)
    (truncation : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoTrunc stages.squareRoot fi stages.squareRootFacts)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ (initial : ssa.SsaProgram → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ stages : UnboxScalar.Sequence p q fi facts next count,
            ∀ edit : UnboxScalar.IntRewrite p stages.ints fi facts stages.intFacts stages.nInt,
              Nonempty (UnboxScalar.IntegerLink runtime (program p) (program stages.ints)
                (initial p) (initial stages.ints) edit)) ∧
          (∀ stages : UnboxScalar.Sequence p q fi facts next count,
            ∀ edit : Unbox.Rewrite stages.compared q fi stages.comparisonFacts next stages.nFloat,
              Nonempty (Unbox.Linked runtime (program stages.compared) (program q)
                (initial stages.compared) (initial q) edit)) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofUnboxScalarOnProjection run program external boundary projection conversion squareRoot truncation
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, _, _, hP, hQ, intLink, floatLink, _, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, intLink, floatLink⟩)
    (.ofCoreLoweringPaired targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, related, rank, _, _, _, _, hStart, hProg⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, rank, hStart, hProg⟩))

/-- Closed `UnrollCounted` (`UnrollSimulation.forward_rewrite_refines`) stage
constructor: discharges `PreemptionCertificate` automatically via
`preemption_of_core_lowering`. -/
theorem ProductionOptStage.ofUnrollCountedClosed {contract : ProgramPassContract}
    {before after : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.forward_single_pred_params before = ok (count, after))
    (code : ssa.SsaFunction → FullSsa.Program)
    {targetCore : ssa.SsaProgram} {external : Exports}
    (targetLowered : CoreToFullSsa.program targetCore external = some (code after))
    (boundary : StageBoundary (code before) (code after))
    (integer : ∀ {f g n}, ForwardRewrite.Forwarding before f n →
      ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
        ∀ p : UnrollCounted.Production f g u, ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (code before).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (code before) →
        call.entry (code after) = some t → call.entry (code before) = some s →
        ∃ (initial : ssa.SsaFunction → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial before = State.initial s process call.args ∧
          initial after = State.initial t process call.args ∧
          (∀ {f n}, ForwardRewrite.Forwarding before f n →
            ForwardRewrite.Refines runtime (code before) (code f) (initial before) (initial f)) ∧
          (∀ {f n}, opt.rewrite.remat_consts f = ok (n, after) →
            ForwardRewrite.Refines runtime (code f) (code after) (initial f) (initial after)) ∧
          (∀ {f g n}, ForwardRewrite.Forwarding before f n →
            ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
              ∀ p : UnrollCounted.Production f g u,
                ∀ {current updated : ssa.SsaFunction} {k : Usize} {c : opt.spec.Counted},
                  UnrollCounted.Applied p.found f k current → p.found.val[k.val]? = some c →
                  ∀ group : UnrollCounted.IntegerGroup current updated c,
                    Nonempty (UnrollSimulation.IntegerProjection runtime (code current) (code updated) group
                      (initial current) (initial updated))) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (code before) (code after) related rank
            (State.initial s process call.args) (State.initial t process call.args)) :
    ProductionOptStage contract (code before) (code after) :=
  .ofUnrollCounted run code boundary integer
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, _, _, hBefore, hAfter, forward, remat, cover, _, _⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hBefore, hAfter, forward, remat, cover⟩)
    (.ofCoreLoweringPaired targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, related, rank, _, _, _, _, _, hStart, hProg⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨related, rank, hStart, hProg⟩))

end ClosedStages

end BeamcProofs.Opt.FullPassSound
