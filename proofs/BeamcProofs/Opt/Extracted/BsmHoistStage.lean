import BeamcProofs.Opt.Extracted.BsmHoistLowering
import BeamcProofs.Opt.Extracted.BsmAvailabilityChain
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary
import BeamcProofs.Opt.FullPassSound.All12.BsmInfinite

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open CoreToFullSsa

/-- The production scan visits only accepted, non-entry hoists. -/
theorem HoistChain.of_run {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi : Usize} {n : U32} (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next)) :
    HoistChain before fi after := by
  unfold BsmExt.opt.bsm.hoist_starts at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, pass, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  unfold BsmExt.opt.bsm.hoist_starts_loop at pass
  refine loop_partial _
    (fun (f, _, _, h) => 0 < h.val ∧ HoistChain before fi f)
    (fun (id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt, _, _) =>
      HoistChain before fi ⟨id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt⟩)
    ?_ _ ⟨by decide, .refl⟩ _ pass
  rintro ⟨f, fx, count, h⟩ ⟨nonEntry, prior⟩
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _⟩ stopped
    simp only [BsmExt.opt.bsm.hoist_starts_loop.body] at stopped
    split at stopped
    · simp [BeamcProofs.Ssa.bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact prior
  · rintro ⟨g, gx, n, j⟩ step
    simp only [BsmExt.opt.bsm.hoist_starts_loop.body] at step
    split at step
    · obtain ⟨⟨changed, _, _⟩, attempt, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, bumped, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have nextNonEntry : 0 < j.val := by
        have := BeamcProofs.Ssa.add1_ok _ _ bumped
        omega
      rcases hoist_one_ext attempt with ⟨_, rfl, _⟩ | ⟨_, _, edit, sole, context⟩
      · exact ⟨nextNonEntry, prior⟩
      · exact ⟨nextNonEntry, .step prior nonEntry edit sole context⟩
    · cases Result.ok_injective step

/-- A static width margin for the existing per-edit verifier bound.
Each incoming edge names a source block and one of three normal arms. -/
def HoistRoom (f : ssa.SsaFunction) : Prop :=
  f.val_types.val.length + 3 * f.blocks.val.length < 2 ^ 31

private theorem Hoist.incoming_bound {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} (edit : Hoist before after facts next fi h) (wf : SsaFuncCoreWf before) :
    edit.incoming.val.length ≤ 3 * before.blocks.val.length := by
  have supported (b : ssa.SsaBlock) (member : b ∈ before.blocks.val) : Dce.noSwitch b.term := by
    obtain ⟨i, found⟩ := List.getElem?_of_mem member
    have supported := wf.noSwitch i b found
    cases result : b.term <;> simp_all [Dce.noSwitch]
  obtain ⟨_, unique, origins⟩ := Dce.production_incoming_edges (Nat.le_of_lt wf.blocksBound)
    supported edit.predecessorScan
  have atHeader : Dce.incomingAt edit.edges h.val = edit.incoming.val := by
    simp [Dce.incomingAt, edit.atIncoming]
  have nodup : edit.incoming.val.Nodup := atHeader ▸ unique h.val
  let tags := [opt.ir.ARM_JUMP, opt.ir.ARM_THEN, opt.ir.ARM_ELSE]
  let encode (edge : U32 × U32) := (edge.1.val, edge.2)
  have inj : Function.Injective encode := by
    rintro ⟨i, a⟩ ⟨j, b⟩ same
    obtain ⟨indices, arms⟩ := Prod.mk.inj same
    exact Prod.ext (UScalar.eq_of_val_eq indices) arms
  have subset : edit.incoming.val.map encode ⊆ (List.range before.blocks.val.length).product tags := by
    intro edge member
    obtain ⟨⟨pred, arm⟩, seen, rfl⟩ := List.mem_map.mp member
    have atDest := (origins h.val (pred, arm)).mp (atHeader.symm ▸ seen)
    obtain ⟨_, predBound, block, target, found, _, listed⟩ := atDest
    obtain ⟨args, armAt⟩ := (Dce.lists_reference_arm (supported block (List.mem_of_getElem? found))).mp listed
    apply List.mem_product.mpr
    refine ⟨List.mem_range.mpr predBound, ?_⟩
    cases term : block.term <;>
      simp only [term, Dce.referenceArms, List.mem_nil_iff, List.mem_cons, Prod.mk.injEq,
        or_false] at armAt
    case Jump =>
      exact List.mem_cons.mpr (.inl armAt.1)
    case Branch =>
      rcases armAt with thenArm | elseArm
      · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl thenArm.1)))
      · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_singleton.mpr elseArm.1))))
  have count := (List.Nodup.map inj nodup).length_le_of_subset subset
  have size := List.length_product (List.range before.blocks.val.length) tags
  change ((List.range before.blocks.val.length).product tags).length =
    (List.range before.blocks.val.length).length * tags.length at size
  rw [List.length_map, size, List.length_range] at count
  exact Nat.mul_comm before.blocks.val.length 3 ▸ count

/-- The exports keep entry availability and the closures keep their
signatures after replacing a single function. -/
private theorem Hoist.stage_boundary {p : ssa.SsaProgram} {fi h : Usize}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {external : Exports} {source target : Program}
    (edit : Hoist before after facts next fi h)
    (selected : p.functions.val[fi.val]? = some before)
    (ids : ∀ (i : Nat) (g : ssa.SsaFunction), p.functions.val[i]? = some g → g.id.val = i)
    (lowered : program (funIndex := none) p external = some source)
    (updated : program (funIndex := none) (Pipeline.replaceFunction p fi after) external = some target) :
    StageBoundary source target := by
  obtain ⟨ident, modAtom, funAtom, _, conv, params, returns, _, _, _, _, _⟩ := hoist_struct edit
  have captures := captureCounts_set_lookup_eq (after := after) selected rfl
    (fun idx => congrArg (List.lookup idx) (hoist_makeFun_captures_eq edit))
  obtain ⟨info⟩ := CoreToFullSsa.program_replaceFunction_info selected rfl ident modAtom conv params captures ids lowered updated
  have header : SameCallee (before, 0) (after, 0) := ⟨modAtom, funAtom, conv, params, returns⟩
  refine StageBoundary.ofCorePrograms lowered updated rfl
    (replace_closure_signatures selected header ident captures) ?_
  intro call
  unfold ExportedCall.entry
  split
  · cases exported : (programLink (funIndex := none) p).exportId call.modAtom call.funAtom call.args.length with
    | none =>
      obtain ⟨old, new⟩ := info.exportsEqExternal _ _ _ exported
      rw [old, new]
    | some id =>
      obtain ⟨_, _, forward, backward⟩ := info.exportsInternal _ _ _ id exported
      have known (e : Export) : (match e with
          | .function pc => some (⟨call.modAtom, pc⟩ : Point)
          | _ => none).isSome = true ↔ ∃ pc, e = .function pc := by
        cases e <;> simp
      apply Bool.eq_iff_iff.mpr
      exact (known _).trans (Iff.trans
        ⟨fun ⟨pc, found⟩ => backward pc found,
          fun ⟨pc, found⟩ => let ⟨pc', there, _⟩ := forward pc found; ⟨pc', there⟩⟩
        (known _).symm)
  · rfl

/-- One accepted production hoist is a stage as soon as both programs are
lowered. The existing single-edit simulation covers finite and infinite
traces and the target lowering supplies preemption. -/
private theorem Hoist.stage {contract : ProgramPassContract} {p : ssa.SsaProgram} {fi h : Usize}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {external : Exports} {source target : Program}
    (edit : Hoist before after facts next fi h)
    (selected : p.functions.val[fi.val]? = some before) (sole : SoleUseAtStart before h edit.index edit.parameter)
    (init : HoistProgramWf p fi h before external) (wf : SsaFuncCoreWf before)
    (fit : before.val_types.val.length + edit.incoming.val.length < 2 ^ 32)
    (available : HoistSsaAvailability before)
    (lowered : program (funIndex := none) p external = some source)
    (updated : program (funIndex := none) (Pipeline.replaceFunction p fi after) external = some target) :
    ProductionOptStage contract source target := by
  let link {World : Type} (runtime : Runtime World) (call : ExportedCall) (process : Process World)
      {s t : Point} (hs : call.entry source = some s) (ht : call.entry target = some t) :=
    hoistConcrete_wholeFunctionLink_initWf (runtime := runtime) selected edit sole lowered updated init
      wf.toStaticWf fit available call process hs ht
  exact .ofRefines (edit.stage_boundary selected init.idMatchesIndex lowered updated)
    (fun {_} runtime _ _ call process {_ _} _ ht hs => (link runtime call process hs ht).refines)
    (.ofCoreLowering updated fun {_} runtime _ _ call process {_ _} _ ht hs =>
      bsmWholeFunctionLink_infinite (link runtime call process hs ht))

/-- All intermediate programs lower and their stages compose. Only the
final value-table size needs bounding: each accepted hoist extends the
table and keeps the number of blocks. -/
theorem HoistChain.lowering_and_stage {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {external : Exports} {source : Program}
    {before after : ssa.SsaFunction} {fi : Usize}
    (chain : HoistChain before fi after)
    (selected : p.functions.val[fi.val]? = some before)
    (lowered : program (funIndex := none) p external = some source)
    (init : HoistProgramInitWf p fi before external)
    (wf : SsaFuncCoreWf before) (available : HoistSsaAvailability before)
    (room : HoistRoom after) :
    SsaFuncCoreWf after ∧ Nonempty (HoistSsaAvailability after) ∧
      ∃ target, program (funIndex := none) (Pipeline.replaceFunction p fi after) external = some target ∧
        ProductionOptStage contract source target := by
  induction chain with
  | refl =>
    have same : Pipeline.replaceFunction p fi before = p := by
      have row := (List.getElem?_eq_some_iff.mp selected).2
      unfold Pipeline.replaceFunction
      suffices p.functions.set fi before = p.functions by rw [this]
      apply alloc.vec.Vec.ext
      rw [alloc.vec.Vec.set_val_eq, ← row]
      exact List.set_getElem_self _
    exact ⟨wf, ⟨available⟩, source, by rw [same]; exact lowered, .ofIdentity _ rfl⟩
  | @step f g fx gx h prior nonEntry edit sole ctx ih =>
    obtain ⟨_, _, _, _, _, _, _, grows, _, sameBlocks, _, _⟩ := hoist_struct edit
    have roomF : HoistRoom f := by
      unfold HoistRoom at room ⊢
      rw [sameBlocks] at room
      omega
    obtain ⟨wfF, ⟨availF⟩, middle, lowerF, stages⟩ := ih roomF
    have fit : f.val_types.val.length + edit.incoming.val.length < 2 ^ 31 := by
      have edges := edit.incoming_bound wfF
      unfold HoistRoom at roomF
      omega
    have wide : f.val_types.val.length + edit.incoming.val.length < 2 ^ 32 := by omega
    have atF : (Pipeline.replaceFunction p fi f).functions.val[fi.val]? = some f :=
      replaced_at (g := f) selected
    obtain ⟨target, lowerG⟩ := edit.program_lowering atF lowerF wfF wide
    have stages' := edit.stage (contract := contract) atF sole
      (hoistProgramWf_of_chain selected init prior nonEntry) wfF wide availF lowerF lowerG
    have twice : Pipeline.replaceFunction (Pipeline.replaceFunction p fi f) fi g =
        Pipeline.replaceFunction p fi g := by
      simp only [Pipeline.replaceFunction]
      congr 1
      apply alloc.vec.Vec.ext
      simp [alloc.vec.Vec.set_val_eq]
    exact ⟨hoist_preserves_ssaFuncCoreWf edit wfF fit,
      ⟨hoist_preserves_ssaAvailability edit nonEntry wfF fit availF⟩,
      target, twice ▸ lowerG,
      ⟨fun runtime valid => (stages.sound runtime valid).trans (stages'.sound runtime valid)⟩⟩

end BeamcProofs.Opt.Extracted.Bsm
