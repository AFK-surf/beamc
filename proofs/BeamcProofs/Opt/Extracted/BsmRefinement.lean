import BeamcProofs.Opt.Extracted.BsmProduction
import BeamcProofs.Opt.Extracted.BsmFailureUses
import BeamcProofs.Opt.Extracted.BsmSimulation
import BeamcProofs.Opt.Extracted.BsmSoleUse

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok)
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite UnrollSimulation

variable {World : Type}

structure StartAt (program : Program) (f : ssa.SsaFunction) (s : State World)
    (block row : Nat) (dst arg : ssa.ValId) (failure : ssa.BlockId) where
  base : Nat
  entry : List ssa.ValId
  placed : s.frame.point.pc = CoreToFullSsa.blockPc f base block + row
  code : CoreToFullSsa.codeAt program s = some (.prim ⟨.bsStartMatch,
    [CoreToFullSsa.operand entry arg], [CoreToFullSsa.slot entry dst],
    some (CoreToFullSsa.blockPc f base failure.val)⟩)

def StartAt.dstSlot {program : Program} {f : ssa.SsaFunction} {s : State World}
    {block row : Nat} {dst arg : ssa.ValId} {failure : ssa.BlockId}
    (atStart : StartAt program f s block row dst arg failure) : Nat :=
  CoreToFullSsa.slot atStart.entry dst

def StartAt.failPC {program : Program} {f : ssa.SsaFunction} {s : State World}
    {block row : Nat} {dst arg : ssa.ValId} {failure : ssa.BlockId}
    (atStart : StartAt program f s block row dst arg failure) : Nat :=
  CoreToFullSsa.blockPc f atStart.base failure.val

def StartAt.input {program : Program} {f : ssa.SsaFunction} {s : State World}
    {block row : Nat} {dst arg : ssa.ValId} {failure : ssa.BlockId}
    (atStart : StartAt program f s block row dst arg failure) : Operand :=
  CoreToFullSsa.operand atStart.entry arg

structure InsertedAt (target : Program) (t : State World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) where
  pred : U32
  arm : U32
  input : ssa.ValId
  original : ssa.SsaFunction
  inserted : ssa.SsaFunction
  oldFacts : opt.facts.Facts
  newFacts : opt.facts.Facts
  emitted : Emitted fi edit.fail pred arm edit.position original inserted oldFacts newFacts input
  renamedInput : ssa.ValId
  block : ssa.SsaBlock
  finalArgs : Specret.Values
  blockAt : after.blocks.val[pred.val]? = some block
  finalArgument : finalArgs.val = [renamedInput]
  actual : block.instrs.val[emitted.original.instrs.val.length]? =
    some (.Prim emitted.dsts .BsStartMatch finalArgs (some edit.fail))
  argument : opt.ir.r input edit.rest = ok renamedInput
  check : PlainPredecessor before h pred
  start : StartAt target after t pred.val emitted.original.instrs.val.length emitted.fresh renamedInput edit.fail

/-- Changed sites consume the exact cursor allocation or reuse step, or
the actual failure transfer. The remaining-site premise relates retained
steps under the changed parameter and result aliases. -/
inductive Site (runtime : Runtime World) (source target : Program)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (related : State World → State World → Prop) (s t : State World) : Prop where
  | inserted {input address process} (row : InsertedAt target t edit) :
      row.start.input.read t.frame.regs = some input →
      Started t.process input address process →
      related s (startState t row.start.dstSlot address process) →
      Site runtime source target edit related s t
  | failed {atHeader costs input} (old : StartAt source before atHeader h.val edit.index.val edit.result edit.parameter edit.fail)
      (row : InsertedAt target t edit) :
      Segment runtime source s costs atHeader →
      old.input.read atHeader.frame.regs = some input →
      row.start.input.read t.frame.regs = some input →
      RejectsStart atHeader.process input →
      atHeader.process.heap = t.process.heap →
      related (startFailureState runtime atHeader old.failPC) (startFailureState runtime t row.start.failPC) →
      Site runtime source target edit related s t
  | removed {input address process}
      (row : StartAt source before s h.val edit.index.val edit.result edit.parameter edit.fail) :
      row.input.read s.frame.regs = some input →
      Started s.process input address process →
      MatchStep (step runtime source) related (startState s row.dstSlot address process) (step runtime target t) →
      Site runtime source target edit related s t
  | retained :
      MatchStep (step runtime source) related s (step runtime target t) →
      Site runtime source target edit related s t

theorem Site.matches {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    (site : Site runtime source target edit related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  cases site with
  | inserted row read started continuation =>
    exact match_pure (start_success row.start.code read started) continuation
  | failed old row prefixRun sourceRead targetRead rejects sameHeap continuation =>
    exact match_moved_failure prefixRun old.code row.start.code sourceRead targetRead
      (rejects_start rejects) (rejects_start (rejects.same_heap sameHeap)) continuation
  | removed row read started continuation =>
    exact match_removed_start row.code read started continuation
  | retained matched => exact matched

/-- The frozen reference semantics execute only normalized projections.
A link supplies live cursor and register facts at reachable sites,
including agreement where the header parameter now carries a cursor
instead of its original bitstring. -/
structure Linked (runtime : Runtime World) (source target : Program) (s₀ t₀ : State World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) where
  sourceCore : ssa.SsaProgram
  targetCore : ssa.SsaProgram
  sourceFunction : sourceCore.functions.val[fi.val]? = some before
  targetFunction : targetCore.functions.val[fi.val]? = some after
  external : Exports
  sourceProjection : CoreToFullSsa.program sourceCore external = some source
  targetProjection : CoreToFullSsa.program targetCore external = some target
  related : State World → State World → Prop
  entry : related s₀ t₀
  sites : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    related s t → Site runtime source target edit related s t

theorem Linked.refines {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h} (linked : Linked runtime source target s₀ t₀ edit) :
    Refines runtime source target s₀ t₀ := by
  have matching (s t) (reached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (same : linked.related s t) : MatchStep (step runtime source) linked.related s (step runtime target t) :=
    (linked.sites s t reached same).matches
  exact ⟨observable_trace_refines_paired runtime source target linked.related s₀ t₀ linked.entry matching,
    fun _ _ _ done => NativeTco.matched_final_run matching ⟨[], [], .refl _, .refl _, rfl⟩ linked.entry done⟩

/-- The failure destination in a production edit has no operand use of
the original header parameters along the traversed region. -/
theorem Hoist.failure_region {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h b : Usize}
    (edit : Hoist before after facts next fi h)
    (reached : FailureReachable before h (UScalar.cast .Usize edit.fail) b) :
    ∃ (row : ssa.SsaBlock) (uses all : Specret.Values), before.blocks.val[b.val]? = some row ∧
      opt.bsm.reads_any_loop0 row (alloc.vec.Vec.new ssa.ValId) 0#usize = ok (row.term, uses) ∧
      opt.ir.term_uses row.term uses = ok all ∧ NoRead edit.block.params.deref all := by
  obtain ⟨region⟩ := clean_failure_region edit.failureCheck
  exact reads_any_sound (region.clean reached)

private theorem unchanged_refines (runtime : Runtime World) (p : Program) (s : State World) :
    Refines runtime p p s s :=
  ⟨fun _ trace => trace, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩

/-- Compose the semantic links in the order of the real extracted
per-function pass. Rejected headers preserve the current function and
facts. A successful rewrite consumes the matching certificate for that
specific input function and header. -/
theorem semantic_refinement (runtime : Runtime World) {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → Program) (entry : ssa.SsaFunction → State World)
    (link : ∀ {f g fx gx h} (edit : Hoist f g fx gx fi h),
      Nonempty (Linked runtime (program f) (program g) (entry f) (entry g) edit)) :
    Refines runtime (program before) (program after) (entry before) (entry after) := by
  unfold opt.bsm.hoist_starts at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, pass, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  unfold opt.bsm.hoist_starts_loop at pass
  refine loop_partial _ (fun (f, _, _, _) =>
      Refines runtime (program before) (program f) (entry before) (entry f))
    (fun (id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt, _, _) =>
      let f : ssa.SsaFunction := ⟨id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt⟩
      Refines runtime (program before) (program f) (entry before) (entry f))
    ?_ _ (unchanged_refines runtime _ _) _ pass
  rintro ⟨f, fx, n, h⟩ prior
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _⟩ stop
    simp only [opt.bsm.hoist_starts_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨g, gx, count, j⟩ step
    simp only [opt.bsm.hoist_starts_loop.body] at step
    split at step
    · obtain ⟨⟨changed, _, _⟩, edit, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      rcases hoist_one edit with ⟨_, rfl, _⟩ | ⟨_, ⟨out⟩⟩
      · exact prior
      · obtain ⟨linked⟩ := link out
        exact prior.trans linked.refines
    · cases Result.ok_injective step

/-- **PR #410 `Site.retained` Non-Interference Discharge (Blocks `bs_repro5` Miscompilation):**
For any rewrite accepted by the real extracted PR #410 `BsmExt.opt.bsm.hoist_one`,
`sole_use_at_start` guarantees that NO retained instruction `(b, k) ≠ (h, idx)` and
NO terminator in `before` reads the hoisted header parameter `c`. Thus replacing `c`'s
incoming binary with the mutable match context cannot be observed by any retained site. -/
theorem retained_sites_never_read_hoisted_param {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (hrun : BsmExt.opt.bsm.hoist_one before facts fi h = ok (true, after, next)) :
    ∃ (blk : ssa.SsaBlock) (idx : Usize) (dsts args : Specret.Values) (m c : ssa.ValId)
      (fail : ssa.BlockId),
      before.blocks.val[h.val]? = some blk ∧
      blk.instrs.val[idx.val]? = some (.Prim dsts .BsStartMatch args (some fail)) ∧
      dsts.val[0]? = some m ∧
      args.val[0]? = some c ∧
      SoleUseAtStart before h idx c := by
  obtain ⟨blk, idx, dsts, args, m, c, fail, _, _, _, hblk, hins, hm, hc, hsole, _, _⟩ :=
    hoist_one_ext_sole_use hrun
  exact ⟨blk, idx, dsts, args, m, c, fail, hblk, hins, hm, hc, hsole⟩

end BeamcProofs.Opt.Extracted.Bsm
