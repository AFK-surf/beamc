import BeamcProofs.Opt.Extracted.BsmProduction
import BeamcProofs.Opt.Extracted.BsmFailureUses
import BeamcProofs.Opt.Extracted.BsmSimulation
import BeamcProofs.Opt.Extracted.BsmSoleUse
import BeamcProofs.Opt.Extracted.FactOperands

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
NO terminator in `before` reads the hoisted header parameter `c`. -/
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

/-! ### Constructive `Site.retained` Discharge from `SoleUseAtStart` -/

/-- A `FullSsa.Operand` does not read register slot `forb`. -/
def OperandReadsNot (forb : Nat) : Operand → Prop
  | .param (r + 1) => r ≠ forb
  | _ => True

/-- Every operand carried by a `FullSsa.Edge` avoids register slot `forb`. -/
def EdgeReadsNot (forb : Nat) (e : Edge) : Prop :=
  ∀ p ∈ e.arguments, OperandReadsNot forb p.2

/-- Every operand read by a `FullSsa.Term` avoids register slot `forb`. -/
def TermReadsNot (forb : Nat) : Term → Prop
  | .branch _ => True
  | .condBr cond yes no => OperandReadsNot forb cond ∧ EdgeReadsNot forb yes ∧ EdgeReadsNot forb no
  | .installHandler _ _ _ => True
  | .removeTry _ => True
  | .landingPad _ => True
  | .raiseTryClause op => OperandReadsNot forb op
  | .finishCatch _ => True
  | .throwException _ reason st => OperandReadsNot forb reason ∧ OperandReadsNot forb st
  | .callDirect _ args _ => ∀ o ∈ args, OperandReadsNot forb o
  | .reenterLocal _ args => ∀ o ∈ args, OperandReadsNot forb o
  | .callWorker _ _ args _ => ∀ o ∈ args, OperandReadsNot forb o
  | .callImport _ _ args _ => ∀ o ∈ args, OperandReadsNot forb o
  | .callClosure fn args _ => OperandReadsNot forb fn ∧ ∀ o ∈ args, OperandReadsNot forb o
  | .callApply m fn args _ =>
      OperandReadsNot forb m ∧ OperandReadsNot forb fn ∧ ∀ o ∈ args, OperandReadsNot forb o
  | .recvWait _ timeout => OperandReadsNot forb timeout
  | .checkReductions _ => True
  | .ret op => OperandReadsNot forb op
  | .retMany ops => ∀ o ∈ ops, OperandReadsNot forb o

/-- Every operand read by a `FullSsa.Block` avoids register slot `forb`. -/
def BlockReadsNot (forb : Nat) : Block → Prop
  | .prim b => ∀ o ∈ b.args, OperandReadsNot forb o
  | .control t => TermReadsNot forb t

/-- Two frames agree everywhere except possibly at register slot `forb`
(e.g. source holds `.bitstring` while target holds `.matchCtx`). -/
structure FrameSameExcept (forb : Nat) (f1 f2 : Frame) : Prop where
  point : f1.point = f2.point
  handlers : f1.handlers = f2.handlers
  caught : f1.caught = f2.caught
  regs : ∀ r, r ≠ forb → f1.regs r = f2.regs r

/-- Two saved continuations agree everywhere except possibly at slot `forb`. -/
structure ContSameExcept (forb : Nat) (c1 c2 : Continuation) : Prop where
  frame : FrameSameExcept forb c1.frame c2.frame
  dst : c1.dst = c2.dst
  workerDsts : c1.workerDsts = c2.workerDsts

/-- Two `FullSsa` machine states agree on process, stack, and frame except possibly at slot `forb`. -/
structure StateSameExcept (forb : Nat) (s t : State World) : Prop where
  process : s.process = t.process
  frame : FrameSameExcept forb s.frame t.frame
  stack : List.Forall₂ (ContSameExcept forb) s.stack t.stack

private def StepRel (R : State World → State World → Prop) :
    TracedStep (State World) → TracedStep (State World) → Prop
  | .next tr1 s1, .next tr2 s2 => tr1 = tr2 ∧ R s1 s2
  | .done tr1 v1, .done tr2 v2 => tr1 = tr2 ∧ v1 = v2
  | .blocked tr1 s1, .blocked tr2 s2 => tr1 = tr2 ∧ R s1 s2
  | .stuck, .stuck => True
  | _, _ => False

private theorem StepRel.prepend {R : State World → State World → Prop} {tr : Trace}
    {a b : TracedStep (State World)} (h : StepRel R a b) :
    StepRel R (a.prepend tr) (b.prepend tr) := by
  cases a <;> cases b <;> simp only [StepRel, TracedStep.prepend] at h ⊢
  all_goals try exact ⟨congrArg (tr ++ ·) h.1, h.2⟩

private theorem StepRel.to_matchStep {stepFn : State World → TracedStep (State World)}
    {related : State World → State World → Prop} {s : State World}
    {tgt : TracedStep (State World)}
    (h : StepRel related (stepFn s) tgt) :
    MatchStep stepFn related s tgt := by
  cases hsrc : stepFn s <;> cases tgt <;> rw [hsrc] at h <;> simp only [StepRel] at h
  · exact ⟨_, _, Steps.next hsrc (.refl _), by simp [h.1], h.2⟩
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨[], _, s, .refl _, hsrc, rfl⟩
  · exact ⟨[], _, s, _, .refl _, hsrc, by simp [h.1], h.2⟩
  · trivial

private theorem FrameSameExcept.refl (forb : Nat) (f : Frame) : FrameSameExcept forb f f :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem FrameSameExcept.write {forb : Nat} {f1 f2 : Frame}
    (hf : FrameSameExcept forb f1 f2) (dst : Nat) (val : FullVal) :
    FrameSameExcept forb { f1 with regs := f1.regs.write dst val }
      { f2 with regs := f2.regs.write dst val } := by
  refine ⟨hf.point, hf.handlers, hf.caught, fun r hr => ?_⟩
  by_cases h : r = dst
  · simp [RegFile.write, h]
  · simp [RegFile.write, h, hf.regs r hr]

private theorem regs_write_sameExcept {forb : Nat} {r1 r2 : RegFile}
    (h : ∀ r, r ≠ forb → r1 r = r2 r) (dst : Nat) (val : FullVal) :
    ∀ r, r ≠ forb → r1.write dst val r = r2.write dst val r := by
  intro r hr
  by_cases heq : r = dst
  · simp [RegFile.write, heq]
  · simp [RegFile.write, heq, h r hr]

private theorem foldl_write_sameExcept {forb : Nat} {r1 r2 : RegFile}
    (pairs : List (Nat × FullVal))
    (h : ∀ r, r ≠ forb → r1 r = r2 r) :
    ∀ r, r ≠ forb →
      (pairs.foldl (fun regs (d, v) => regs.write d v) r1) r =
      (pairs.foldl (fun regs (d, v) => regs.write d v) r2) r := by
  induction pairs generalizing r1 r2 with
  | nil => exact h
  | cons p ps ih =>
    exact ih (regs_write_sameExcept h p.1 p.2)

private theorem writeMany_sameExcept {forb : Nat} {r1 r2 : RegFile}
    (dsts : List Nat) (vals : List FullVal)
    (h : ∀ r, r ≠ forb → r1 r = r2 r) :
    (r1.writeMany dsts vals = none ∧ r2.writeMany dsts vals = none) ∨
    (∃ r1' r2', r1.writeMany dsts vals = some r1' ∧ r2.writeMany dsts vals = some r2' ∧
      ∀ r, r ≠ forb → r1' r = r2' r) := by
  induction dsts generalizing vals r1 r2 with
  | nil =>
    cases vals with
    | nil => exact .inr ⟨r1, r2, rfl, rfl, h⟩
    | cons _ _ => exact .inl ⟨rfl, rfl⟩
  | cons d ds ih =>
    cases vals with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons v vs => exact ih vs (regs_write_sameExcept h d v)

private theorem operand_read_eq_of_readsNot {forb : Nat} {r1 r2 : RegFile} {op : Operand}
    (hnot : OperandReadsNot forb op) (hreg : ∀ r, r ≠ forb → r1 r = r2 r) :
    op.read r1 = op.read r2 := by
  cases op with
  | param n =>
    cases n with
    | zero => rfl
    | succ r => exact hreg r hnot
  | constant _ => rfl

private theorem mapM_operand_read_eq {forb : Nat} {r1 r2 : RegFile} {ops : List Operand}
    (hnot : ∀ o ∈ ops, OperandReadsNot forb o) (hreg : ∀ r, r ≠ forb → r1 r = r2 r) :
    ops.mapM (Operand.read r1) = ops.mapM (Operand.read r2) := by
  induction ops with
  | nil => rfl
  | cons o os ih =>
    simp only [List.mapM_cons,
      operand_read_eq_of_readsNot (hnot o (List.mem_cons_self ..)) hreg,
      ih (fun x hx => hnot x (List.mem_cons_of_mem _ hx))]

private theorem mapM_edge_read_eq {forb : Nat} {r1 r2 : RegFile} {args : List (Nat × Operand)}
    (hnot : ∀ p ∈ args, OperandReadsNot forb p.2) (hreg : ∀ r, r ≠ forb → r1 r = r2 r) :
    args.mapM (fun (d, o) => (o.read r1).map (d, ·)) =
    args.mapM (fun (d, o) => (o.read r2).map (d, ·)) := by
  induction args with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mapM_cons,
      operand_read_eq_of_readsNot (hnot p (List.mem_cons_self ..)) hreg,
      ih (fun x hx => hnot x (List.mem_cons_of_mem _ hx))]

private theorem StateSameExcept.advance {forb : Nat} {s t : State World}
    (h : StateSameExcept forb s t) :
    StateSameExcept forb s.advance t.advance :=
  ⟨h.process, ⟨by simp [State.advance, State.atPc, h.frame.point], h.frame.handlers,
    h.frame.caught, h.frame.regs⟩, h.stack⟩

private theorem StateSameExcept.atPc {forb : Nat} {s t : State World}
    (h : StateSameExcept forb s t) (pc : Nat) :
    StateSameExcept forb (s.atPc pc) (t.atPc pc) :=
  ⟨h.process, ⟨by simp [State.atPc, h.frame.point], h.frame.handlers,
    h.frame.caught, h.frame.regs⟩, h.stack⟩

private theorem StateSameExcept.charge {forb : Nat} {s t : State World}
    (h : StateSameExcept forb s t) (runtime : Runtime World) (cost : Nat) :
    (s.charge runtime cost).1 = (t.charge runtime cost).1 ∧
    StateSameExcept forb (s.charge runtime cost).2 (t.charge runtime cost).2 := by
  exact ⟨by simp [State.charge, h.process],
    ⟨by simp [State.charge, h.process], h.frame, h.stack⟩⟩

private theorem jump_sameExcept {forb : Nat} (runtime : Runtime World) {s t : State World}
    (h : StateSameExcept forb s t) (target : Nat) :
    StepRel (StateSameExcept forb) (jump runtime s target) (jump runtime t target) := by
  unfold jump
  have hpc : s.frame.point.pc = t.frame.point.pc := congrArg Point.pc h.frame.point
  rw [hpc]
  split
  · obtain ⟨htr, hch⟩ := h.charge runtime 1
    exact ⟨htr, hch.atPc target⟩
  · exact ⟨rfl, h.atPc target⟩

private theorem unwind_sameExcept {forb : Nat} (proc : Process World) (exc : Exception)
    {f1 f2 : Frame} {st1 st2 : List Continuation}
    (hf : FrameSameExcept forb f1 f2) (hst : List.Forall₂ (ContSameExcept forb) st1 st2) :
    StepRel (StateSameExcept forb) (unwind proc exc f1 st1) (unwind proc exc f2 st2) := by
  induction st1 generalizing f1 f2 st2 with
  | nil =>
    cases hst
    unfold unwind
    rw [hf.handlers]
    cases h1 : f2.handlers with
    | nil => exact ⟨rfl, rfl⟩
    | cons hd tl =>
      exact ⟨rfl, ⟨rfl, ⟨by simp [hf.point], rfl, rfl, hf.regs⟩, .nil⟩⟩
  | cons c1 cs1 ih =>
    cases hst with
    | cons hc hrest =>
      unfold unwind
      rw [hf.handlers]
      cases h1 : f2.handlers with
      | nil => exact ih hc.frame hrest
      | cons hd tl =>
        exact ⟨rfl, ⟨rfl, ⟨by simp [hf.point], rfl, rfl, hf.regs⟩, .cons hc hrest⟩⟩

private theorem raise_sameExcept {forb : Nat} {s t : State World}
    (h : StateSameExcept forb s t) (exc : Exception) :
    StepRel (StateSameExcept forb) (s.raise exc) (t.raise exc) := by
  unfold State.raise
  rw [h.process]
  exact unwind_sameExcept t.process exc h.frame h.stack

private theorem returnValues_sameExcept {forb : Nat} {s t : State World}
    (h : StateSameExcept forb s t) (vals : List FullVal) :
    StepRel (StateSameExcept forb) (returnValues s vals) (returnValues t vals) := by
  unfold returnValues
  cases hst : s.stack <;> cases htt : t.stack <;> simp only [hst, htt]
  · cases vals with
    | nil => trivial
    | cons v vs =>
      cases vs with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => trivial
  · have hfor := h.stack; rw [hst, htt] at hfor; cases hfor
  · have hfor := h.stack; rw [hst, htt] at hfor; cases hfor
  · have hfor := h.stack; rw [hst, htt] at hfor
    cases hfor with
    | cons hc hrest =>
      rw [hc.workerDsts, hc.dst]
      rcases writeMany_sameExcept _ vals hc.frame.regs with ⟨h1, h2⟩ | ⟨r1', r2', h1, h2, hreg⟩
      · rw [h1, h2]; trivial
      · rw [h1, h2]
        exact ⟨rfl, ⟨h.process, ⟨hc.frame.point, hc.frame.handlers, hc.frame.caught, hreg⟩, hrest⟩⟩

private theorem enterCall_sameExcept {forb : Nat} {s t : State World}
    (h : StateSameExcept forb s t) (pt : Point) (args : List FullVal) (mode : CallMode) :
    StepRel (StateSameExcept forb) (enterCall s pt args mode) (enterCall t pt args mode) := by
  unfold enterCall
  cases mode with
  | tail => exact ⟨rfl, ⟨h.process, FrameSameExcept.refl forb _, h.stack⟩⟩
  | keep dst =>
    exact ⟨rfl, ⟨h.process, FrameSameExcept.refl forb _,
      .cons ⟨h.advance.frame, rfl, rfl⟩ h.stack⟩⟩
  | keepMany dsts =>
    exact ⟨rfl, ⟨h.process, FrameSameExcept.refl forb _,
      .cons ⟨h.advance.frame, rfl, rfl⟩ h.stack⟩⟩

private theorem invokeExport_sameExcept {forb : Nat} (runtime : Runtime World) (exports : Exports)
    {s t : State World} (h : StateSameExcept forb s t) (m f : Nat)
    (args : List FullVal) (mode : CallMode) :
    StepRel (StateSameExcept forb)
      (invokeExport runtime exports s m f args mode)
      (invokeExport runtime exports t m f args mode) := by
  unfold invokeExport
  cases exports m f args.length with
  | function pc => exact enterCall_sameExcept h ⟨m, pc⟩ args mode
  | undefined => exact raise_sameExcept h ⟨.error, .atom atomUndef, .nil⟩
  | builtin =>
    have hmod : s.currentModule = t.currentModule := congrArg Point.modAtom h.frame.point
    rw [h.process, hmod]
    cases hcall : runtime.callBif t.process t.currentModule m f args with
    | mk outcome rest =>
      cases rest with
      | mk proc ev =>
        dsimp only
        apply StepRel.prepend
        have hnext : StateSameExcept forb { s with process := proc } { t with process := proc } :=
          ⟨rfl, h.frame, h.stack⟩
        cases outcome with
        | raised exc => exact raise_sameExcept hnext exc
        | returned val =>
          cases mode with
          | tail => exact returnValues_sameExcept hnext [val]
          | keep dst =>
            exact ⟨rfl, ⟨rfl, hnext.advance.frame.write dst val, hnext.stack⟩⟩
          | keepMany dsts =>
            cases dsts with
            | nil => trivial
            | cons d ds =>
              cases ds with
              | nil => exact ⟨rfl, ⟨rfl, hnext.advance.frame.write d val, hnext.stack⟩⟩
              | cons _ _ => trivial

private theorem execPrim_sameExcept_of_readsNot {forb : Nat} (runtime : Runtime World)
    {s t : State World} {b : PrimBlock}
    (h : StateSameExcept forb s t) (hnot : ∀ o ∈ b.args, OperandReadsNot forb o) :
    StepRel (StateSameExcept forb) (execPrim runtime s b) (execPrim runtime t b) := by
  unfold execPrim
  rw [mapM_operand_read_eq hnot h.frame.regs]
  cases b.args.mapM (Operand.read t.frame.regs) with
  | none => trivial
  | some args =>
    dsimp only
    have hmod : s.currentModule = t.currentModule := congrArg Point.modAtom h.frame.point
    rw [hmod, h.process]
    cases b.op.eval runtime t.currentModule t.process args with
    | malformed => trivial
    | values defs proc tr =>
      dsimp only [bindResults]
      by_cases hlen : b.replacements.length = defs.length
      · simp only [hlen, ↓reduceIte]
        exact ⟨rfl, ⟨rfl, ⟨h.advance.frame.point, h.advance.frame.handlers, h.advance.frame.caught,
          foldl_write_sameExcept (b.replacements.zip defs) h.frame.regs⟩, h.stack⟩⟩
      · simp only [hlen, ↓reduceIte]; trivial
    | failed exc proc tr =>
      dsimp only
      apply StepRel.prepend
      have hnext : StateSameExcept forb { s with process := proc } { t with process := proc } :=
        ⟨rfl, h.frame, h.stack⟩
      cases b.failBlock with
      | none => exact raise_sameExcept hnext exc
      | some tgt => exact jump_sameExcept runtime hnext tgt

private theorem execTerm_sameExcept_of_readsNot {forb : Nat} (runtime : Runtime World)
    {source target : Program} (hexp : source.exports = target.exports) (hfuns : source.funs = target.funs)
    {s t : State World} {tm : Term}
    (h : StateSameExcept forb s t) (hnot : TermReadsNot forb tm) :
    StepRel (StateSameExcept forb) (execTerm runtime source s tm) (execTerm runtime target t tm) := by
  cases tm with
  | branch tgt => exact jump_sameExcept runtime h tgt
  | condBr cond yes no =>
    simp only [execTerm]
    rw [operand_read_eq_of_readsNot hnot.1 h.frame.regs]
    cases cond.read t.frame.regs with
    | some val =>
      cases val with
      | bool bv =>
        unfold execEdge
        cases bv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [mapM_edge_read_eq hnot.2.2 h.frame.regs]
          cases no.arguments.mapM (fun (d, o) => (o.read t.frame.regs).map (d, ·)) with
          | none => trivial
          | some vals =>
            exact jump_sameExcept runtime
              (s := s.withRegs (vals.foldl (fun regs (d, v) => regs.write d v) s.frame.regs))
              (t := t.withRegs (vals.foldl (fun regs (d, v) => regs.write d v) t.frame.regs))
              ⟨h.process, ⟨h.frame.point, h.frame.handlers, h.frame.caught,
                foldl_write_sameExcept vals h.frame.regs⟩, h.stack⟩ no.target
        · simp only [↓reduceIte]
          rw [mapM_edge_read_eq hnot.2.1 h.frame.regs]
          cases yes.arguments.mapM (fun (d, o) => (o.read t.frame.regs).map (d, ·)) with
          | none => trivial
          | some vals =>
            exact jump_sameExcept runtime
              (s := s.withRegs (vals.foldl (fun regs (d, v) => regs.write d v) s.frame.regs))
              (t := t.withRegs (vals.foldl (fun regs (d, v) => regs.write d v) t.frame.regs))
              ⟨h.process, ⟨h.frame.point, h.frame.handlers, h.frame.caught,
                foldl_write_sameExcept vals h.frame.regs⟩, h.stack⟩ yes.target
      | _ => trivial
    | none => trivial
  | installHandler slot tgt kind =>
    exact ⟨rfl, ⟨h.process, ⟨h.advance.frame.point, by simp [h.frame.handlers],
      h.frame.caught, h.frame.regs⟩, h.stack⟩⟩
  | removeTry slot =>
    simp only [execTerm]
    have htry : ∀ (x : State World),
        tryEnd x slot = match x.frame.handlers with
          | hd :: tl =>
            if hd.slot == slot && hd.kind == .tryHandler then
              .next [] { x.advance with frame := { x.advance.frame with handlers := tl } }
            else .stuck
          | [] => .stuck := fun _ => rfl
    rw [htry s, htry t, h.frame.handlers]
    cases t.frame.handlers with
    | nil => trivial
    | cons hd tl =>
      by_cases hcond : (hd.slot == slot && hd.kind == .tryHandler) = true
      · simp only [hcond, ↓reduceIte]
        exact ⟨rfl, ⟨h.process, ⟨h.advance.frame.point, rfl, h.frame.caught, h.frame.regs⟩, h.stack⟩⟩
      · simp only [hcond]; trivial
  | landingPad slot =>
    simp only [execTerm, tryCase]
    rw [h.frame.caught]
    cases t.frame.caught with
    | none => trivial
    | some p =>
      cases p with
      | mk hd exc =>
        dsimp only
        split
        · exact ⟨rfl, ⟨h.process, ⟨h.advance.frame.point, h.frame.handlers, rfl,
            regs_write_sameExcept (regs_write_sameExcept (regs_write_sameExcept h.frame.regs 0 _) 1 _) 2 _⟩,
            h.stack⟩⟩
        · trivial
  | raiseTryClause op =>
    simp only [execTerm]
    rw [operand_read_eq_of_readsNot hnot h.frame.regs]
    cases op.read t.frame.regs with
    | none => trivial
    | some val => exact raise_sameExcept h _
  | finishCatch slot =>
    simp only [execTerm, catchEnd]
    rw [h.frame.caught]
    cases t.frame.caught with
    | some p =>
      cases p with
      | mk hd exc =>
        dsimp only
        split
        · exact ⟨rfl, ⟨h.process, ⟨h.advance.frame.point, h.frame.handlers, rfl,
            regs_write_sameExcept h.frame.regs 0 _⟩, h.stack⟩⟩
        · trivial
    | none =>
      change StepRel (StateSameExcept forb)
        (match s.frame.handlers with
          | hd :: tl =>
            if hd.slot == slot && hd.kind == HandlerKind.catchHandler then
              TracedStep.next [] { s.advance with frame := { s.advance.frame with handlers := tl } }
            else TracedStep.stuck
          | [] => TracedStep.stuck)
        (match t.frame.handlers with
          | hd :: tl =>
            if hd.slot == slot && hd.kind == HandlerKind.catchHandler then
              TracedStep.next [] { t.advance with frame := { t.advance.frame with handlers := tl } }
            else TracedStep.stuck
          | [] => TracedStep.stuck)
      rw [h.frame.handlers]
      cases t.frame.handlers with
      | nil => trivial
      | cons hd tl =>
        by_cases hcond : (hd.slot == slot && hd.kind == HandlerKind.catchHandler) = true
        · simp only [hcond, ↓reduceIte]
          exact ⟨rfl, ⟨h.process, ⟨h.advance.frame.point, rfl, h.frame.caught, h.frame.regs⟩, h.stack⟩⟩
        · simp only [hcond]; trivial
  | throwException cls reason st =>
    simp only [execTerm]
    rw [operand_read_eq_of_readsNot hnot.1 h.frame.regs,
        operand_read_eq_of_readsNot hnot.2 h.frame.regs]
    cases reason.read t.frame.regs <;> cases st.read t.frame.regs
    all_goals try trivial
    exact raise_sameExcept h _
  | callDirect tgt args mode =>
    simp only [execTerm]
    rw [mapM_operand_read_eq hnot h.frame.regs]
    cases args.mapM (Operand.read t.frame.regs) with
    | none => trivial
    | some vals =>
      simp only [callLocal]
      obtain ⟨htr, hch⟩ := h.charge runtime 1
      rw [htr]
      have hmod : (s.charge runtime 1).2.currentModule = (t.charge runtime 1).2.currentModule :=
        congrArg Point.modAtom hch.frame.point
      rw [hmod]
      exact (enterCall_sameExcept hch _ vals mode).prepend
  | reenterLocal tgt args =>
    simp only [execTerm]
    rw [mapM_operand_read_eq hnot h.frame.regs]
    cases args.mapM (Operand.read t.frame.regs) with
    | none => trivial
    | some vals =>
      obtain ⟨htr, hch⟩ := h.charge runtime 1
      have hmod : s.currentModule = t.currentModule := congrArg Point.modAtom h.frame.point
      dsimp only
      rw [htr, hmod]
      exact ⟨rfl, ⟨hch.process, FrameSameExcept.refl forb _, hch.stack⟩⟩
  | callWorker tgt params args mode =>
    simp only [execTerm]
    rw [mapM_operand_read_eq hnot h.frame.regs]
    cases args.mapM (Operand.read t.frame.regs) with
    | none => trivial
    | some vals =>
      by_cases hacc : CallRep.acceptsAll params vals = true
      · simp only [hacc, ↓reduceIte, callLocal]
        obtain ⟨htr, hch⟩ := h.charge runtime 1
        rw [htr]
        have hmod : (s.charge runtime 1).2.currentModule = (t.charge runtime 1).2.currentModule :=
          congrArg Point.modAtom hch.frame.point
        rw [hmod]
        exact (enterCall_sameExcept hch _ vals mode).prepend
      · simp only [hacc]; trivial
  | callImport modAtom funAtom args mode =>
    simp only [execTerm]
    rw [mapM_operand_read_eq hnot h.frame.regs, hexp]
    cases args.mapM (Operand.read t.frame.regs) with
    | none => trivial
    | some vals =>
      simp only [callExt]
      obtain ⟨htr, hch⟩ := h.charge runtime 1
      rw [htr]
      exact (invokeExport_sameExcept runtime target.exports hch modAtom funAtom vals mode).prepend
  | callClosure fn args mode =>
    simp only [execTerm]
    rw [operand_read_eq_of_readsNot hnot.1 h.frame.regs,
        mapM_operand_read_eq hnot.2 h.frame.regs, hexp, hfuns]
    cases fn.read t.frame.regs <;> cases args.mapM (Operand.read t.frame.regs)
    all_goals try trivial
    rename_i fnVal vals
    simp only [callFun]
    obtain ⟨htr, hch⟩ := h.charge runtime 1
    rw [htr]
    apply StepRel.prepend
    cases fnVal with
    | fn targetFn caps =>
      dsimp only
      apply StepRel.prepend
      cases targetFn with
      | «local» modAtom index arity =>
        dsimp only
        by_cases hlen : vals.length = arity
        · simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte]
          cases target.funs modAtom index with
          | none => trivial
          | some entry =>
            dsimp only
            by_cases hsig : entry.signature = ⟨arity, caps.length⟩
            · simp only [hsig, ↓reduceIte]
              exact enterCall_sameExcept hch ⟨modAtom, entry.pc⟩ (vals ++ caps) mode
            · simp only [hsig, ↓reduceIte]; trivial
        · simp only [hlen, ne_eq, not_false_eq_true, ↓reduceIte]
          exact raise_sameExcept hch _
      | exported modAtom funAtom arity =>
        dsimp only
        by_cases hlen : vals.length = arity
        · simp only [hlen, ↓reduceIte]
          exact invokeExport_sameExcept runtime target.exports hch modAtom funAtom vals mode
        · simp only [hlen, ↓reduceIte]
          exact raise_sameExcept hch _
      | legacy _ => trivial
    | _ => exact raise_sameExcept hch _
  | callApply modOp fnOp args mode =>
    simp only [execTerm]
    rw [operand_read_eq_of_readsNot hnot.1 h.frame.regs,
        operand_read_eq_of_readsNot hnot.2.1 h.frame.regs,
        mapM_operand_read_eq hnot.2.2 h.frame.regs, hexp]
    cases modOp.read t.frame.regs <;> cases fnOp.read t.frame.regs <;>
      cases args.mapM (Operand.read t.frame.regs)
    all_goals try trivial
    rename_i modVal fnVal vals
    simp only [apply]
    obtain ⟨htr, hch⟩ := h.charge runtime 1
    rw [htr]
    apply StepRel.prepend
    cases modVal <;> cases fnVal
    all_goals try exact raise_sameExcept hch _
    rename_i modAtom funAtom
    exact (invokeExport_sameExcept runtime target.exports hch modAtom funAtom vals mode).prepend
  | recvWait resume timeout =>
    simp only [execTerm]
    rw [operand_read_eq_of_readsNot hnot h.frame.regs]
    cases timeout.read t.frame.regs with
    | none => trivial
    | some val =>
      dsimp only [waitTimeout]
      cases timeoutValue runtime val with
      | none => exact raise_sameExcept h _
      | some dur =>
        dsimp only
        by_cases hpeek : t.process.mailbox.peek.isSome = true
        · have hpeekS : s.process.mailbox.peek.isSome = true := by rw [h.process]; exact hpeek
          simp only [hpeekS, hpeek, ↓reduceIte]
          exact jump_sameExcept runtime h resume
        · have hpeekF : t.process.mailbox.peek.isSome = false := Bool.eq_false_iff.mpr hpeek
          have hpeekSF : s.process.mailbox.peek.isSome = false := by rw [h.process]; exact hpeekF
          simp only [hpeekSF, hpeekF, Bool.false_eq_true, ↓reduceIte]
          by_cases hdur : dur = some 0
          · simp only [hdur, ↓reduceIte]
            exact ⟨rfl, ⟨by simp [h.process], h.advance.frame, h.stack⟩⟩
          · simp only [hdur, ↓reduceIte]
            have hp := h.process
            cases hws : runtime.wait s.process.world s.process.pid dur with
            | mk outcome world =>
              have hwt : runtime.wait t.process.world t.process.pid dur = (outcome, world) := by
                rw [← hp]; exact hws
              simp only [hws, hwt]
              have hnext : StateSameExcept forb
                  { s with process := { s.process with world } }
                  { t with process := { t.process with world } } := ⟨by rw [hp], h.frame, h.stack⟩
              cases outcome with
              | arrived msgs =>
                dsimp only
                exact (jump_sameExcept runtime
                  (s := { s with process := { s.process with
                    mailbox := msgs.foldl (fun mb (p, m) => mb.enqueue p m) s.process.mailbox, world } })
                  (t := { t with process := { t.process with
                    mailbox := msgs.foldl (fun mb (p, m) => mb.enqueue p m) t.process.mailbox, world } })
                  ⟨by simp [hp], h.frame, h.stack⟩ resume).prepend
              | timedOut =>
                dsimp only
                by_cases hsome : dur.isSome = true
                · simp only [hsome, ↓reduceIte]
                  exact ⟨rfl, ⟨by simp [hp], hnext.advance.frame, h.stack⟩⟩
                · simp only [hsome]; trivial
              | blocked => exact ⟨rfl, hnext⟩
  | checkReductions cost =>
    obtain ⟨htr, hch⟩ := h.charge runtime cost
    exact ⟨htr, hch.advance⟩
  | ret op =>
    simp only [execTerm]
    rw [operand_read_eq_of_readsNot hnot h.frame.regs]
    cases op.read t.frame.regs with
    | none => trivial
    | some val => exact returnValues_sameExcept h [val]
  | retMany ops =>
    simp only [execTerm]
    rw [mapM_operand_read_eq hnot h.frame.regs]
    cases ops.mapM (Operand.read t.frame.regs) with
    | none => trivial
    | some vals => exact returnValues_sameExcept h vals

theorem exec_sameExcept_of_readsNot {forb : Nat} (runtime : Runtime World)
    {source target : Program} (hexp : source.exports = target.exports) (hfuns : source.funs = target.funs)
    {s t : State World} {blk : Block}
    (h : StateSameExcept forb s t) (hnot : BlockReadsNot forb blk) :
    StepRel (StateSameExcept forb) (exec runtime source s blk) (exec runtime target t blk) := by
  cases blk with
  | prim b => exact execPrim_sameExcept_of_readsNot runtime h hnot
  | control tm => exact execTerm_sameExcept_of_readsNot runtime hexp hfuns h hnot

/-! ### Bridging `opt.ir.instr_uses` / `opt.ir.term_uses` to `BlockReadsNot` -/

private theorem operand_readsNot_of_ne (entry : List ssa.ValId) {c v : ssa.ValId} (hne : v ≠ c) :
    OperandReadsNot (CoreToFullSsa.slot entry c) (CoreToFullSsa.operand entry v) := by
  intro heq
  exact hne (CoreToFullSsa.slot_injective entry heq)

private theorem map_operand_readsNot (entry : List ssa.ValId) {c : ssa.ValId} {vs : List ssa.ValId}
    (hnot : c ∉ vs) :
    ∀ o ∈ vs.map (CoreToFullSsa.operand entry),
      OperandReadsNot (CoreToFullSsa.slot entry c) o := by
  intro o ho
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ho
  exact operand_readsNot_of_ne entry (fun heq => hnot (heq ▸ hv))

private theorem edge_readsNot_of_not_mem {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {dst : ssa.BlockId} {args : List ssa.ValId} {e : Edge}
    {c : ssa.ValId} (hnot : c ∉ args)
    (he : CoreToFullSsa.edge f base entry dst args = some e) :
    EdgeReadsNot (CoreToFullSsa.slot entry c) e := by
  unfold CoreToFullSsa.edge at he
  cases hb : f.blocks.val[dst.val]? with
  | none => simp [hb] at he
  | some blk =>
    by_cases hlen : blk.params.val.length = args.length
    · simp [hb, hlen] at he
      unfold EdgeReadsNot
      rw [← he]
      intro p hp
      obtain ⟨⟨d, a⟩, hda, rfl⟩ := List.mem_map.mp hp
      have ha : a ∈ args := (List.of_mem_zip hda).2
      exact operand_readsNot_of_ne entry (fun heq => hnot (heq ▸ ha))
    · simp [hb, hlen] at he

private theorem vec_new_val_nil : (alloc.vec.Vec.new ssa.ValId).val = [] := rfl

private theorem option_bind_some_of {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem option_map_some_of {α β : Type} {x : Option α} {f : α → β} {y : β}
    (h : x.map f = some y) : ∃ a, x = some a ∧ f a = y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

private theorem instr_readsNot_of_not_in_uses {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {ins : ssa.SsaInstr} {link : CoreToFullSsa.Link}
    {us : Specret.Values} {c : ssa.ValId} {blk : Block}
    (huses : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hnot : c ∉ us.val)
    (hproj : CoreToFullSsa.instr f base entry ins link = some blk) :
    BlockReadsNot (CoreToFullSsa.slot entry c) blk := by
  have push1 : ∀ {x : ssa.ValId} {v : Specret.Values},
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) x = ok v → c ∉ v.val → x ≠ c := by
    intro x v hp hnc heq
    subst heq
    have hv := BeamcProofs.Ssa.push_ok _ _ _ hp
    exact hnc (by rw [hv]; simp)
  have push2 : ∀ {x y : ssa.ValId} {v1 v2 : Specret.Values},
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) x = ok v1 →
      alloc.vec.Vec.push v1 y = ok v2 → c ∉ v2.val → x ≠ c ∧ y ≠ c := by
    intro x y v1 v2 hp1 hp2 hnc
    have hv1 := BeamcProofs.Ssa.push_ok _ _ _ hp1
    have hv2 := BeamcProofs.Ssa.push_ok _ _ _ hp2
    rw [hv2, hv1] at hnc
    exact ⟨fun heq => hnc (by subst heq; simp), fun heq => hnc (by subst heq; simp)⟩
  have htwo : ∀ {op : Prim} {dst lhs rhs : ssa.ValId} {ex : Option Nat},
      lhs ≠ c → rhs ≠ c →
      BlockReadsNot (CoreToFullSsa.slot entry c)
        (.prim ⟨op, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
          [CoreToFullSsa.slot entry dst], ex⟩) := by
    intro op dst lhs rhs ex hl hr o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> exact operand_readsNot_of_ne entry ‹_›
  have hconst : ∀ {dst : ssa.ValId} {v : FullVal},
      BlockReadsNot (CoreToFullSsa.slot entry c)
        (.prim ⟨.move, [.constant v], [CoreToFullSsa.slot entry dst], none⟩) := by
    intro dst v o ho; simp at ho; subst ho; trivial
  cases ins with
  | ConstSmall dst n =>
    simp only [CoreToFullSsa.instr] at hproj
    obtain ⟨v, _, hproj⟩ := option_bind_some_of hproj
    cases Option.some.inj hproj; exact hconst
  | ConstAtom dst atom =>
    simp only [CoreToFullSsa.instr] at hproj
    cases Option.some.inj hproj; exact hconst
  | ConstNil dst =>
    simp only [CoreToFullSsa.instr] at hproj
    cases Option.some.inj hproj; exact hconst
  | ConstLiteral dst id =>
    simp only [CoreToFullSsa.instr] at hproj
    obtain ⟨vt, _, hproj⟩ := option_bind_some_of hproj
    cases vt <;> try cases hproj
    obtain ⟨v, _, hproj⟩ := option_bind_some_of hproj
    cases Option.some.inj hproj; exact hconst
  | ConstFloatBits dst bits =>
    simp only [CoreToFullSsa.instr] at hproj
    split at hproj <;> cases hproj
    all_goals exact hconst
  | BoxI64 dst src =>
    have hne := push1 huses hnot
    simp only [CoreToFullSsa.instr] at hproj
    cases Option.some.inj hproj
    intro o ho; simp at ho; subst ho; exact operand_readsNot_of_ne entry hne
  | UnboxI64 dst src fail =>
    have hne := push1 huses hnot
    simp only [CoreToFullSsa.instr] at hproj
    obtain ⟨ex, _, hproj⟩ := option_bind_some_of hproj
    cases Option.some.inj hproj
    intro o ho; simp at ho; subst ho; exact operand_readsNot_of_ne entry hne
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    obtain ⟨v1, hp1, hp2⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨hl, hr⟩ := push2 hp1 hp2 hnot
    simp only [CoreToFullSsa.instr] at hproj
    obtain ⟨ex, _, hproj⟩ := option_bind_some_of hproj
    cases Option.some.inj hproj
    exact htwo hl hr
  | IntDiv dst lhs rhs fail =>
    obtain ⟨v1, hp1, hp2⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨hl, hr⟩ := push2 hp1 hp2 hnot
    simp only [CoreToFullSsa.instr] at hproj
    have hdiv :
        (do
          let raw ← match f.val_types.val[dst.val]?, f.val_types.val[lhs.val]?, f.val_types.val[rhs.val]? with
            | some .Term, some .Term, some .Term => some false
            | some .I64, some .I64, some .I64 => some true
            | _, _, _ => none
          let exit ← (do
            let b ← f.blocks.val[fail.val]?
            if b.params.val.isEmpty then some (some (CoreToFullSsa.blockPc f base fail.val)) else none)
          let prim := if false then Prim.intRem raw else Prim.intDiv raw
          return Block.prim ⟨prim, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
            [CoreToFullSsa.slot entry dst], exit⟩) = some blk := hproj
    simp only [Option.bind_eq_bind, pure] at hdiv
    split at hdiv
    · simp only [Option.bind_some] at hdiv
      obtain ⟨ex, _, hEq⟩ := option_bind_some_of hdiv
      cases Option.some.inj hEq; exact htwo hl hr
    · simp only [Option.bind_some] at hdiv
      obtain ⟨ex, _, hEq⟩ := option_bind_some_of hdiv
      cases Option.some.inj hEq; exact htwo hl hr
    · simp only [Option.bind_none] at hdiv; cases hdiv
  | IntRem dst lhs rhs fail =>
    obtain ⟨v1, hp1, hp2⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨hl, hr⟩ := push2 hp1 hp2 hnot
    simp only [CoreToFullSsa.instr] at hproj
    have hdiv :
        (do
          let raw ← match f.val_types.val[dst.val]?, f.val_types.val[lhs.val]?, f.val_types.val[rhs.val]? with
            | some .Term, some .Term, some .Term => some false
            | some .I64, some .I64, some .I64 => some true
            | _, _, _ => none
          let exit ← (do
            let b ← f.blocks.val[fail.val]?
            if b.params.val.isEmpty then some (some (CoreToFullSsa.blockPc f base fail.val)) else none)
          let prim := if true then Prim.intRem raw else Prim.intDiv raw
          return Block.prim ⟨prim, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
            [CoreToFullSsa.slot entry dst], exit⟩) = some blk := hproj
    simp only [Option.bind_eq_bind, pure] at hdiv
    split at hdiv
    · simp only [Option.bind_some] at hdiv
      obtain ⟨ex, _, hEq⟩ := option_bind_some_of hdiv
      cases Option.some.inj hEq; exact htwo hl hr
    · simp only [Option.bind_some] at hdiv
      obtain ⟨ex, _, hEq⟩ := option_bind_some_of hdiv
      cases Option.some.inj hEq; exact htwo hl hr
    · simp only [Option.bind_none] at hdiv; cases hdiv
  | CmpEq dst lhs rhs | CmpLt dst lhs rhs =>
    obtain ⟨v1, hp1, hp2⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨hl, hr⟩ := push2 hp1 hp2 hnot
    simp only [CoreToFullSsa.instr] at hproj
    split at hproj
    · obtain ⟨op, _, rfl⟩ := option_map_some_of hproj
      exact htwo hl hr
    · cases hproj
  | Prim dsts op args fail =>
    have happ := FactOperands.append_uses huses
    rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
    rw [happ] at hnot
    have hm := map_operand_readsNot entry hnot
    simp only [CoreToFullSsa.instr] at hproj
    split at hproj
    · cases hdv : dsts.val <;> rw [hdv] at hproj
      · cases hproj
      · rename_i d ds
        cases ds with
        | nil => cases Option.some.inj hproj; exact hm
        | cons _ _ => cases hproj
    · obtain ⟨tr, _, hproj⟩ := option_bind_some_of hproj
      obtain ⟨ex, _, hproj⟩ := option_bind_some_of hproj
      cases Option.some.inj hproj; exact hm
  | CallDirect dsts id args fail =>
    have happ := FactOperands.append_uses huses
    rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
    rw [happ] at hnot
    have hm := map_operand_readsNot entry hnot
    cases fail with
    | some _ => simp [CoreToFullSsa.instr] at hproj
    | none =>
      simp only [CoreToFullSsa.instr] at hproj
      obtain ⟨tm, htm, rfl⟩ := option_map_some_of hproj
      obtain ⟨⟨callee, pc⟩, _, htm⟩ := option_bind_some_of htm
      by_cases hlen : callee.param_types.val.length ≠ args.val.length
      · simp [hlen] at htm
      · simp only [hlen, ↓reduceIte] at htm
        by_cases hret : callee.ret_types.val.length = dsts.val.length
        · have hretb : (callee.ret_types.val.length == (dsts.val.map (CoreToFullSsa.slot entry)).length) = true := by
            simp [hret]
          simp only [hretb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htm
          cases hconv : callee.conv <;> rw [hconv] at htm
          · by_cases hmod : callee.mod_atom.val = f.mod_atom.val
            · simp only [hmod, ↓reduceIte] at htm
              cases Option.some.inj htm; exact hm
            · simp only [hmod, ↓reduceIte] at htm
              by_cases hexp' : link.exportId callee.mod_atom.val callee.fun_atom.val args.val.length = some id
              · simp only [hexp', ↓reduceIte] at htm
                cases Option.some.inj htm; exact hm
              · simp [hexp'] at htm
          · by_cases hmod : callee.mod_atom.val ≠ f.mod_atom.val
            · simp [hmod] at htm
            · simp only [hmod, ↓reduceIte] at htm
              obtain ⟨params, _, htm⟩ := option_bind_some_of htm
              cases Option.some.inj htm; exact hm
        · have hretb : (callee.ret_types.val.length == (dsts.val.map (CoreToFullSsa.slot entry)).length) = false := by
            simp [hret]
          simp only [hretb, Bool.not_false, ↓reduceIte] at htm
          cases htm
  | CallBif dst modAtom funAtom args fail =>
    have happ := FactOperands.append_uses huses
    rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
    rw [happ] at hnot
    cases fail with
    | some _ => simp [CoreToFullSsa.instr] at hproj
    | none =>
      simp only [CoreToFullSsa.instr] at hproj
      cases Option.some.inj hproj
      exact map_operand_readsNot entry hnot
  | CallApply dst modVal funVal args fail =>
    obtain ⟨v1, hp1, hrest⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨v2, hp2, happ⟩ := (bind_eq_ok _ _ _).mp hrest
    have ha := FactOperands.append_uses happ
    have hv1 := BeamcProofs.Ssa.push_ok _ _ _ hp1
    have hv2 := BeamcProofs.Ssa.push_ok _ _ _ hp2
    rw [ha, hv2, hv1, vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at hnot
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    cases fail with
    | some _ => simp [CoreToFullSsa.instr] at hproj
    | none =>
      simp only [CoreToFullSsa.instr] at hproj
      cases Option.some.inj hproj
      exact ⟨operand_readsNot_of_ne entry (Ne.symm hnot.1.1),
        operand_readsNot_of_ne entry (Ne.symm hnot.1.2),
        map_operand_readsNot entry hnot.2⟩
  | CallFun dst fnId args fail =>
    obtain ⟨v1, hp1, happ⟩ := (bind_eq_ok _ _ _).mp huses
    have ha := FactOperands.append_uses happ
    have hv1 := BeamcProofs.Ssa.push_ok _ _ _ hp1
    rw [ha, hv1, vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at hnot
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    cases fail with
    | some _ => simp [CoreToFullSsa.instr] at hproj
    | none =>
      simp only [CoreToFullSsa.instr] at hproj
      cases Option.some.inj hproj
      exact ⟨operand_readsNot_of_ne entry (Ne.symm hnot.1),
        map_operand_readsNot entry hnot.2⟩
  | MakeFun dst id free =>
    have happ := FactOperands.append_uses huses
    rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
    rw [happ] at hnot
    simp only [CoreToFullSsa.instr] at hproj
    obtain ⟨⟨callee, pc⟩, _, hproj⟩ := option_bind_some_of hproj
    obtain ⟨fnEntry, _, hproj⟩ := option_bind_some_of hproj
    split at hproj
    · cases Option.some.inj hproj; exact map_operand_readsNot entry hnot
    · cases hproj
  | MakeTuple dst args _ =>
    have happ := FactOperands.append_uses huses
    rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
    rw [happ] at hnot
    simp only [CoreToFullSsa.instr] at hproj
    cases Option.some.inj hproj
    exact map_operand_readsNot entry hnot
  | TupleGet dst src _ | ConsHead dst src | ConsTail dst src =>
    have hne := push1 huses hnot
    simp only [CoreToFullSsa.instr] at hproj
    cases Option.some.inj hproj
    intro o ho; simp at ho; subst ho; exact operand_readsNot_of_ne entry hne
  | Send dst pid msg _ =>
    obtain ⟨v1, hp1, hp2⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨hp, hm⟩ := push2 hp1 hp2 hnot
    simp only [CoreToFullSsa.instr] at hproj
    cases Option.some.inj hproj
    exact htwo hp hm
  | RecvRemove =>
    simp only [CoreToFullSsa.instr] at hproj
    cases Option.some.inj hproj; intro o ho; cases ho
  | RedsCheck _ =>
    simp only [CoreToFullSsa.instr] at hproj
    cases Option.some.inj hproj; trivial
  | HeapCheck _ =>
    simp only [CoreToFullSsa.instr] at hproj
    cases Option.some.inj hproj; intro o ho; cases ho
  | Line _ =>
    simp only [CoreToFullSsa.instr] at hproj
    cases Option.some.inj hproj; intro o ho; simp at ho; subst ho; trivial
  | MakeCons _ _ _ | RecvPeek _ _ | RecvWait _ _ =>
    simp [CoreToFullSsa.instr] at hproj

private theorem term_readsNot_of_not_in_uses {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {localEntry : ssa.FuncId → Option Nat}
    {t : ssa.SsaTerm} {link : CoreToFullSsa.Link}
    {us : Specret.Values} {c : ssa.ValId} {ft : Term}
    (huses : opt.ir.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hnot : c ∉ us.val)
    (hproj : CoreToFullSsa.term f base entry localEntry t link = some ft) :
    TermReadsNot (CoreToFullSsa.slot entry c) ft := by
  cases t with
  | Return vals =>
    have happ := FactOperands.append_uses huses
    rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
    rw [happ] at hnot
    simp only [CoreToFullSsa.term] at hproj
    cases Option.some.inj hproj
    exact map_operand_readsNot entry hnot
  | Jump dst args =>
    have happ := FactOperands.append_uses huses
    rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
    rw [happ] at hnot
    simp only [CoreToFullSsa.term] at hproj
    obtain ⟨e, he, hproj⟩ := option_bind_some_of hproj
    cases Option.some.inj hproj
    exact ⟨trivial, edge_readsNot_of_not_mem hnot he, edge_readsNot_of_not_mem hnot he⟩
  | Branch cond yes ys no ns =>
    obtain ⟨v1, hp1, hrest⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨v2, ha1, ha2⟩ := (bind_eq_ok _ _ _).mp hrest
    have hv1 := BeamcProofs.Ssa.push_ok _ _ _ hp1
    have hv2 := FactOperands.append_uses ha1
    have hv3 := FactOperands.append_uses ha2
    rw [hv3, hv2, hv1, vec_new_val_nil, List.nil_append] at hnot
    simp only [BeamcProofs.Ssa.deref_val, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnot
    simp only [CoreToFullSsa.term] at hproj
    obtain ⟨ey, hey, hproj⟩ := option_bind_some_of hproj
    obtain ⟨en, hen, hproj⟩ := option_bind_some_of hproj
    cases Option.some.inj hproj
    exact ⟨operand_readsNot_of_ne entry (Ne.symm hnot.1.1),
      edge_readsNot_of_not_mem hnot.1.2 hey,
      edge_readsNot_of_not_mem hnot.2 hen⟩
  | TailCallDirect callee args =>
    have happ := FactOperands.append_uses huses
    rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
    rw [happ] at hnot
    have hm := map_operand_readsNot entry hnot
    simp only [CoreToFullSsa.term] at hproj
    cases hcal : link.callee callee with
    | none =>
      rw [hcal] at hproj
      obtain ⟨tgt, _, rfl⟩ := option_map_some_of hproj
      exact hm
    | some p =>
      rw [hcal] at hproj
      obtain ⟨⟨cf, pc⟩, _, hproj⟩ := option_bind_some_of hproj
      by_cases hlen : cf.param_types.val.length ≠ args.val.length
      · simp [hlen] at hproj
      · simp only [hlen, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hproj
        cases hconv : cf.conv <;> rw [hconv] at hproj
        · by_cases hmod : cf.mod_atom.val = f.mod_atom.val
          · simp only [hmod, ↓reduceIte, Option.some.injEq] at hproj
            cases hproj; exact hm
          · simp only [hmod, ↓reduceIte] at hproj
            by_cases hexp' : link.exportId cf.mod_atom.val cf.fun_atom.val args.val.length = some callee
            · simp only [hexp', ↓reduceIte, Option.some.injEq] at hproj
              cases hproj; exact hm
            · simp [hexp'] at hproj
        · by_cases hmod : cf.mod_atom.val ≠ f.mod_atom.val
          · simp [hmod] at hproj
          · simp only [hmod, ↓reduceIte] at hproj
            obtain ⟨params, _, hproj⟩ := option_bind_some_of hproj
            cases Option.some.inj hproj; exact hm
  | TailCallBif modAtom funAtom args =>
    have happ := FactOperands.append_uses huses
    rw [vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at happ
    rw [happ] at hnot
    simp only [CoreToFullSsa.term] at hproj
    cases Option.some.inj hproj
    exact map_operand_readsNot entry hnot
  | TailCallFun id args =>
    obtain ⟨v1, hp1, happ⟩ := (bind_eq_ok _ _ _).mp huses
    have ha := FactOperands.append_uses happ
    have hv1 := BeamcProofs.Ssa.push_ok _ _ _ hp1
    rw [ha, hv1, vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at hnot
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    simp only [CoreToFullSsa.term] at hproj
    cases Option.some.inj hproj
    exact ⟨operand_readsNot_of_ne entry (Ne.symm hnot.1),
      map_operand_readsNot entry hnot.2⟩
  | TailCallApply modId funId args =>
    obtain ⟨v1, hp1, hrest⟩ := (bind_eq_ok _ _ _).mp huses
    obtain ⟨v2, hp2, happ⟩ := (bind_eq_ok _ _ _).mp hrest
    have ha := FactOperands.append_uses happ
    have hv1 := BeamcProofs.Ssa.push_ok _ _ _ hp1
    have hv2 := BeamcProofs.Ssa.push_ok _ _ _ hp2
    rw [ha, hv2, hv1, vec_new_val_nil, List.nil_append, BeamcProofs.Ssa.deref_val] at hnot
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    simp only [CoreToFullSsa.term] at hproj
    cases Option.some.inj hproj
    exact ⟨operand_readsNot_of_ne entry (Ne.symm hnot.1.1),
      operand_readsNot_of_ne entry (Ne.symm hnot.1.2),
      map_operand_readsNot entry hnot.2⟩
  | Unreachable =>
    simp only [CoreToFullSsa.term] at hproj
    cases Option.some.inj hproj; trivial
  | Raise _ _ | Switch _ _ _ _ _ =>
    simp [CoreToFullSsa.term] at hproj

/-- **Constructive `Site.retained` discharge for retained instructions** from `SoleUseAtStart`:
when `s` and `t` agree everywhere except possibly at the hoisted header parameter slot
`CoreToFullSsa.slot entry edit.parameter`, and execute a retained instruction `(b, k) ≠ (h, edit.index)`,
`SoleUseAtStart` proves that the projected `FullSsa.Block` never reads that slot, constructively
producing `Site.retained : Site runtime source target edit related s t`. -/
theorem Site.retained_of_soleUse_instr {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {b k : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {us : Specret.Values} {fblk : Block}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[k]? = some ins)
    (hne : ¬ (b = h.val ∧ k = edit.index.val))
    (huses : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hproj : CoreToFullSsa.instr before base entry ins link = some fblk)
    (hsrcCode : CoreToFullSsa.codeAt source s = some fblk)
    (htgtCode : CoreToFullSsa.codeAt target t = some fblk)
    (hexp : source.exports = target.exports)
    (hfuns : source.funs = target.funs)
    (hstate : StateSameExcept (CoreToFullSsa.slot entry edit.parameter) s t)
    (hrel : ∀ s' t', StateSameExcept (CoreToFullSsa.slot entry edit.parameter) s' t' → related s' t') :
    Site runtime source target edit related s t := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).2 k ins hins hne us huses
  have hreadsNot : BlockReadsNot (CoreToFullSsa.slot entry edit.parameter) fblk :=
    instr_readsNot_of_not_in_uses huses hnotMem hproj
  have hstepRel := exec_sameExcept_of_readsNot runtime hexp hfuns hstate hreadsNot
  apply Site.retained
  have hsrc : step runtime source s = exec runtime source s fblk := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]
  have htgt : step runtime target t = exec runtime target t fblk := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode]
  rw [htgt]
  have hstepRel' : StepRel related (step runtime source s) (exec runtime target t fblk) := by
    rw [hsrc]
    cases ha : exec runtime source s fblk <;> cases hb : exec runtime target t fblk <;>
      rw [ha, hb] at hstepRel <;> simp only [StepRel] at hstepRel ⊢
    all_goals try exact hstepRel
    all_goals exact ⟨hstepRel.1, hrel _ _ hstepRel.2⟩
  exact hstepRel'.to_matchStep

/-- **Constructive `Site.retained` discharge for block terminators** from `SoleUseAtStart`:
any block terminator in `before` is guaranteed by `SoleUseAtStart` not to read `edit.parameter`,
constructively producing `Site.retained : Site runtime source target edit related s t`. -/
theorem Site.retained_of_soleUse_term {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    {related : State World → State World → Prop} {s t : State World}
    {base : Nat} {entry : List ssa.ValId} {localEntry : ssa.FuncId → Option Nat}
    {link : CoreToFullSsa.Link}
    {b : Nat} {blk : ssa.SsaBlock} {us : Specret.Values} {ft : Term}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hblk : before.blocks.val[b]? = some blk)
    (huses : opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us)
    (hproj : CoreToFullSsa.term before base entry localEntry blk.term link = some ft)
    (hsrcCode : CoreToFullSsa.codeAt source s = some (.control ft))
    (htgtCode : CoreToFullSsa.codeAt target t = some (.control ft))
    (hexp : source.exports = target.exports)
    (hfuns : source.funs = target.funs)
    (hstate : StateSameExcept (CoreToFullSsa.slot entry edit.parameter) s t)
    (hrel : ∀ s' t', StateSameExcept (CoreToFullSsa.slot entry edit.parameter) s' t' → related s' t') :
    Site runtime source target edit related s t := by
  have hnotMem : edit.parameter ∉ us.val := (hsole b blk hblk).1 us huses
  have hreadsNot : BlockReadsNot (CoreToFullSsa.slot entry edit.parameter) (.control ft) :=
    term_readsNot_of_not_in_uses huses hnotMem hproj
  have hstepRel := exec_sameExcept_of_readsNot runtime hexp hfuns hstate hreadsNot
  apply Site.retained
  have hsrc : step runtime source s = exec runtime source s (.control ft) := by
    change (match CoreToFullSsa.codeAt source s with | none => TracedStep.stuck | some x => exec runtime source s x) = _
    rw [hsrcCode]
  have htgt : step runtime target t = exec runtime target t (.control ft) := by
    change (match CoreToFullSsa.codeAt target t with | none => TracedStep.stuck | some x => exec runtime target t x) = _
    rw [htgtCode]
  rw [htgt]
  have hstepRel' : StepRel related (step runtime source s) (exec runtime target t (.control ft)) := by
    rw [hsrc]
    cases ha : exec runtime source s (.control ft) <;>
      cases hb : exec runtime target t (.control ft) <;>
      rw [ha, hb] at hstepRel <;> simp only [StepRel] at hstepRel ⊢
    all_goals try exact hstepRel
    all_goals exact ⟨hstepRel.1, hrel _ _ hstepRel.2⟩
  exact hstepRel'.to_matchStep

/-- **End-to-end Semantic Refinement for PR #410 `BsmExt.opt.bsm.hoist_starts`**:
Composes semantic links across the real extracted PR #410 `BsmExt.opt.bsm.hoist_starts`
(which calls `BsmExt.opt.bsm.hoist_one`), handing every accepted header rewrite its full
`Hoist` certificate together with `SoleUseAtStart` (discharging `Site.retained` via
`Site.retained_of_soleUse_instr` / `Site.retained_of_soleUse_term`) and `HasContextEdge`. -/
theorem semantic_refinement_ext (runtime : Runtime World) {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → Program) (entry : ssa.SsaFunction → State World)
    (link : ∀ {f g fx gx h} (edit : Hoist f g fx gx fi h),
      SoleUseAtStart f h edit.index edit.parameter →
      HasContextEdge f edit.position edit.marks edit.incoming →
      Nonempty (Linked runtime (program f) (program g) (entry f) (entry g) edit)) :
    Refines runtime (program before) (program after) (entry before) (entry after) := by
  unfold BsmExt.opt.bsm.hoist_starts at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, pass, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  unfold BsmExt.opt.bsm.hoist_starts_loop at pass
  refine loop_partial _ (fun (f, _, _, _) =>
      Refines runtime (program before) (program f) (entry before) (entry f))
    (fun (id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt, _, _) =>
      let f : ssa.SsaFunction := ⟨id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt⟩
      Refines runtime (program before) (program f) (entry before) (entry f))
    ?_ _ (unchanged_refines runtime _ _) _ pass
  rintro ⟨f, fx, n, h⟩ prior
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _⟩ stop
    simp only [BsmExt.opt.bsm.hoist_starts_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨g, gx, count, j⟩ step
    simp only [BsmExt.opt.bsm.hoist_starts_loop.body] at step
    split at step
    · obtain ⟨⟨changed, _, _⟩, edit, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      rcases hoist_one_ext edit with ⟨_, rfl, _⟩ | ⟨_, _, out, hsole, hctx⟩
      · exact prior
      · obtain ⟨linked⟩ := link out hsole hctx
        exact prior.trans linked.refines
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.Bsm
